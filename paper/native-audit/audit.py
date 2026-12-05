#!/usr/bin/env python3
"""TRC-GRAV-014. Read pinned inputs, run independent checks, print JSON."""
from collections import Counter
import csv
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.linalg import null_space
from scipy.sparse import coo_matrix, diags
from scipy.sparse.csgraph import shortest_path
from scipy.sparse.linalg import splu

ROOT = Path(__file__).resolve().parent
INPUTS = ROOT / "inputs"
TOL = 1e-10


def maximum(array):
    return float(np.max(np.abs(array)))


def load_json(name):
    return json.loads((INPUTS / name).read_text())


def edges_in(permutation, edges):
    return {tuple(sorted((permutation[x], permutation[y]))) for x, y in edges}


def quotient(address_action, edges):
    representative = np.minimum(np.arange(len(address_action)), address_action)
    reps, labels = np.unique(representative, return_inverse=True)
    edges = edges_in(labels, edges)
    assert not any(x == y for x, y in edges)
    return reps, labels, edges


def adjacency(n, edges, degree):
    left, right = np.array(sorted(edges)).T
    a = coo_matrix(
        (np.ones(2 * len(left), dtype=np.int64), (np.r_[left, right], np.r_[right, left])),
        shape=(n, n),
    ).tocsr()
    assert np.all(np.asarray(a.sum(axis=1)).ravel() == degree)
    return a


def graph_solve(a):
    n = a.shape[0]
    stiffness = (diags(np.asarray(a.sum(axis=1)).ravel(), dtype=float) - a).tocsc()
    anchored = splu(stiffness[:-1, :-1])

    def solve(rhs):
        rhs = np.asarray(rhs, dtype=float)
        rhs = rhs - np.mean(rhs, axis=0)
        out = np.zeros_like(rhs)
        out[:-1] = anchored.solve(rhs[:-1])
        return out - np.mean(out, axis=0)

    return stiffness, solve


def radial(a, green):
    metric = shortest_path(a, directed=False, unweighted=True)
    assert np.isfinite(metric).all()
    x, y = np.triu_indices(a.shape[0], 1)
    d = metric[x, y].astype(int)
    data = green[x, y]
    count = np.bincount(d)[1:]
    means = np.bincount(d, weights=data)[1:] / count
    shell_variance = np.bincount(d, weights=(data - means[d - 1]) ** 2)[1:] / count
    fit = np.linalg.lstsq(np.column_stack([1 / d, np.ones_like(d)]), data, rcond=None)[0]
    residual = data - fit[0] / d - fit[1]
    sse = residual @ residual
    return {
        "diameter": int(d.max()), "distance_shell_pair_counts": count.tolist(),
        "shell_means": means.tolist(), "shell_std": np.sqrt(shell_variance).tolist(),
        "slope": float(fit[0]), "offset": float(fit[1]),
        "R2": float(1 - sse / np.sum((data - data.mean()) ** 2)),
        "nonradial_fraction_of_residual_SSE": float((shell_variance @ count) / sse),
    }, metric


def cycles(p):
    remaining = set(range(len(p)))
    result = Counter()
    while remaining:
        start = next(iter(remaining))
        i, count = start, 0
        while i in remaining:
            remaining.remove(i)
            i, count = int(p[i]), count + 1
        assert i == start
        result[count] += 1
    return dict(sorted(result.items()))


def product_action(p, q, swapped=False):
    if swapped:
        return (p[None, :] * 60 + q[:, None]).ravel()
    return (p[:, None] * 60 + q[None, :]).ravel()


def deck(bundle, label):
    return np.array([bundle[f"relabeled_involution_{label}_current_labels"][str(i)] for i in range(60)])


def bridge(bundle, audit13, receipt):
    labels60 = np.arange(60)
    native = {tuple(sorted(pair)) for pair in bundle["current_edges"]}
    a, b = deck(bundle, "a"), deck(bundle, "b")
    ab = a[b]
    assert np.array_equal(b[a], ab)
    assert all(np.array_equal(g[g], labels60) and np.all(g != labels60)
               and edges_in(g, native) == native for g in (a, b, ab))

    def product_edges(edges):
        return {tuple(sorted(pair)) for x, y in edges for k in range(60)
                for pair in ((x * 60 + k, y * 60 + k), (k * 60 + x, k * 60 + y))}

    product = product_edges(native)
    reps, ids, edges = quotient(product_action(a, a), product)
    n = len(reps)
    assert (n, len(edges)) == (1800, 7200)
    assert np.array_equal(np.bincount(ids), np.full(n, 2))
    base = adjacency(n, edges, 8)
    t = ids[product_action(ab, labels60, swapped=True)[reps]]
    half = ids[product_action(ab, ab)[reps]]
    assert np.array_equal(t[t], half)
    assert cycles(t) == {4: 450}
    assert edges_in(t, edges) == edges
    assert np.array_equal(t, ids[product_action(b, a, swapped=True)[reps]])

    source = audit13["measurements"]
    m = np.array(source["state_mapping"])
    mi = np.argsort(m)
    connection = dict(zip(source["representative_connection_words"],
                          map(np.array, source["representative_connection_permutations"])))
    initial_edges = {
        tuple(sorted((i, int(p[i])))) for i in range(60) for p in connection.values()
    }
    assert edges_in(m, initial_edges) == native
    initial_product = product_edges(initial_edges)
    source_a, source_b = mi[ab[m]], mi[a[m]]
    source_ab = source_a[source_b]
    selected = [r for r in receipt["measurements"]["construction_rows"]
                if r["image_axes"] == ["ab", "a", "b"]]
    assert receipt["audit_pass"] and all(receipt["checks"].values()) and len(selected) == 4
    for r in selected:
        left, right = r["transport_label"].split("_x_")
        h = connection[left][connection[right]]
        powers = [labels60]
        for _ in range(5):
            powers.append(h[powers[-1]])
        assert np.array_equal(powers[5], labels60)
        frames = []
        for h_j in powers[:5]:
            to_native = m[np.argsort(h_j)]
            d_j = h_j[source_b[np.argsort(h_j)]]
            q_reps, q_ids, q_edges = quotient(product_action(d_j, d_j),
                                              edges_in(product_action(h_j, h_j), initial_product))
            phi = ids[product_action(to_native, to_native)[q_reps]]
            assert np.array_equal(np.sort(phi), np.arange(n))
            assert edges_in(phi, q_edges) == edges
            assert np.array_equal(phi[q_ids], ids[product_action(to_native, to_native)])
            l = h_j[source_ab[np.argsort(h_j)]]
            k_j = q_ids[product_action(l, d_j, swapped=True)[q_reps]]
            assert edges_in(k_j, q_edges) == q_edges
            assert np.array_equal(phi[k_j], t[phi])
            frames.append((q_reps, q_ids, q_edges, phi, k_j))
        for j, (q_reps, q_ids, q_edges, phi, k_j) in enumerate(frames):
            _, next_ids, next_edges, next_phi, next_k = frames[(j + 1) % 5]
            u = next_ids[product_action(h, h)[q_reps]]
            assert np.array_equal(u[q_ids], next_ids[product_action(h, h)])
            assert edges_in(u, q_edges) == next_edges
            assert np.array_equal(u[k_j], next_k[u])
            assert np.array_equal(next_phi[u], phi)
            assert np.array_equal(next_phi[u[k_j]], t[phi])
    pure_shift = np.roll(np.arange(5 * n).reshape(5, n), -1, axis=0).ravel()
    f = pure_shift[np.concatenate([t + j * n for j in range(5)])]
    assert cycles(f) == {20: 450}
    return native, a, b, ab, reps, ids, edges, base, t, half


def apply_permutation(p, values):
    return values[np.argsort(p)]


def lifts(a, b, ab, reps, ids, edges, t, half):
    with np.load(INPUTS / "native_g60_signed_cochain_actions_005.npz") as data:
        vertices, faces, signs = (data[k] for k in ("vertex_target", "face_target", "face_sign"))
    with np.load(INPUTS / "native_g60_four_flux_face_geometry_017.npz") as data:
        rho, basis, projector = (data[k] for k in ("face_flux_representation",
                                                     "face_flux_basis", "face_flux_projector"))
    with np.load(INPUTS / "native_g60_cross_flux_energy_coupling_021.npz") as data:
        c = data["unique_four_channel"]
        assert maximum(data["four_flux_basis"] - basis) < TOL
        assert maximum(data["four_flux_stiffness"] - 10 * np.eye(4)) < TOL
    assert np.linalg.matrix_rank(c, tol=TOL) == 4
    integer_projector = np.rint(30 * projector).astype(int)
    assert maximum(projector - integer_projector / 30) < TOL
    assert np.all(integer_projector @ integer_projector == 30 * integer_projector)
    assert np.trace(integer_projector) == 120
    b2 = b_matrix("native_g60_B2_edge_face_004.csv", 120, 20)
    face_stiffness = b2.T @ b2
    eye20 = np.eye(20, dtype=int)
    numerator = face_stiffness @ (face_stiffness - 6 * eye20) @ (face_stiffness - 16 * eye20)
    assert np.array_equal(numerator, -8 * integer_projector)
    assert not np.any((face_stiffness - 10 * eye20) @ numerator)

    deck_rows = {}
    for name, action, parity in (("a", a, 1), ("b", b, -1), ("ab", ab, -1)):
        i, = np.flatnonzero(np.all(vertices == action, axis=1))
        acted = apply_permutation(faces[i], signs[i, :, None] * integer_projector)
        assert np.array_equal(acted, parity * integer_projector)
        assert maximum(rho[i] - parity * np.eye(4)) < TOL
        deck_rows[name] = int(i)
    group = np.all(vertices[:, b] == b[vertices], axis=1)
    assert group.sum() == 240 and np.all(vertices[:, a] == a[vertices])
    group_p, group_rho = vertices[group], rho[group]
    perms = np.array([ids[product_action(g, g)[reps]] for g in group_p])
    assert all(edges_in(p, edges) == edges for p in perms)
    assert np.array_equal(perms[:, t], t[perms])
    assert np.array_equal(perms[:, half], half[perms])
    group_chars = []
    for perm, sign in zip(faces[group], signs[group]):
        inv = np.argsort(perm)
        assert np.array_equal((integer_projector * sign[:, None] * sign)[np.ix_(inv, inv)],
                              integer_projector)
        numerator = np.trace(apply_permutation(perm, sign[:, None] * integer_projector))
        assert numerator % 30 == 0
        group_chars.append(int(numerator // 30))
    assert np.dot(group_chars, group_chars) == 240

    # Equivariant value assignments are determined by one stabilizer-fixed row per orbit.
    orbit_reps = set(range(len(reps)))
    fix_dims = []
    while orbit_reps:
        z = min(orbit_reps)
        orbit_reps.difference_update(perms[:, z])
        stabilizer = np.flatnonzero(perms[:, z] == z)
        fixed_dimension, remainder = divmod(sum(group_chars[i] for i in stabilizer), len(stabilizer))
        assert remainder == 0
        fix_dims.append(fixed_dimension)

    # Replay the NRR-043 Reynolds seed and real quarter-turn projection on one sheet.
    inverse_t = np.argsort(t)
    for z in range(len(reps)):
        for k in range(4):
            v = np.zeros((len(reps), 4))
            np.add.at(v, perms[:, z], group_rho[:, :, k])
            v /= len(perms)
            v = (v - v[half]) / 2
            w = np.column_stack([v, -v[inverse_t]]) / 5
            if np.linalg.matrix_rank(w, tol=1e-8) == 8:
                break
        else:
            continue
        break
    else:
        raise AssertionError("no rank-eight NRR lift")
    q = np.kron(np.array([[0, 1], [-1, 0]]), np.eye(4))
    residuals = {
        "quarter_turn": maximum(w[inverse_t] - w @ q),
        "half_turn_oddness": maximum(w[half] + w),
        "group_covariance": max(maximum(w[p] - w @ np.kron(np.eye(2), r).T)
                                for p, r in zip(perms, group_rho)),
    }
    assert max(residuals.values()) < TOL
    return c, w, q, basis, integer_projector, (group_p, perms, group_chars), {
        "deck_rows": deck_rows, "reconstructed_projector_denominator": 30,
        "group_order": int(group.sum()), "carrier_group_orbits": len(fix_dims),
        "character_inner_product_exact": 1,
        "dimension_real_linear_equivariant_sources": sum(fix_dims),
        "stabilizer_fixed_dimensions": dict(Counter(fix_dims)),
        "NRR_seed": [z, k], "rank": 8, "residuals": residuals,
        "G9000_smallest_singular_value": float(np.sqrt(5) * np.linalg.svd(w, compute_uv=False)[-1]),
    }


def spectrum(native, a, b, half, group_data):
    base = adjacency(60, native, 4).toarray()
    stiffness = 4 * np.eye(60) - base
    values = {}
    eye = np.eye(60)
    for sa in (1, -1):
        for sb in (1, -1):
            projector = (eye + sa * eye[a]) @ (eye + sb * eye[b]) / 4
            p, u = np.linalg.eigh(projector)
            frame = u[:, p > 0.5]
            values[sa, sb] = np.linalg.eigvalsh(frame.T @ stiffness @ frame)
    even_a = np.sort(np.concatenate([
        (values[sa, s1][:, None] + values[sa, s2]).ravel()
        for sa in (1, -1) for s1 in (1, -1) for s2 in (1, -1)
    ]))
    odd_half = np.sort(np.concatenate([
        (values[sa, s1][:, None] + values[sa, -s1]).ravel()
        for sa in (1, -1) for s1 in (1, -1)
    ]))
    assert (len(even_a), len(odd_half)) == (1800, 900)
    assert cycles(half) == {2: 900}
    assert abs(even_a[0]) < TOL and even_a[1] > TOL
    integer_stiffness = stiffness.astype(np.int64)
    eye_int = np.eye(60, dtype=np.int64)
    char_factors = [integer_stiffness - j * eye_int for j in range(7)]
    irrational_factor = integer_stiffness @ integer_stiffness - 6 * integer_stiffness + 4 * eye_int
    annihilator = irrational_factor.copy()
    for factor in char_factors:
        annihilator = annihilator @ factor
    assert not np.any(annihilator)

    # Only (4,6), (5,5), (6,4) can add to 10 among these algebraic roots.
    exact_projectors = {}
    for k in (4, 5, 6):
        numerator = irrational_factor.copy()
        denominator = k * k - 6 * k + 4
        for j, factor in enumerate(char_factors):
            if j != k:
                numerator = numerator @ factor
                denominator *= k - j
        assert np.any(numerator)
        exact_projectors[k] = (numerator, denominator)
    vertex_action, chars = group_data
    multiplicity = Fraction(0)
    for g, chi in zip(vertex_action, chars):
        if chi == 0:
            continue
        for d, sign in ((np.arange(60), 1), (a, 1), (b, -1), (a[b], -1)):
            inv = np.argsort(g[d])
            traces = {k: Fraction(int(np.trace(num[inv])), den)
                      for k, (num, den) in exact_projectors.items()}
            multiplicity += sign * chi * (2 * traces[4] * traces[6] + traces[5] ** 2)
    multiplicity /= 60 * 4
    assert multiplicity.denominator == 1
    return {
        "frame_gap": float(even_a[1]), "odd_half_turn_gap": float(odd_half[0]),
        "distance_from_10_to_odd_half_turn_spectrum": float(np.min(abs(odd_half - 10))),
        "odd_half_turn_eigenvalues_near_10": int(np.sum(abs(odd_half - 10) < TOL)),
        "exact_four_flux_isotypic_lambda_10_multiplicity": int(multiplicity),
    }


def frame_response(base, t, half, w, q, group_data):
    n = len(t)
    l, solve = graph_solve(base)
    green = solve(np.eye(n))
    transport = maximum(green[np.ix_(t, t)] - green)
    residual = maximum(l @ green - (np.eye(n) - 1 / n))
    assert max(transport, residual, maximum(green - green.T)) < TOL
    geometry, distance = radial(base, green)
    responses = solve(w)
    response_residual = maximum(l @ responses - w)
    assert response_residual < TOL
    assert maximum(apply_permutation(t, responses) - responses @ q) < TOL
    assert maximum((w + w[t] + w[t[t]] + w[t[t[t]]]) / 4) < TOL
    gram = w.T @ responses
    assert maximum(q.T @ gram @ q - gram) < TOL
    orthogonal_basis = np.linalg.qr(w)[0]
    stiffness_image = l @ orthogonal_basis
    leakage = np.linalg.norm(stiffness_image -
                             orthogonal_basis @ (orthogonal_basis.T @ stiffness_image), 2)
    eig_floor = np.min(np.linalg.eigvalsh(gram))
    assert eig_floor > TOL
    # The character projector uses exact arithmetic on the free half-turn quotient.
    representatives = np.flatnonzero(np.arange(n) < half)
    labels = np.empty(n, dtype=int)
    labels[representatives] = labels[half[representatives]] = np.arange(n // 2)
    signs = np.ones(n, dtype=int)
    signs[half[representatives]] = -1
    character_sum = np.zeros((n // 2, n // 2), dtype=np.int64)
    columns = np.arange(n // 2)
    for p, character in zip(*group_data):
        target = p[representatives]
        character_sum[labels[target], columns] += signs[target] * character
    assert np.array_equal(character_sum, character_sum.T)
    assert np.array_equal(character_sum @ character_sum, 60 * character_sum)
    assert np.trace(character_sum) == 60 * 240
    indicator, basis = np.linalg.eigh(character_sum.astype(float) / 60)
    basis = basis[:, indicator > 0.5]
    l = l.tocsr()
    l_odd = l[np.ix_(representatives, representatives)] - l[np.ix_(representatives, half[representatives])]
    assert np.array_equal(l_odd @ character_sum, (l_odd @ character_sum).T)
    ev, ev_basis = np.linalg.eigh(basis.T @ (l_odd @ basis))
    coefficients = ev_basis.T @ basis.T @ (np.sqrt(2) * w[representatives])
    assert maximum(coefficients.T @ coefficients - w.T @ w) < TOL
    lowest = abs(ev - ev[0]) < TOL
    lowest_energy_fraction = (np.sum(coefficients[lowest]**2 / ev[lowest, None])
                              / np.sum(coefficients**2 / ev[:, None]))
    # Probe the first vertex, its phase-invariant orbit, and transport of the point.
    z = 0
    turn_orbit = [z, t[z], t[t[z]], t[t[t[z]]]]
    point = green[:, z]
    phase_invariant = green[:, turn_orbit].mean(axis=1)
    rotated = green[:, t[z]]
    assert maximum(rotated - apply_permutation(t, point)) < TOL
    eccentricity = int(distance[z].max())
    shells = [distance[z] == d for d in range(1, eccentricity + 1)]
    return {
        "geometry": geometry, "green_poisson_residual": residual,
        "green_T_commutator_max_abs": transport,
        "point_probe": {"center": z, "turn_orbit": list(map(int, turn_orbit)),
                        "point_potential_RMS": float(np.linalg.norm(point) / np.sqrt(n)),
                        "T_averaged_point_potential_RMS": float(np.linalg.norm(phase_invariant) / np.sqrt(n)),
                        "five_frame_unit_point_Green_quadratic_form": float(point[z]),
                        "five_frame_S_average_Green_quadratic_form": float(point[z] / 5),
                        "five_frame_F_average_Green_quadratic_form":
                            float(phase_invariant[turn_orbit].mean() / 5),
                        "point_shell_mean": [float(np.mean(point[s])) for s in shells],
                        "point_shell_std": [float(np.std(point[s])) for s in shells]},
        "NRR": {"poisson_residual": response_residual,
                "five_frame_energy_gram_eigenvalues": (5 * np.linalg.eigvalsh(gram)).tolist(),
                "fraction_of_witness_Green_energy_in_lowest_four_flux_isotypic_eigenspace":
                    float(lowest_energy_fraction),
                "four_flux_isotypic_stiffness_gap": float(ev[0]),
                "four_flux_isotypic_lambda_10_multiplicity": int(np.sum(abs(ev - 10) < TOL)),
                "source_support_per_frame": int(np.sum(np.linalg.norm(w, axis=1) > TOL)),
                "response_support_per_frame": int(np.sum(np.linalg.norm(responses, axis=1) > TOL)),
                "source_space_stiffness_leakage_operator_norm": float(leakage),
                "source_space_stiffness_residual_from_10_operator_norm":
                    float(np.linalg.norm(stiffness_image - 10 * orthogonal_basis, 2))},
    }


def b_matrix(name, rows, cols):
    matrix = np.loadtxt(INPUTS / name, delimiter=",", skiprows=1,
                        usecols=range(1, cols + 1), dtype=int)
    assert matrix.shape == (rows, cols)
    return matrix


def source_checks(native, basis):
    b1 = b_matrix("native_g60_B1_vertex_edge_004.csv", 60, 120)
    b2 = b_matrix("native_g60_B2_edge_face_004.csv", 120, 20)
    assert np.array_equal(b1 @ b2, np.zeros((60, 20), dtype=int))
    assert {tuple(np.flatnonzero(col)) for col in b1.T} == native
    assert np.all(np.abs(b2).sum(axis=0) == 12) and np.all(np.abs(b2).sum(axis=1) == 2)
    p = np.abs(b1) @ np.abs(b2) / 24
    unit = np.eye(4)
    preparations = np.array(list(unit) + [(unit[i] + unit[j]) / np.sqrt(2)
                                         for i in range(4) for j in range(i + 1, 4)]).T
    rho = p @ (basis @ preparations) ** 2
    stiffness, solve = graph_solve(adjacency(60, native, 4))
    assert maximum(stiffness.toarray() - b1 @ b1.T) < TOL
    potential = -solve(rho)
    force = -b1.T @ potential
    poisson = maximum(b1 @ force - (rho - rho.mean(axis=0)))
    circulation = maximum(b2.T @ force)
    assert max(poisson, circulation, maximum(rho.sum(axis=0) - 1)) < TOL
    assert np.all(np.linalg.norm(force, axis=0) > TOL)
    # Linear map from arbitrary symmetric 4x4 forms, diagonal then off-diagonal.
    columns = [p @ basis[:, i]**2 for i in range(4)]
    columns.extend(2 * p @ (basis[:, i] * basis[:, j])
                   for i in range(4) for j in range(i + 1, 4))
    incidence_numerator = np.abs(b1) @ np.abs(b2)
    fit, _ = radial(adjacency(60, native, 4), solve(np.eye(60)))
    return np.column_stack(columns), incidence_numerator, {
        "G60_green_radial_fit": fit,
        "mass_total_residual": maximum(rho.sum(axis=0) - 1),
        "corrected_Poisson_residual": poisson, "face_circulation_residual": circulation,
        "force_norm_range": [float(np.min(np.linalg.norm(force, axis=0))),
                             float(np.max(np.linalg.norm(force, axis=0)))],
        "preparations": "four axes plus six normalized pairwise sums",
    }


def modular_echelon(matrix, prime):
    matrix = matrix.copy() % prime
    pivots = []
    for col in range(matrix.shape[1]):
        row = len(pivots)
        candidates = np.flatnonzero(matrix[row:, col])
        if not candidates.size:
            continue
        target = row + candidates[0]
        matrix[[row, target]] = matrix[[target, row]]
        matrix[row, col:] *= pow(int(matrix[row, col]), -1, prime)
        matrix[row, col:] %= prime
        matrix[row + 1:, col:] -= matrix[row + 1:, col, None] * matrix[row, col:]
        matrix[row + 1:, col:] %= prime
        pivots.append(col)
        if len(pivots) == matrix.shape[0]:
            break
    return matrix, pivots


def exact_g900_gradients(stiffness, points, projector, incidence_numerator):
    prime = 1009
    _, independent = modular_echelon(projector, prime)
    assert len(independent) == 4
    flux = projector[:, independent]
    forms = np.column_stack([flux[:, i] * flux[:, j] for i in range(4) for j in range(i, 4)])
    exact_density_numerator = incidence_numerator @ forms
    rhs = np.column_stack([points.astype(int),
                           np.pad(exact_density_numerator, ((0, 840), (0, 0)))])
    rhs = (rhs - rhs.sum(axis=0) * pow(900, -1, prime)) % prime
    anchored = stiffness[:-1, :-1].toarray().astype(int)
    size = anchored.shape[0]
    reduced, pivots = modular_echelon(np.column_stack([anchored, rhs[:-1]]), prime)
    assert pivots == list(range(size))
    solution = np.zeros_like(rhs)
    for row in range(size - 1, -1, -1):
        solution[row] = (reduced[row, size:] -
                         reduced[row, row + 1:size] @ solution[row + 1:size]) % prime
    integer_stiffness = stiffness.astype(np.int64)
    assert np.array_equal((integer_stiffness @ solution) % prime, rhs)
    return prime, solution


def exterior_projection(native, rho_basis, projector, incidence_numerator):
    with (INPUTS / "x_sigma_edges.csv").open(newline="") as file:
        rows = list(csv.DictReader(file))
    edges = {(int(row["u_vertex"]), int(row["v_vertex"])) for row in rows}
    assert len(edges) == 3600 and all(x < y for x, y in edges)
    for slot in range(15):
        internal = {(int(row["u_local"]), int(row["v_local"])) for row in rows
                    if row["kind"] == "internal_thalion_copy"
                    and int(row["u_slot"]) == slot and int(row["v_slot"]) == slot}
        assert internal == native
    a = adjacency(900, edges, 8)
    stiffness, solve = graph_solve(a)
    fit, _ = radial(a, solve(np.eye(900)))
    points = np.zeros((900, 60))
    points[:60] = np.eye(60)
    g_points = solve(points)
    assert maximum(stiffness @ g_points - (points - points.mean(axis=0))) < TOL
    l, r = np.array(sorted(edges)).T
    point_grad = g_points[r] - g_points[l]
    basis_grad = point_grad @ rho_basis
    metric = shortest_path(a, directed=False, unweighted=True, indices=np.arange(60))
    trace = np.r_[np.ones(4), np.zeros(6)]
    origin = trace / 4
    directions = null_space(trace[None, :])
    point_zero = np.zeros(900)
    point_zero[0] = 1
    uniform_ball = point_zero - (stiffness @ point_zero) / 9
    ball_green = solve(uniform_ball)
    noncentral = (l != 0) & (r != 0)
    ball_error = maximum((ball_green[r] - ball_green[l] - point_grad[:, 0])[noncentral])
    assert ball_error < TOL
    prime, exact_solution = exact_g900_gradients(stiffness, points, projector, incidence_numerator)
    exact_gradients = (exact_solution[r] - exact_solution[l]) % prime
    # The graph Laplacian preserves slot-constant signals. A nonzero form
    # proportional to the face projector supplies a uniform seed in slot 0.
    slot_indicator = np.repeat(np.eye(15, dtype=int), 60, axis=0)
    slot_image = a @ slot_indicator
    assert np.array_equal(slot_image, np.repeat(slot_image[::60], 60, axis=0))
    uniform_density = incidence_numerator @ np.diag(projector)
    assert np.all(uniform_density == uniform_density[0]) and uniform_density[0] != 0

    results = {}
    for radius in (0, 1, 2):
        distances = metric.min(axis=0)
        exterior = (distances[l] > radius) & (distances[r] > radius)
        y, design = point_grad[exterior], basis_grad[exterior]
        norms = np.linalg.norm(y, axis=0)
        assert np.all(norms > TOL)
        bounds = {}
        for name, matrix, offset in (("linear", design, np.zeros(len(design))),
                                     ("unit_trace", design @ directions, design @ origin)):
            u, s, _ = np.linalg.svd(matrix, full_matrices=False)
            keep = s > TOL * s[0]
            x = y - offset[:, None]
            error = np.linalg.norm(x - u[:, keep] @ (u[:, keep].T @ x), axis=0) / norms
            bounds[name] = {"rank": int(np.sum(keep)), "singular_values": s.tolist(),
                            "minimum_relative_error_all_60_centers": float(error.min()),
                            "best_center": int(error.argmin()), "center_35": float(error[35]),
                            "maximum_relative_error": float(error.max())}
        design_mod = exact_gradients[exterior, 60:]
        ranks_mod = [len(modular_echelon(
            np.column_stack([design_mod, target]), prime)[1])
            for target in exact_gradients[exterior, :60].T]
        assert radius != 2 or np.all(l[exterior] // 60 == r[exterior] // 60)
        exact_upper_bound = 9 if radius == 2 else 10
        assert len(modular_echelon(design_mod, prime)[1]) == exact_upper_bound
        assert set(ranks_mod) == {exact_upper_bound + 1}
        results[str(radius)] = {"exterior_edges": int(exterior.sum()), **bounds,
                                "exact_rational_design_rank": exact_upper_bound,
                                "exact_rational_design_plus_point_rank_all_centers": exact_upper_bound + 1}
    return {"slot": 0, "G900_green_radial_fit": fit, "point_ball_gradient_agreement": ball_error,
            "exterior_noncontainment_certificate_prime": prime,
            "exterior_masks_min_distance_to_entire_slot_gt_radius": results}


def reciprocal_check(c, w, base):
    stiffness, solve = graph_solve(base)
    witness = np.load(INPUTS / "native_g60_cross_flux_coercivity_obstruction_024.npz")
    u, v = witness["witness_u"], witness["witness_v"]
    x = c @ np.kron(u, v)
    source = w[:, :4] @ x
    coefficient = -0.5 * float(source @ solve(source))
    assert coefficient < -TOL
    tensor = c.reshape(4, 6, 6)
    rng = np.random.default_rng(14021)
    residuals = []
    for _ in range(16):
        u, v, pu, pv = rng.normal(size=(4, 6))
        f, pf = rng.normal(size=(2, len(source))) / np.sqrt(len(source))
        f -= f.mean()
        pf -= pf.mean()
        coupled = w[:, :4].T @ f
        grad_u = np.einsum("rab,b,r->a", tensor, v, coupled)
        grad_v = np.einsum("rab,a,r->b", tensor, u, coupled)
        grad_f = stiffness @ f + w[:, :4] @ (c @ np.kron(u, v))
        # Directional derivative in configuration space and kinetic-energy derivative.
        ds = w[:, :4] @ (c @ (np.kron(pu, v) + np.kron(u, pv)))
        dh = float(pf @ (stiffness @ f + w[:, :4] @ (c @ np.kron(u, v))) + f @ ds
                   - pu @ grad_u - pv @ grad_v - pf @ grad_f)
        residuals.append(abs(dh))
    assert max(residuals) < TOL
    return {"single_frame_witness_quartic_coefficient_g_1": coefficient,
            "five_frame_uniform_witness_coeff_g_1": 5 * coefficient,
            "energy_derivative_identity_max_abs": max(residuals),
            "sample_count": 16}


def main():
    bundle = load_json("g60_native_generator_input_bundle_001.v1.json")
    audit13 = load_json("native_g60_order60_cayley_transport_audit_013.json")
    receipt = load_json("transported_g1800_c5_c4_groupoid_audit_040.json")
    for field in ("canonical_bundle", "Audit013"):
        provenance = receipt["sources"][field]
        file = INPUTS / Path(provenance["path"]).name
        assert hashlib.sha256(file.read_bytes()).hexdigest() == provenance["sha256"]
    native, a, b, ab, reps, ids, edges, base, t, half = bridge(bundle, audit13, receipt)
    c, w, q, basis, projector, (vertex_actions, quotient_actions, characters), lift_audit = lifts(
        a, b, ab, reps, ids, edges, t, half
    )
    rho_basis, incidence_numerator, source_audit = source_checks(native, basis)
    result = {
        "audit": "TRC-GRAV-014", "absolute_tolerance": TOL,
        "bridge": {"receipt_rows": 24, "independently_checked_NRR_matching_constructions": 4,
                   "independently_checked_frames": 20, "all_graph_checks_are_exact_integer": True,
                   },
        "registered_lift": lift_audit,
        "spectrum": spectrum(native, a, b, half, (vertex_actions, characters)),
        "collective_response": frame_response(base, t, half, w, q, (quotient_actions, characters)),
        "G60_corrected_force": source_audit,
        "G900_exterior": exterior_projection(native, rho_basis, projector, incidence_numerator),
        "reciprocity": reciprocal_check(c, w, base),
    }
    assert (result["spectrum"]["exact_four_flux_isotypic_lambda_10_multiplicity"] ==
            result["collective_response"]["NRR"]["four_flux_isotypic_lambda_10_multiplicity"])
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
