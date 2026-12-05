"""Thalion: an exact finite model with explicit research boundaries."""

from .finite import (
    A, ACTIONS, BASE_FRAME, FLUX_POINTS, FRAMES, IDENTITY, J, R,
    REGISTERED_TRIPLES, STATES, D8Action, Flux, Frame, State, a, act_frame,
    act_triple, adjacent_pair, admissible_payloads, beta, complete, evolve,
    flux_decode, flux_encode, flux_j, flux_q, flux_r, frame_transport,
    is_adjacent, j, observe, payload_bit, payload_sign, r, restore,
    visible_trace, xor_couple,
)

__version__ = "0.1.0"

__all__ = [
    "A", "ACTIONS", "BASE_FRAME", "FLUX_POINTS", "FRAMES", "IDENTITY", "J", "R",
    "REGISTERED_TRIPLES", "STATES", "D8Action", "Flux", "Frame", "State", "a",
    "act_frame", "act_triple", "adjacent_pair", "admissible_payloads", "beta",
    "complete", "evolve", "flux_decode", "flux_encode", "flux_j", "flux_q",
    "flux_r", "frame_transport", "is_adjacent", "j", "observe", "payload_bit",
    "payload_sign", "r", "restore", "visible_trace", "xor_couple",
]
