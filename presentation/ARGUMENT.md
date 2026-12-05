# Frame Dragging, Spin, and the Conditions of Observation

**Transport, Registered History, and Observable Correlations in the Thalion**  
Scott Allen Cave · Center of Recursive Inquiry · December 5, 2026

Reserved Zenodo DOI: [10.5281/zenodo.24868800](https://doi.org/10.5281/zenodo.24868800).

GitHub reading edition. The [typesetting sources](../paper/main.tex) and [Overleaf archive](../dist/frame-dragging-spin-observation-overleaf.zip) are authoritative for equation layout and numbering. Copyright © 2026 Rook Services Inc. All rights reserved.

# Abstract

A native finite phase can be calculated from a registered action. Can a detector recover it from the endpoint of the same walk? For the selected 240-element G60 action, exact enumeration gives a sharp answer. From any fixed starting vertex, all four values of a primitive character occur at every endpoint, once each. The endpoint together with two accessible phase bits identifies the net group element. No endpoint-only decoder can recover even the direction of the primitive quarter-turn in the colliding cases. A different, prepared native four-flux experiment does support an oriented comparison. We reconstruct explicit product factors fixed by a marked reflection. Two held flux functionals identify all four rotated responses, and their relative squared norms reproduce the four-phase reference table exactly. The same native real table admits two complex extensions that predict different intensities under a quarter-phase bias. A calibrated quarter-phase comparison would distinguish these extensions.

We place the finite comparisons alongside a verified transport projection, sharp timing results for swapped detector ports, and native analyzer operators with a separate joint outcome prescription. For coherent paths, a physical intensity additionally requires propagation amplitudes, coherence and a detector law. For a prescribed equatorial Kerr experiment one clock difference determines source angular momentum if the apparatus is known to be static. A rotating apparatus around a zero-spin source can produce exactly the same signed delay. The connecting result is an observation criterion with explicit counterexamples. Neither a physical source-to-edge law nor an operating spin instrument follows from the finite transport.

# Notation and reading guide

| Symbol           | Carrier and role                                                                                                                                                          |
|:-----------------|:--------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| $V_4^{\rm deck}$ | The literal four deck actions on the native 60 vertices. Each element squares to the identity.                                                                            |
| $D_8^{\rm hist}$ | The order-eight dihedral group with a specified marked rotation and reflection acting on registered history.                                                              |
| $C_4^{\rm cyc}$  | Abstract cyclic group of order four. A chosen character may send a generator to $i$ or $-i$.                                                                              |
| $\mathcal F$     | The real four-dimensional flux space. A vector in this space need not be a phase or a spinor. Local formulas quoting an earlier paper sometimes write $C$ for this space. |
| $Q_8$            | Quaternion group of order eight with a central $-1$. A proposed lift requires actual lifts of admitted edge maps.                                                         |
| $SU(2)$          | Continuous double cover of $SO(3)$ acting in a specified unitary representation. The spin-$1/2$ carrier is $\mathbb C^2$.                                                 |
| $J_{\rm src}$    | Dimensional angular momentum of a gravitating source. Distinct from intrinsic spin, the generator of rotations on an internal state.                                      |
| $z,\phi$         | Complex unit multiplier and relative phase. A finite orientation label acquires such a multiplier only through a chosen representation.                                   |
| $\ell$, frame    | A held comparison functional is an apparatus resource. A coordinate frame labels spacetime events. Changing coordinates alone changes no receipt.                         |
| $O,M,D$          | Complete observation, requested answer and decoder. In the flux sections $D$ instead denotes the native coupling, with its domain written explicitly.                     |

We use *imported* for a result read at a stated revision, *replayed* for a computation run on the named inputs, and *Lean checked* only for declarations admitted by the pinned Lean kernel. Real-vector algebra and mathematical proofs in the text are identified separately. A *conditional correspondence* specifies the extra structure used to interpret a calculation. An *experimental result* refers to a cited physical experiment. The claim ledger records where each use begins and ends.

# What meets at the detector?

A single bright fringe records an excess of detections near one position. Under what assumptions does that excess tell us how two transported states compare? In a Thalion, an encounter can carry forward a distinction that a subsequent reader loses. Reversing a walk can return the very same endpoint. Even when it changes the endpoint, the apparatus might retain only a norm. A screen poses a more demanding question. It requires a law for the relative weights of paths arriving at each position, and a detector sensitive to their comparison.

We start with three different experiments. In the first a latched receiver records which port has written by a deadline. In the second a calibrated reference converts a relative phase into an intensity. In the third two analyzer settings label a joint distribution of binary outcomes. A timing flag, a mean intensity and a coincidence probability are different mathematical objects. We specify the admissible trials, readouts and target in each case and ask whether distinct answers remain possible on one complete record.

Two comparisons organize the investigation. A transport comparison must carry each admitted edge operation into its proposed counterpart. An observation comparison must carry the actual receipt, or its full probability law, into the requested answer. Success of the first comparison supplies no readout by itself. Success of both still leaves a physical question. Which independent preparation, rotating source, clock or analyzer supplies the operations used in the model?

The motivating December 5 discussions proposed a spin lift through the native fibers and suggested that a screen might record a transported comparison. They also motivated progressively stronger control of write delays. We use those discussions for chronology. The proofs and numerical values below refer to pinned source or to calculations that can be repeated from the supplement.

# Which answers survive the observation?

An admissible history $x\in X$ includes the preparation, routing, histories of the apparatus and any nuisance parameters allowed to vary. A known, fixed setting can index the experiment. A setting that varies and is read belongs in $O(x)$. A promise restricts $X$. Treating an unknown setting as known changes the question.

#### Theorem. Historical recovery on attainable receipts

Let $O:X\to Y$ and $M:X\to Z$. There exists a decoder on $O(X)$ with $D(O(x))=M(x)$ for every $x$ if and only if $M$ is constant on every fiber of $O$.

#### Proof.

Applying a decoder to equal inputs gives equal answers. Conversely the relation $\{(O(x),M(x)):x\in X\}$ assigns precisely one answer to each attained observation if $M$ is fiber-constant. Its graph defines the decoder, including when the image is empty.

This is the criterion imported from the historical-recovery paper ([Cave 2026e](#ref-CaveRecovery), Theorem 1). A total extension to all possible receipt strings could require a default value. No speed bound follows from this proof. A finite enumerated domain with computable $O$ and $M$ and decidable equality on readings gives a table by inspection. The cost of building, storing and addressing the table must be paid in a computational model.

#### Omitted calibration.

Suppose two allowed calibrations $k_1,k_2$ of the same run leave its complete record unchanged and give different answers in the requested units. Theorem 1 rules out uniform exact recovery. The qualifier about different answers matters. At zero distance, two scale factors give the same length. Supplying a calibration alongside the receipt resolves that obstruction only if the augmented fibers are answer-constant. A unit convention alone creates no physical lattice, elementary clock or action quantum.

#### How many extra symbols?

For finite nonempty $X$ write $Q_y=\{M(x):O(x)=y\}$. With an encoder that can inspect $x$, and a shared table that may depend on $y$, the least supplemental alphabet size is 

```math
K=\max_{y\in O(X)}|Q_y|.
```

 At a maximizing fiber, different answers need different labels. Conversely, number the distinct answers separately in each fiber and send their local index. The worst-case fixed-width cost is $\lceil\log_2 K\rceil$ bits. These statements charge storage of a supplemental field only. The earlier paper ([Cave 2026e, sec. 5](#ref-CaveRecovery)) already gives this bound and the exact separation test for a particular supplemental record.

#### Theorem. When the encoder itself has a restricted view

Let $X$ be finite and nonempty. An encoder sees only $A(x)$ and sends $e(A(x))$. A decoder receives $(O(x),e(A(x)))$. Form a graph on $A(X)$ by joining $A(x)$ and $A(x')$ whenever $O(x)=O(x')$ and $M(x)\ne M(x')$. A self-loop makes exact recovery impossible for every message alphabet. Otherwise the least cardinality of a freely chosen message alphabet is the chromatic number of this graph.

#### Proof.

The characterization of a sufficient added record says exactly that the endpoints of each listed edge must receive distinct messages. A collision at a single encoder view cannot be separated. In the loop-free case every admissible labeling is a proper coloring, and every proper coloring separates all the required pairs. Apply Theorem 1 to the two-field record.

This theorem and its triangle example are imported from ([Cave 2026e](#ref-CaveRecovery), Appendix A). The graph formulation is also a single-use zero-error coding construction ([Charpenay, Le Treust, and Roumy 2024](#ref-charpenay2024)). Take possible recorder readings $u,v,w$. Each receiver setting is one unordered edge $uv,vw,wu$, with its two endpoint histories requiring opposite answers. Each fiber contains just two answers. The recorder sees the endpoint alone, and the receiver sees the edge. All three endpoint pairs conflict, so three recorder symbols are necessary and sufficient. If the encoder also knows the edge, two symbols suffice. Local access can change the minimum even when the fiber sizes are unchanged. This finite combinatorial characterization supplies no physical mechanism for acquiring $A$.

#### Probability laws and finite transcripts.

Fix a protocol, including choices of settings, common nuisance variables, adaptive controls, discarded outcomes and the information actually retained. Let $P_x$ be its normalized probability mass function on a finite transcript alphabet $T$. Exact identification from the law is Theorem 1 applied with $O(x)=P_x$. Perfect identification from one transcript has a stronger criterion. For every $t$, all $x$ with $P_x(t)>0$ must require the same answer. Necessity follows by applying the decoder at $t$. Assigning that common answer on the union of the supports proves sufficiency.

For two different requested answers with laws $p,q$ and equal prior weights, even a randomized decision rule has maximum success 

```math
\tfrac12\sum_{t\in T}\max(p(t),q(t))
       =\tfrac12(1+\operatorname{TV}(p,q)),\qquad
 \operatorname{TV}(p,q)=\tfrac12\sum_t|p(t)-q(t)|.
```

 At each $t$ choose the more likely hypothesis. A randomized choice is a convex combination of the two contributions. Equal laws limit success to one half, while partially overlapping distinct laws allow some inference. For independent repetitions of the same fixed law, an outcome with different probabilities yields a consistent frequency test by the law of large numbers. Independence must be supplied. Under one hypothesis let a fair bit be repeated twice and under the other let the second bit be its complement. Each run separately looks fair. The two-run supports $\{00,11\}$ and $\{01,10\}$ are disjoint, giving perfect identification. This is why an interferometer or Bell calculation must specify the whole repeated experiment.

# What the detector clocks establish

Let a detector retain one persistent flag at each of two distinguishable ports. A read at elapsed deadline $D$ includes a registration at $D$. The clock origin, initial routing and run numbers are part of the apparatus. In a single run $t_+,t_-$ denote *registration* times. With successful writes and no resets within the run, exactly one flag is set if and only if 

```math
\min(t_+,t_-)\le D<\max(t_+,t_-).
```

 The interval is empty at a tie. With both assignments of a fixed strict pair to the named directions and both wirings admitted, one decoder works exactly when the deadline is in this interval, the retained flags distinguish the two one-hit ports, and the wiring record distinguishes the two assignments ([Thalion project 2026a](#ref-ThalionPulse)). The last condition costs one reusable setup bit if the wiring is unknown and stable. Fixed known wiring may be built into the decoder.

For example, at $D=1/4$, times $(1/8,3/8)$ with plus on A give flags $10$. Reversing the times and wiring also gives $10$, with the opposite sign of $t_+-t_-$. Reversing just the times keeps the hit count at one. Thus a reference pulse can settle the wiring question, while retaining just the count still loses which port fired. If physical arrivals are $p,m$ and their write delays are $2,0$ ticks, respectively, choosing $p=1,m=2$ gives registration times $3,2$. An order of completed writes can reverse an order of arrivals.

## A physical exchange of routes

Reset the latches between runs, keep each nonnegative write delay attached to its physical port, and repeat the same pre-write arrivals relative to the trigger. Use known routing with plus on A first and on B second, and read at the same elapsed $D$. Write $a,b$ for the A and B delays. The ordered registration times at $(A,B)$ are $(p+a,m+b)$ and $(m+a,p+b)$. A changed A flag, for example $1\to0$, supplies $p+a\le D<m+a$ and hence $p<m$. The B comparison uses the opposite routing. For $e=\min(p,m)<l=\max(p,m)$ the union 

```math
[e+a,l+a)\ \cup\ [e+b,l+b)
```

 is exactly the set of deadlines yielding a changed port. Outside the union the two reads coincide. For such a deadline reversing the assignments of the strict arrivals exchanges two identical reads and preserves the entire four-flag record ([Thalion project 2026c](#ref-ThalionSwap)). A mere change of port names changes neither physical schedule.

Take $(p,m,a,b)=(1,2,2,0)$. At $D=1,2,3$ the records are respectively $00\to01$, $01\to01$, and $11\to01$. At $D=2$ even two one-hit reads fit both strict orders, with the same delays. For a tie the repeatable strict decoder abstains. With *known* response maps and $D$, a repeated pair certifies a tie precisely when the pair of thresholds isolates one admissible instant. On nonnegative integer ticks, $a=1,b=0,D=1$ makes $01\to01$ force $p=m=1$. Changing that side information changes the observation contract.

## What survives a common interrun shift

Now admit integer arrivals with nonnegative times, and add the same signed shift $s$, $|s|\le\varepsilon$, to both arrivals in run two. Keep the public routing and deadline and the fixed, possibly unequal, physical-port delays. If *every admissible history* has gap at least $G>0$, every attainable changed-port receipt certifies the strict order uniformly, over all such histories and deadlines, if and only if $\varepsilon\le G$ ([Thalion project 2026d](#ref-ThalionDrift); [Cave 2026e](#ref-CaveRecovery)). With plus earlier by $g\ge G$, the arrival changes at A and B are $g+s$ and $s-g$. At equality a transition can disappear, and any surviving change retains its order. The theorem gives no guarantee of seeing a change at a chosen deadline.

For sharpness take $0<g=G<\varepsilon$, $D=g$, delays $(0,g+1)$ and $s=+\varepsilon$. First arrivals $(g,2g)$ and $(g,0)$ yield $10\to00$ in both worlds, even if $s$, the delays and $g$ are disclosed. Some receipts remain decisive above this margin. If ties are possible and $\varepsilon\ge1$, the only attainable patterns certifying a *strict* sign with unknown delays are $10\to01$ (plus earlier) and $01\to10$ (minus earlier). For the former, $p<m+s$ and $p+s<m$, so $m-p>|s|$. Determining which deadlines guarantee this receipt for every shift is a different calculation. For plus earlier at $x$ with gap $g$, the exact interval under this tie-admitting model is 

```math
\max(x+a,\,x+\varepsilon+b)\le D<
 \min\big(\max(0,x-\varepsilon)+g+a,\,x+g+b\big).
```

 Each boundary is obtained by taking the extremal allowed time of a required or forbidden write. The sign classifier estimates no delay magnitude and attributes no cause.

# Native transport and the phase lost at an endpoint

Give every directed edge $e:x\to y$ of a graph a bijection $T_e:F_x\to F_y$ and require $T_{\bar e}=T_e^{-1}$. Compose successive maps from right to left. Reversing a path reverses their order and inverts each one. Thus $H_{\gamma^{-1}}=H_\gamma^{-1}$ for a loop at $x$. Applying the bijection $H=H_\gamma$ gives 

```math
Hs\ne H^{-1}s\quad\Longleftrightarrow\quad H^2s\ne s .
```

 An endpoint readout $o_x$ still has to separate $Hs$ from $H^{-1}s$. For example, the Euclidean norm identifies them for any isometry. A path-dependent receipt can retain order even if the endpoints agree.

#### The native cover.

The native deck permutations $a,b,ab$ of $G_{60}$ are fixed-point-free commuting involutions. Their fifteen four-vertex orbits give $G_{15}\simeq L(\mathrm{Petersen})$ ([Cave 2026h](#ref-nativeklein), Theorems 3.2 and 4.2). A chosen representative in each fiber gives a $V_4$ voltage on every quotient edge. Changing representatives conjugates closed-loop transport at its base point, with no change to the voltage in this abelian group. For the specified native cover every loop and its reverse end at the same lifted point from the same start. A fresh lift from the edge list reproduces the ten trivial triangles, absence of quadrangles and twelve pentagons (six with $b$, six with $ab$). Each pentagon lifts to two ten-cycles. The richer action and its history extractor are separate constructions. In particular, the quadratic twist register and the integer winding in the September lock candidate belong to different domains ([Cave 2026c, secs. 5, 7](#ref-coverlock) and 19–20). The source distinguishes the square of a finite actor from the cycle extracted from its receipt.

#### Testing a correspondence.

On a connected graph let $R_e$ be bijections in a second system. Prescribe a comparison $P$ from the first base fiber to the second. A family $\Phi$ extending $P$ with $\Phi_y T_e=R_e\Phi_x$ exists precisely if $P T_\gamma=R_\gamma P$ for every loop based at the chosen root. Necessity follows by composition. For sufficiency, choose a path $p$ from the root to $x$ and set $\Phi_x=R_p P T_p^{-1}$. For any second path $q$, the loop $q^{-1}p$ gives the same map. Concatenation gives the edge identity. On a finite graph use tree paths to define $\Phi_x$ and check one orientation of each remaining edge. Injectivity or isometry has to be requested of $P$ and, for the latter, the transports must be isometries. For linear maps the zero solution always passes a bare intertwining equation.

## A phase character on the native group

Let $G^+$ denote the 240 flip-zero actors in the published sixty-point permutation certificate, using the coordinates $(\sigma,k,f)$ of the September phase paper ([Cave 2026f, secs. 4–8](#ref-nativephase) and App. A). Here $f=0$, $\sigma\in S_5$, and $k\in\mathbb Z/4$ has parity $\operatorname{sgn}(\sigma)$ in additive notation. The character $\chi(g)=i^{k(g)}$ has kernel $A_5$; the other primitive orientation is its complex conjugate. The commutator subgroup of $G^+$ is $A_5$. On the full 480-actor group, flip-one elements act on the phase plane by conjugation followed by rotation. In particular the residual $\rho_1=g_*^2$ has sign $-1$ in both primitive orientations. The source realizes $D_*=\langle s_*,t_*\rangle$ with $g_*=s_*t_*$ and $\langle D_*,a_{\rm deck}\rangle\simeq D_8\times C_2$. Matching the history presentation still uses its inherited kernel-$a$ identification. The phase plane identifies distinct native actors $\rho_1$ and $a_{\rm deck}$ in that comparison. In the extension by an integer $N\equiv k\pmod4$, $(\rho_1,2)^2=(1,4)$ retains a full turn; different resolved words may have the same finite endpoint. The integer increment uses an orientation convention. It supplies neither a clock nor an action in physical units.

#### Theorem (exact phase completion on the sixty-point action).

Fix a start $x$ and admit every net actor $g\in G^+$. Then 

```math
g\longmapsto (gx,k(g))
       \quad\text{is a bijection from }G^+\text{ onto }
       V(G_{60})\times\mathbb Z/4 .
```

 Thus every observed endpoint is compatible with each of the four primitive phases, once each. Even a receipt of both start and endpoint cannot recover $\chi(g)$. Exactly four supplemental symbols (two fixed-width bits) suffice and are necessary when the encoder can read the net actor or accumulate $k$. They also recover the net actor at fixed start. Arbitrary words representing that actor need additional evidence for their winding or order.

*Proof.* In Audit 044 coordinates the stabilizer at vertex zero contains the following actors. Every entry fixes the same vertex.

<div class="center">

|                   |     |     |      |      |
|:------------------|----:|----:|-----:|-----:|
| certificate index |   0 |   3 |    2 |    5 |
| $k$               |   0 |   1 |    2 |    3 |
| $\chi$            |   1 | $i$ | $-1$ | $-i$ |

</div>

The supplied permutations give orbit size 60, hence stabilizer size four. Conjugacy gives the same four character values on every point stabilizer because $k$ is an abelian quotient. For every $y$ pick $t$ with $tx=y$. The four net actors with endpoint $y$ are the coset $t\operatorname{Stab}(x)$, and adding $k(t)$ permutes their four residues. This proves the bijection and the lower bound by collision. Our independent integer replay checks all 14,400 start–end–residue cells and all 57,600 products in $G^+$. The original source verifier also passes all 230,400 products of its 480 actors.

#### Which intertwiner exists?

For the point action, a candidate $P:V(G_{60})\to\mathbb C$ obeying $P(gx)=\chi(g)P(x)$ must vanish. Already index 3 gives $P(0)=iP(0)$. On the completed carrier, the action $h(y,r)=(hy,r+k(h))$ has the exact observable $P(y,r)=i^r$ with $P(h(y,r))=\chi(h)P(y,r)$. At a chosen origin the completed action is the left regular action of $G^+$. This is an exact native comparison on retained group data. Whether a specified encounter accesses its increment and coherently transfers it to an arm of a detector is a further construction. The test concerns this action on sixty labels. A different graph connection or a restricted set of admitted actors changes the question. For example, compare an identity arm with an arm applying one of indices $0,3,2,5$ at vertex zero. The two point endpoints coincide in every case. If each arm also carries the character, equal coherent weights $a_L=a_R=1$ and a squared-norm detector predict $4,2,0,2$ respectively. A second reference shifted by a quarter-turn separates the two imaginary-phase alternatives as in Section 6. The finite data fix the four relative character values for this test. They do not determine arm weights, a position-dependent propagator, or which occurrence prepares the branches.

## A comparison between two finite spatial descriptions

The preceding obstruction coexists with an invertible native comparison between two coordinate systems on $G_{1800}$. In the selected Audit 040 registrations with image axes $(ab,a,b)$, write $h$ for the order-five frame transport, $m$ for Audit 013’s relabeling, and $q_j$ for the pair quotient in frame $j$. In fixed native coordinates, put $[x,y]_a=\{(x,y),(ax,ay)\}$. The map 

```math
\Phi_j(q_j(x,y))=[m h^{-j}x,m h^{-j}y]_a
```

 respects both representatives because $m h^{-j}$ conjugates the frame deck to $a$. It is bijective and sends the quotient edges to the native quotient edges. If $U_j$ is the transport of both coordinates by $h$, then $\Phi_{j+1}U_j=\Phi_j$, including the wrap from frame 4. The within-frame turn is carried to $T[x,y]_a=[ab\,y,x]_a=[by,ax]_a$. The transported turn on the full carrier is $F(j,z)=(j+1\bmod5,Tz)$. We reran the independent integer crosswalk ([“<span class="nocase">TRC-GRAV-014: Gravity as Collective Native Reciprocal Coupling</span>” 2026](#ref-trc014)) for all four registrations, checking in total twenty frame graphs with 1,800 vertices and 7,200 edges each. $F$ has 450 cycles of length 20. The separately replayed NRR-043 rank-eight linear embedding of paired flux coordinates into functions on this carrier uses numerical rank selection (tolerance $10^{-8}$). Its seed is $(0,0)$; its smallest retained singular value is about $0.02942$. Neither construction specifies a spacetime connection.

#### The decorated mixed sector.

In the twelve-section $S_3\times D_8$ closure model, $E\otimes W$ is the unique mixed irreducible of real dimension four. Its factor algebras $M_2(\mathbb R)\otimes I$ and $I\otimes M_2(\mathbb R)$ are real mutual commutants. The triality structure yields a pair $\{J,-J\}$ with $J^2=-I$ exchanged by odd sheet permutations ([Cave 2026a](#ref-mixedtriality), Theorem 5.2 and Prop. 6.1). This uses a decorated section registration. The graph alone has 960 eligible registrations and 160 candidate projectors. Our replay checks the registered collision model, leaving its original connection reconstruction as an inherited premise. The complex two-space obtained by choosing $J$ does not supply a native action of spacetime rotations or a spin analyzer. A proposed quaternion action must pass the generator and readout tests in Section 5.3.

# What an oriented flux measurement retains

In the oriented-edge Euclidean metric, the signed, face-tagged orbit-19 kernel gives $D=P_C K_{19}(P_U\otimes P_V)$ restricted to the two six-dimensional harmonic sectors. Write $\mathcal F$ for its four-dimensional coexact target. The rational projector denominators are $160,60,60$ for $P_U,P_V,P_C$ in these edge coordinates. The face label in the kernel is an unsigned context tag. We rebuilt the certificate byte-for-byte from six pinned Git blobs. The integer verifier gives $DD^*=(3/16)I_{\mathcal F}$ and $\|D\|_F^2=3/4$. Thus the kernel in $U\otimes V$ has dimension 32, the four nonzero singular values equal $\sqrt3/4$, and the responding projector is $(16/3)D^*D$. Known nonzero scaling preserves observation fibers ([Cave 2026b](#ref-fourflux), Theorems 1–2 and Props. 1, 8–9). The paired-register $Q(c,d)=(d,-c)$ preserves separations of jointly transported records. These statements supply no encounter selection rule or physical energy calibration. In this target the literal deck actions of indices 124 ($b$) and 65 ($ab$) both equal $-I$; index 326 ($a$) equals $I$. No flux-only readout distinguishes the first two actors on the same preparation.

The November synthesis gives a reference-relative half-turn with a $2+2$ flux eigenspace split, an eight-step private-state return and a four-step visible return for its declared controller. Its Sec. 7 certifies spanning by four product responses while leaving the specific half-turn matrix in that source basis uncomputed ([“<span class="nocase">Thalean Relational Becoming: Native Four-Flux Coupling, Hidden-Sheet Distinguishability, and Registered Encounter History</span>” 2026](#ref-becomingsynth)). The later Thalion specification uses another marked history action and a held receiver frame ([“THALION: The Thalean Atom” 2026](#ref-thalionspec)). A product witness for that construction and the examples below do not identify every earlier half-turn or provide an autonomous physical preparation.

#### Three different preparations.

For the lift-order test take $u=P_U e_0$, $v=P_V e_1$, prepare $v\otimes u$ and admit both orders of factor exchange and twisting the first factor by $ab$. The orbit-19 outputs have oriented edge 6 equal to $\pm1/1920$ with squared norm $23/153600$ ([“<span class="nocase">G60 Terminal Sign Witness, G9000 Terminal Detector, NRR043 Support Audit, Vertex-8 Flux Line, Vertex-8 Calibration, and G9000 Native Reference</span>” 2026](#ref-fluxpackages)). Norm-only observation loses the control choice. This is a prepared ordered field. A point on a spatial orbit is a different input. Starting from vertex 848 the archived NRR-043 rows are zero along all twenty forward steps because its seed support is confined to the diagonal and twisted diagonal, absent on this orbit. A different prescribed spatial field, the projected oriented edge of an adjacent pair and zero elsewhere, yields edge 0 equal to $+1/30,-1/30$ at steps 5 and 15 from 848, both with squared norm $1/30$. The positive and negative results refer to different detectors.

#### The vertex-8 calibration.

At vertex 8, order the two roots by the inverse spatial exchange at the terminal pair. For each orbit-19 tag, count first-edge endpoints in distance shell 1 of the first root, second-edge endpoints in shell 2 of the second root, multiply the counts and their two input face-incidence signs, sum, and project on $U\otimes V$. The certified signed kernel is then applied. This admitted rule was selected in a shell search. The eight-element stabilizer fixes a one-dimensional flux space: its averaged projector on the target equals $f f^*/\|f\|^2$. The ordered rules $(1,2)$ and $(2,1)$ produce distinct rank-one tensors. Their responses obey $f=f_{12}$, $f_{21}=-2f$, with $f[6]=1/1920$, $\|f\|^2=1/15360$, and $\|f_{21}\|^2=1/3840$. Invariance singles out a line, while the rule and detector convention supply its orientation ([“<span class="nocase">G60 Terminal Sign Witness, G9000 Terminal Detector, NRR043 Support Audit, Vertex-8 Flux Line, Vertex-8 Calibration, and G9000 Native Reference</span>” 2026](#ref-fluxpackages)).

Let $b=0,1$ select the two rules. Positively rescale the second response by $1/2$. Let $t=0,1$ select 5 or 15 forward steps from vertex 8 (terminal IDs 0 and 488, both in frame zero). Under the inverse-exchange readout the complete normalized flux is $z=(-1)^{b+t} f$. Thus $(b,t)=(0,0),(1,1)$ give the same whole flux $f$ and different durations. Exactly one supplement bit is necessary and sufficient when only this flux and frame were retained. With $b$, decode $t=\mathbf1[z[6]<0]\mathbin{\oplus} b$. Recording the terminal spatial ID itself also separates these durations.

A later native-reference construction uses signed shell-1 incidence at the first ordered root and unsigned shell-3 incidence at the second. The projected product gives $w=(-1)^t32 f$ at these two endpoints. Hence $\langle z,w\rangle=(-1)^b/480$ and the ordered readout of this pairing and edge 6 recovers $t$. This test adds a terminal-geometry reference to the apparatus. A separate all-cycles extension admits a spatial-class bit on departure, updates one latch by XOR, and reads it with terminal class; the replay checks both durations at every one of the 9,000 starts. Both constructions require access to their named inputs. Neither is implied by retaining a flux magnitude.

## A native clock projection and its calibration boundary

The signed-incidence input on G9000 gives a concrete positive instance of transport comparison. Its successor $F$ on the five-frame lift of the 1,800-element ordered-pair quotient exchanges the two values of a specified orbit color $c$. The exact producer constructs the vertex actions used for $F$ by matching transformed signed incidence rows. The clock has an additional bit $b$, initialized separately and updated on departure. With $\oplus$ denoting Boolean exclusive or, put 

```math
T(s,b)=(Fs,b\oplus c(s)),\qquad
 \Phi(s,b)=(c(s),b),\qquad
 r(v,b)=(1-v,b\oplus v).
```

 Substitution using $c(Fs)=1-c(s)$ gives $\Phi T=r\Phi$. It also gives the comparison for all iterates. The scalar coordinate $z(v,b)=i^{v+2b}$ satisfies $z(r(v,b))=iz(v,b)$, as one checks on the four input pairs. This is an explicit intertwiner on the *decorated* transport with its particular color and departure carry. Its image lies in a cyclic orbit. It supplies neither a physical propagation amplitude nor a representation of general spin rotations.

The actual local read sees only $v$. In the declared XOR encounter a freshly prepared receiver $(0,0)$ acquires visible value $b$ while the sender survives. From phase origin $(0,0)$ the joint record $(Q,R)=(b,v)$ reconstructs $n\bmod4$ as $2Q+R$. The first-cycle promise $0\le n<4$ makes this an exact event count. The receiver alone gives $Q=1$ at both two and three events. Even with the full native endpoint and the auxiliary modulo-20 and modulo-10 counters in the replay, the initialized terminal data agree at zero and twenty events on all 9,000 starts. The original producer was rerun on 189,000 joint readouts ([Thalion project 2026b](#ref-ThalionPlanck)). The carrier projection uses the native incidence data. The ready-receiver coupling is the separately declared finite-machine encounter.

The positive-natural calibration labels $1$ and $2$ applied to one step give the same native joint read and different calibrated answers. No exact decoder of that read supplies the omitted label. The executable extension also attaches the rational labels $1/2,1,2$ after execution. Two events per symbolic unit is a permissible setup convention. Identifying the convention with a physical length spectrum, an elementary clock or $\hbar$ would require independent physical input.

The parallel result on the width-$k$ cyclic clock separates a historical question from a decision question ([Cave 2026e](#ref-CaveRecovery), Theorems 9–10). With unknown initial visible phase, a supplied start and duration residue can be checked against an endpoint by a uniform linear-time verifier. Without that supplied candidate, all $2^k$ duration residues fit each endpoint. An initialized modulo-$2^k$ carry register realizes the exact $k$-bit minimum for recovery. With no other channel, a deterministic reader of at most $w$ bits per read needs at least $\lceil k/w\rceil$ reads for $w>0$. These assumptions apply to a scalable clock family. They imply no classical complexity separation.

There is also a static way to label the spatial turn. In the 1,800 labelled pairs of the signed-incidence quotient, $T^2$ is the deck involution, $T^4=1$, and each orbit has four points. Choose its least labelled pair as origin and assign $i^k$ to its $k$th iterate for $0\leq k<4$. Then transport multiplies the label by $i$ and the deck involution negates it. For instance one cycle is $(0,0),(8,0),(8,8),(0,8)$. Its first and third entries have the same unordered deck class and opposite phases. One extra bit resolves the two representatives when that bit is accessible. The full labelled pair and the origin convention already suffice without a running memory. This coordinate chart, the augmented departure-carry clock, and the primitive character on the 240 actors answer different questions.

This particular vertex coordinate cannot by itself generate a two-path phase shift on a common labelled endpoint. The edge multipliers defined by $u(p,q)=\Phi(q)/\Phi(p)$ telescope to $\Phi(p_{\rm end})/\Phi(p_{\rm start})$. Every closed lifted path has product one, and two paths with the same lifted endpoints have identical products. A path closing only in the deck quotient can end at $Bp$ upstairs, with relative multiplier $-1$. Combining it coherently with a path ending at $p$ requires an actual identification of those output fibers and its readout. More general connections and propagation weights are unconstrained by this telescoping example.

#### Figure 1. A spatial four-cycle.

$(0,0):1\to(8,0):i\to(8,8):-1\to(0,8):-i\to(0,0):1$. Opposite corners have the same deck-quotient reading.

## A native product preparation and a signed phase plane

The four-address product search in the December 4 specification (([“THALION: The Thalean Atom” 2026](#ref-thalionspec)), sections 6–9) can now be closed for its selected marking. Audit 173 selects history actors $R$ at index 3, $S$ at index 325 and $H=R^2$ at index 2. We matched all 480 vertex permutations from the cache named by Audit 173 to the signed cochain archive, then matched each complete signed edge and face action to the orbit-19 certificate. The vertex-edge incidence identity was checked for every actor. On the audited harmonic source and coexact output sectors the literal deck at index 326 acts as the identity. It is distinct from $H$. The general upstream Audit 173 retains its original candidate status. The following result is a separate exact computation on those specified arrays.

Let $u_0=P_A e_8$, $v_0=P_B e_{10}$, and let $D$ be the unrescaled orbit-19 coupling. The edge-0 numerator of $D(u_0\otimes v_0)$ is 900 with denominator $160\cdot60\cdot60$, hence the coordinate is $1/640$. On each factor use the joint projector $P_{\alpha,\sigma}=(I+\alpha H)(I+\sigma S)/4$. At the identity preparation define $u=P_{\alpha,\sigma}u_0$, $v=P_{-\alpha,\sigma}v_0$ and $f=D(u\otimes v)$. In the specified Euclidean signed-edge metric the complete identity census is 

```math
\begin{array}{c|rrrr}
 (\alpha,\sigma)&(+,+)&(+,-)&(-,+)&(-,-)\\\hline
 \|f\|^2 &0&1/61440&3/81920&0 .
\end{array}
```

 The second column supplies a reflection-fixed tensor with both literal factors negated by $S$. The third supplies a nonzero tensor with both factors fixed individually. Thus the stronger reported third-candidate contract has an independent witness in this order. The third flux is exactly $3/2$ times the second. Nothing here reproduces a historical run log byte for byte. The replay includes all 120 coordinates of each winning factor and both reference vectors. For the third column, the reduced denominators of $u,v,f,Rf$ are $64,120,2560,2560$, respectively. With that common output denominator the first four entries of $f$ are $(2,-2,2,-2)$ and of $Rf$ are $(-2,-2,2,2)$.

For either success, $Sf=f$, $R^2f=-f$, and $Rf\perp f$ with equal norm. In the preparations with exponent $k=v_a+2t_a$ the input is $(R^ku)\otimes(R^kv)$, with address bits $(v_a,t_a)$. The replay checks both generator equations on all four codewords. The addresses $00,10,01,11$ give $f,Rf,-f,-Rf$, respectively. With $\ell_0(c)=\langle f,c\rangle/\|f\|^2$ and $\ell_1(c)=\langle Rf,c\rangle/\|f\|^2$, the exact decoder on this code is $v_a=\ell_1^2$ and $t_a=(1-\ell_0-\ell_1)/2$. A bare norm identifies none of the four. Holding the reference pair or providing its known transported version is essential to this coordinate decoder.

There is an explicit intertwiner on the real plane $P=\operatorname{span}_{\mathbb R}(f,Rf)$. In normalized plane coordinates $\Phi(c)=\ell_0(c)+i\ell_1(c)$ one has 

```math
\boxed{\Phi(Rc)=i\Phi(c),\qquad
          \Phi(Sc)=\overline{\Phi(c)}\qquad(c\in P).}
```

 Indeed, $R$ sends the ordered basis to $(Rf,-f)$, while $S$ sends it to $(f,-Rf)$. The equations extend to every word in the marked dihedral generators, hence give the edge comparison on their one-object groupoid, with $P$ as its representation fiber. They define a real isometry when the source norm is scaled by $1/\|f\|$. On the unscaled plane the isometry is $\|f\|\Phi$. This construction uses a particular nonzero preparation, metric and marked history action. It does not identify the plane with the companion subgroup’s scalar character, a physical spin carrier, or the output of an unrestricted interferometer.

In particular, for $c=f,Rf,-f,-Rf$ the relative squared norms $\|r+c\|^2/\|f\|^2$ for $r=f$ are $(4,2,0,2)$ and for $r=Rf$ are $(2,4,2,0)$. Thus the reference table of section 6 has an exact instance on actual native vectors. The coherent addition of two prepared arms with independently specified propagation weights, and the conversion of the squared norm into a detection law, are extra apparatus assumptions. The native $D$ prepares the vectors in the declared family. It supplies neither an autonomous encounter selector nor a source law for frame dragging.

#### Two inequivalent optical extensions of the same native data.

There is a sharp boundary even on this identified plane. In one extension choose $R$ itself as multiplication by $i$. With $e=f/\|f\|$, $\langle e,Re\rangle_{\mathbb C}=i$, and $S$ acts by conjugation. In another take the usual complexification $P\otimes_{\mathbb R}\mathbb C$ with $e,Re$ an orthonormal complex basis. Extend both real matrices by complex linearity. Here $\langle e,Re\rangle_{\mathbb C}=0$. The two models agree on the norm of every real linear combination and on both native reference rows. Yet an independently calibrated propagation multiplier $i$ applied to the second arm yields 

```math
\|e+i Re\|^2=0\quad\text{on the complex line},\qquad
  \|e+i Re\|^2=2\quad\text{on the complexified plane}.
```

 Thus even complete real-plane norm data and this finite rotation do not specify how an external phase control couples to the plane. In the complex-line interpretation only the rotation subgroup acts complex-linearly. A reflected arm modeled by conjugation also needs a different contract from the complex-linear unitary paths in section 6.

## Testing a proposed quaternion lift

Let $Q_8=\{\pm 1,\pm\mathbf i,\pm\mathbf j,\pm\mathbf k\}$. The quotient by its central sign is isomorphic to $V_4$. Every scalar character into $\mathbb C^\times$ sends the group commutator $[\mathbf i,\mathbf j]=-1$ to $1$, so every such character factors through that quotient. In particular the character of the cyclic subgroup $\langle\mathbf i\rangle$ sending $\mathbf i$ to $i$ has no extension to a scalar character of $Q_8$. In an added two-component complex space set 

```math
A=\begin{pmatrix} i&0\\0&-i\end{pmatrix},\qquad
 B=\begin{pmatrix} 0&1\\-1&0\end{pmatrix}.
```

 They are unitary, have determinant $1$, square to $-I$ and obey $AB=-BA$. The eight matrices $\pm I,\pm A,\pm B,\pm AB$ are distinct. Thus there is a faithful matrix model of this candidate, including its central sign. The numerical dimension of a native sector cannot certify that it implements these matrices.

There is a useful obstruction to descent. Suppose a native loop $w$ fixes every point in its source fiber, and the proposed image of this same loop acts by $-I$ in a complex vector space. Composing the edge intertwining equations would give $\Phi(s)=-\Phi(s)$ for every input, so $\Phi=0$. This argument also applies to a set map into the vectors. In particular it rules out a nonzero intertwiner from a $V_4$-factored action to the faithful signed matrices for the two generator images above whenever their commutator is an admitted loop at the same base point. If only rays are retained the central sign acts trivially, so the argument no longer rules out a ray map and a single ray readout loses precisely the sign in question. A reference arm can reveal that sign when it stays coherent and has the requisite nonzero overlap. An added lift must give an edge rule, base identification, and source fiber on which the relevant central action survives. Finite matrix relations alone do not specify how a laboratory rotation, source spin, or analyzer produces that action.

# Interference as a transported comparison

Fix a pure unit vector $s$ at the input, two coherent alternatives, and unitary maps $U_L(x),U_R(x)$ to the same detector fiber. Use the inner product conjugate-linear in its first slot. At screen position $x$, let $a_L(x),a_R(x)$ be independently specified scalar propagation amplitudes. The detector is linear in incident intensity and sums over unresolved internal components. Addition of complex amplitudes and the squared-norm rule are assumptions of this extension. These are familiar quantum rules ([Feynman 1948](#ref-feynman1948)). A native reversible action alone supplies neither. Expansion gives 

```math
\begin{aligned}
 \Psi(x)&=a_L U_Ls+a_R U_Rs, \\
 I(x)&=|a_L|^2+|a_R|^2+
 2\operatorname{Re}\!\left[\overline{a_L}a_R\,c(x)\right],
 & c(x)&=\langle s,U_L^\dagger U_Rs\rangle.  
\end{aligned}
```

 The overlap satisfies $|c|\leq 1$. If both maps arise from a common connection and paths with matching endpoints, $U_L^\dagger U_R$ is transport around the loop obtained by following $R$ and returning on $L$. A comparison of two arbitrary control operations requires no such connection. For a nondegenerate adiabatically transported eigenline, one may assign a geometric phase to its connection under the hypotheses of Berry and Simon ([Berry 1984](#ref-berry1984); [Simon 1983](#ref-simon1983)). In an action-based model the weight can contain $\exp(iS/\hbar)$ ([Feynman 1948](#ref-feynman1948)). In either case the bookkeeping must assign each phase once. Moving a scalar factor $e^{i\theta_j}$ into $U_j$ and $e^{-i\theta_j}$ into $a_j$ leaves the arm unchanged. No value of $\hbar$ is obtained by this reassignment.

#### What can a reference identify?

For a repeatable preparation and the same unknown overlap $c$, subtract the calibrated backgrounds at settings $k$. The resulting ideal measurements have coordinates $2\operatorname{Re}(w_k c)$ with $w_k=\overline{a_{L,k}}a_{R,k}$. On the entire complex unit disk these measurements identify $c$ exactly if and only if the rows $(\operatorname{Re}w_k,-\operatorname{Im}w_k)$ span $\mathbb R^2$. Indeed, this row matrix acts on $(\operatorname{Re}c,\operatorname{Im}c)$. Rank two gives a left inverse. At smaller rank take zero and a sufficiently short nonzero vector in its kernel. Both are in the disk and have equal observations. This full-disk domain is physically attainable in the declared two-component model: take input $e_1$ and a unitary with first column $(c,\sqrt{1-|c|^2})$. The experiment determines only this matrix element. Even the entire complex overlap gives identical data for the distinct operations $I$ and $\operatorname{diag}(1,-1)$ on input $e_1$. With drifting preparations or unknown arm weights the row test does not apply.

For general vectors $v,u$, direct expansion gives the exact identity 

```math
\|v+u\|^2-\|v-u\|^2=4\operatorname{Re}\langle v,u\rangle .
```

 A common final unitary preserves both norms, including a common phase. Changing input and output coordinates by $S,W$ sends $s$ to $Ss$ and $U_j$ to $WU_jS^\dagger$ and leaves the entire intensity fixed. Reversing one sign reverses the cross term. The change is visible at that setting exactly when its real part is nonzero. Orthogonal unresolved internal states give zero overlap. For arms of equal magnitude, varying only their relative phase gives visibility $(I_{\max}-I_{\min})/(I_{\max}+I_{\min})
=|c|$, assuming nonzero throughput. Englert gives a visibility bound when a path marker is included ([Englert 1996](#ref-englert1996)). Complete which-way information and loss of interference here refer to the specified unconditioned detector.

<div class="center">

| relative setting $z$ | $J_1(z)$ | $J_i(z)$ |
|:--------------------:|---------:|---------:|
|         $1$          |        4 |        2 |
|         $i$          |        2 |        4 |
|         $-1$         |        0 |        2 |
|         $-i$         |        2 |        0 |

</div>

Here $J_r(z)=|r+z|^2$ in common ideal intensity units. With the phase alphabet restricted to the four rows, the pair of means distinguishes every setting. A bare norm gives the same answer for all four. One Cartesian reference leaves a pair unresolved. If the apparatus admits arbitrary calibrated references, even one can suffice on this finite domain: $r=1+2i$ gives $8,10,4,2$ respectively. The reference alphabet is part of the experiment. To make the sample/mean distinction concrete, take equal incident arms and a lossless balanced two-output recombiner. For unit $r,z$ its plus-port probability is $J_r(z)/4$. With independent pulses at $r=1,i$, the outcome $(+,+)$ occurs with probability $1/2$ under each of $z=1,i$. The distinct pairs of means do not supply zero-error decoding from these two clicks.

#### A physical screen requires spatial propagation.

Take monochromatic, mutually coherent, uniformly illuminated rectangular slits of width $b$, center separation $d>b$, and a distant screen at $L$. In scalar Fraunhofer diffraction the slit integral of $e^{ik y\sin\theta}$ gives a common factor $\operatorname{sinc}(\pi b\sin\theta/\lambda)$ and opposite center phases $\pm\pi d\sin\theta/\lambda$. Here $k=2\pi/\lambda$ and $\operatorname{sinc}(t)=\sin(t)/t$ by continuity at zero. At small angles $\sin\theta\simeq x/L$. For an internal comparison that is uniform over the slits and constant across the plotted field, the intensity normalized to the aligned on-axis maximum is therefore 

```math
\frac{I(x)}{I_0}=
 \tfrac12\operatorname{sinc}^2\!\left(\frac{\pi b x}{\lambda L}\right)
 \left[1+\operatorname{Re}\!\left(e^{2\pi i d x/(\lambda L)}c\right)\right].
```

 For $c=1$ this is the ordinary double-slit prediction in flat spacetime ([Ling, Sanny, and Moebs 2016](#ref-openstaxoptics)). The fringe factor has pitch $\lambda L/d$. The finite envelope can shift actual local maxima and suppress an order altogether. The first envelope zeros occur at $x=\pm\lambda L/b$. With the sign convention displayed, a known phase $\arg c$ translates the fringe factor by $-(\lambda L/d)\arg(c)/(2\pi)$, while the envelope stays fixed. A phase label drawn from a native cyclic character could supply $c$ in an added, calibrated implementation. It contains no slit width, wavelength, illumination law, detector efficiency, or screen distance. A fitted shift alone cannot distinguish different sources of the same relative phase.

<figure>
<img src="../paper/figures/slit_screen.png" />
<figcaption>Predicted relative intensity for <span class="math inline"><em>λ</em> = 500</span> nm, <span class="math inline"><em>L</em> = 4</span> m, <span class="math inline"><em>d</em> = 0.20</span> mm and <span class="math inline"><em>b</em> = 0.050</span> mm. The fringe factor has a 10 mm pitch and the envelope first vanishes at 40 mm from the center. A relative minus sign moves fringes by half a period. An orthogonal internal marker removes them at this unresolved detector. The curves use prescribed optical parameters and are floating-point evaluations of the displayed model. No detection counts were sampled.</figcaption>
</figure>

# What the native analyzers can distinguish

Three observations have different mathematical types. A common-input flux experiment sees $\rho(b)=\rho(ab)=-I_4$ for the two distinct registered returns of G60. A fiber comparator that retains initial and final coordinates in one calibrated chart can recover their difference with one bit. For instance the native words $(0,1,2,3,4,0)$ and $(0,1,8,7,9,0)$ return $b$ and $ab$ in the cited convention. The consolidated amendment takes precedence over the earlier abstract and conclusion ([Cave 2026g](#ref-caveTOM025)). Its vertex permutation module has seven sign-covariant operator directions, the four-flux endomorphism space has zero, and the distance-at-most-two vertex subspace has one. The 240-term commutator synthesis uses the target operator’s coefficients. Its separate quantum pointer construction assumes an instrument and Born weights. An external coherent reference can detect a relative sign when the two operators differ by that sign. Two identical operators on the same prepared input remain identical with that reference.

#### Shared history and operator capacity.

The native-edge control chooses $g\in V_4$ uniformly, before either setting, and prepares $(ge,bge)$ on two copies of the edge fiber above $e=(0,16)$. Both parties have two local binary settings. Every trial contributes. For each fixed local response assignment, 

```math
A_0(B_0+B_1)+A_1(B_0-B_1)\in\{-2,2\}.
```

 Averaging over any common, setting-independent distribution gives $|S|\leq2$, including local stochastic responses. With four equally weighted histories the census of 65,536 assignments gives counts $(4096,16384,24576,16384,4096)$ at $S=(-2,-1,0,1,2)$ ([Cave 2026d](#ref-caveEPR); [“Native EPR Bridge Checkpoint” 2026](#ref-coriEPRControl); [Bell 1964](#ref-bell1964); [Clauser et al. 1969](#ref-chsh1969), [1970](#ref-chsh1970)). The pairing and uniform law specify this preparation.

A different construction takes six rank-one projectors in each native three-dimensional mode of characters $(\chi(a),\chi(b))=(-1,\pm1)$ with squared pair overlap $1/5$. Two distinct reflections $2P-I$ admit the real pair 

```math
Z=\mathrm{diag}(1,-1,-1),\qquad
 R=\tfrac15\begin{pmatrix}-3&4&0\\4&3&0\\0&0&-5\end{pmatrix}.
```

 For $\mathcal B=Z\otimes(Z+R)+R\otimes(Z-R)$ the characteristic polynomial is $(z-2)^3(z+2)^2(z^2-36/25)(z^2-164/25)$. Thus $\|\mathcal B\|=2\sqrt{41}/5$. Its maximal eigenvector attains the positive norm under Hilbert expectation. The maximally mixed state on this same nine-dimensional space gives only $2/9$. Attainment as a native experiment requires a reachable preparation, admitted instruments, and justified outcome weights. The September manuscript distinguishes these steps in Theorems 7.1–7.2 ([Cave 2026d](#ref-caveEPR)). The associated three snapshot producers reproduced their original outputs byte for byte, including 129,600 native vertex-feature equations ([“Native EPR Bridge Checkpoint” 2026](#ref-coriEPRControl)).

#### Which swap acts?

The diagonal-$d$ quotient of $G60\mathbin{\square}G60$ admits the isometric embedding $f\otimes g\mapsto\sqrt2 f(u)g(v)$ in counting norm exactly when $\chi(d)\psi(d)=1$ for a nonzero product of the specified character modes. The bare factor exchange is well defined because it commutes with $(d,d)$. Its effect on the embedded functions was replayed at all 1,800 quotient fibers for each admitted ordered placement.

<div class="center">

| Ordered modes                     | Admitted quotients | Effect of bare exchange |
|:----------------------------------|:-------------------|:------------------------|
| $V_+\otimes V_+,\ V_-\otimes V_-$ | $d=a,b,ab$         | six invariant 9D images |
| $V_+\otimes V_-,\ V_-\otimes V_+$ | $d=a$              | exchanges two 9D images |

</div>

Each invariant same-mode image has a three-dimensional exchange-odd subspace $\bigwedge^2 V_\pm$. Its complete nine-dimensional image contains a six-dimensional even subspace as well. Odd native diagonal actors that exchange the two modes and bare factor exchange act differently. A deck-decorated exchange may also acquire a character sign. A claim of swap stability must name both the actor and the selected subspace.

#### The signed history table.

In the archived history basis, $B$ is the oriented edge-by-pentagon incidence with 30 rows and 12 columns. Reconstructing its Gram and applying the saved signed chart gives $K=B^\mathsf{T}B-5I\sim X\otimes C$, where $X=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ and the actual archived conference matrix is ([“<span class="nocase">Structure registry: registered history conference operator and Clifford measure audits</span>” 2026](#ref-coriRegistry)) 

```math
C=\begin{pmatrix}
0&1&1&1&1&1\\1&0&-1&1&-1&1\\1&-1&0&-1&1&1\\
1&1&-1&0&1&-1\\1&-1&1&1&0&-1\\1&1&1&-1&-1&0
\end{pmatrix},\qquad C^2=5I.
```

 Take $Q=X\otimes I_6$, $T=I_2\otimes C/\sqrt5$ and set $\rho=B^\mathsf{T}B/60$ in the corresponding chart. The two involutions commute. Each joint projector $(I+qQ)(I+tT)/4$ has rank three and its trace against $\rho=(I+QT/\sqrt5)/12$ is 

```math
w(q,t)=\tfrac14(1+qt/\sqrt5).
```

 These are spectral masses of a specified normalized Gram. To give an explicit statistical control, draw $(q,t)$ with this distribution independently of the setting choices on every admitted trial. Allow all six axes per side, count every outcome, use fixed chart signs, and freeze $\eta=\pm1$. Use $a=\eta q$ and, for $i\ne j$, $b=-C_{ij}\eta t$. Use the separate same-axis rule $b=-a$. Equivalently these rules prescribe the conditional means as an ideal ensemble without sampling any finite counts. The resulting law and correlations are 

```math
p_{ij}(a,b)=\tfrac14(1+ab E_{ij}),\qquad
 E_{ij}=\begin{cases}-C_{ij}/\sqrt5&i\ne j,\\-1&i=j.\end{cases}
```

 Distinct-axis cells are strictly positive, the diagonal has two zero cells, and both marginals equal $1/2$ for every setting pair. All 36 tables are normalized. Axis switches $C_{ij}\mapsto d_i d_j C_{ij}$ and $(a,b)\mapsto(d_i a,d_j b)$ preserve the relabeled probabilities. Global $\eta$ reversal flips both outputs. The diagonal has separate provenance from the off-diagonal Gram prescription ([“<span class="nocase">EPR joint chiral transduction: heralded conditional Hilbert table, local-table obstruction and algebraic assembly</span>” 2026](#ref-coriEPR042); [“<span class="nocase">Registered measure correspondence: contextual multiplexing, local projector interface, face instrument boundary and program reclosure</span>” 2026](#ref-coriMeasure022)).

The displayed $b$ is an explicitly joint comparison. At $j=2$, $q=t=\eta=1$, the two admissible contexts $i=0,1$ have $C_{02}=1$ and $C_{12}=-1$. A Bob-side response using only $(j,q,t,\eta)$ receives identical inputs and would have to output both signs. Exact local implementation of *this deterministic rule* is impossible on that input contract. The computed half marginals do not supply it. For the publicly fixed quartet $i=0,1$ and $j=0,2$ (B-plus sector, no flips), the signed $S$ is $-1-3/\sqrt5$, in the convention above. Its magnitude excludes all positive, setting-independent mixtures of local answer tables. The setting-independent Gram sampling law was declared for this illustration. No native independent trial process or experimental count rate is assumed to have been derived.

Program 02 goes beyond the earlier operator paper under a separate contract. Its pre-setting $h=1$ branch selects the antisymmetric line. Conditioning precedes settings and uses no outcome information. Its native joint contraction, projective symmetry and rank-three kernel determine the binary *algebraic* weights with this same quartet score. Audits 039 and 042 replayed on deposited inputs. The assembly contains a conditional common-adjoint face binding and leaves operational frequency open ([“<span class="nocase">EPR joint chiral transduction: heralded conditional Hilbert table, local-table obstruction and algebraic assembly</span>” 2026](#ref-coriEPR042)). Program 03 provides a bounded-discrepancy registration construction and ideal local setting operators on a joint preparation. Its concrete face contrast, axis binding, and native provenance of growing nonperiodic history remain open. Audits 016, 019 and 020 replayed. We inspected the deposited reclosure 022. Its published tree lacks input 021 for a fresh aggregate run ([“<span class="nocase">Registered measure correspondence: contextual multiplexing, local projector interface, face instrument boundary and program reclosure</span>” 2026](#ref-coriMeasure022)). These results concern a different instrument from a literal wing locally evaluating $C_{ij}$.

#### An explicit native intertwiner and its limit.

For an actual positive correspondence, take the real twelve-coordinate representation of the supplied native automorphisms on signed face-rotation pairs. The coefficients track whether conjugation carries the chosen rotation to the target representative or its inverse. The target is the signed action on twelve registered pentagons, where reversing a pentagon changes its sign. In zero-based indices define $Le_k=s_k e_{p_k}$ with 

```math
\begin{aligned}
p&=(2,7,1,9,4,10,8,5,6,3,11,0),\\
s&=(1,-1,1,-1,1,1,1,-1,1,-1,1,-1).
\end{aligned}
```

 For each of the 480 supplied actors, the archived matrices satisfy $L U_{\rm face}(g)=U_{\rm hist}(g)L$. Equivalently this is the desired edge equation on the one-object group of these representation operators, with $\Phi=L$. It also takes the independent face golden operator and grading to their history counterparts in the fixed signs. The two such signed lifts in the archived crown-bijection family are $L,-L$. The group enumeration and rotation choices are upstream premises. We checked every matrix equality on the supplied actors ([“Thalean Structure Sweep 2” 2026](#ref-coriSweep2)). No spacetime connection or spin representation enters this identity.

A distinct contract takes $\bigwedge^2 V_\chi\otimes E_5$, where $E_5$ is the four-dimensional nonconstant frame module for the cyclic five-frame register. The map must preserve $J,Z$ and the legitimate 240-element deck-fixing actor subgroup on a single mode. For each mode the simultaneous system on 144 entries has rank 142. The two-dimensional space of intertwiners has joint image of dimension six, and an individual map attains six. No invertible 12D map satisfies these constraints. Pairing the modes permits the odd actors to exchange them. The original paired grading has zero Hom space. Assigning opposite grading signs to the two modes compensates that exchange and yields a different, parity-covariant contract. Its 24D source is isomorphic to *two* history copies via a metric-transporting stacked map. No Euclidean unitarity of the raw matrix is implied.

For a quotient to one history copy the full real map family is $(\alpha I,\beta I)U$, with $(\alpha,\beta)\ne(0,0)$. Descent requires its kernel to be invariant. For both the pure frame shift and oriented difference the resulting common condition in $t=\alpha/\beta$ is $t^2-t+(3-\sqrt5)/2=0$. Its discriminant $-5+2\sqrt5$ is negative, and $\beta=0$ also fails. The positive squared current descends for *every* such quotient as $(5I+K_{\rm hist})/2$ in the corresponding target chart. This is a concrete example of retained magnitude with lost directed dynamics. It concerns the specified real maps, operators and metrics. The signed crown map above and this rank obstruction apply to different sources. Neither establishes a gravitational source law or a spin instrument ([“Thalean Structure Sweep 2” 2026](#ref-coriSweep2)).

# What would identify a rotating source or a physical spin?

## One clock and a guided circular route

Consider two pulses emitted at the same event, guided in opposite directions around a stationary, reciprocal, evacuated circular path. A clock attached to the guide at the emitter compares the two returns. This idealization neglects mirror delays, dispersion and backscatter. It needs no synchronization of remote clocks. Write $+$ for increasing azimuth in a fixed orientation, and choose $t$ in seconds in a stationary chart adapted to the guide. Along the circle write 

```math
ds^2=A\,dt^2+2B\,dt\,d\phi+C\,d\phi^2,
 \qquad A<0,\quad C>0.
```

 The coefficients are constant on the circle. Solving the null quadratic and taking the future root gives $dt=(-B/A)d\phi+(\sqrt{B^2-AC}/(-A))|d\phi|$. The even term cancels between the routes. The coordinate and clock differences are therefore 

```math
\Delta t=t_+-t_-=-4\pi B/A,\qquad
 y=\Delta\tau=\sqrt{-A}\,\Delta t/c=4\pi B/(c\sqrt{-A}).
```

 These equations specialize the stationary Sagnac integral of Costa and Natário ([Costa and Natário 2021](#ref-costa2021)), Sec. 2.1. The pulses are constrained to a guide. Freely orbiting test masses obey a different equation.

Prescribe the exterior Kerr metric in Boyer–Lindquist coordinates with source mass $M$, signed axial angular momentum $J$, and a guide held at fixed equatorial coordinate radius $r>2GM/c^2$ and fixed azimuth relative to infinity. This is an accelerated apparatus. Set $f=1-2GM/(c^2r)$. The equatorial coefficients needed for this observer are $A=-c^2 f$ and $B=-2GJ/(c^2r)$. The resulting signed proper delay is 

```math
y_K(J)=-\frac{8\pi GJ}{c^4r\sqrt f}.
```

 In this prescribed geometry it is exact. Its leading weak-field value is $-8\pi GJ/(c^4r)$. Here $GJ/(c^4r)$ has units of seconds. To apply the formula to a material source requires a justified exterior approximation, including bounds on multipoles and other nonreciprocal delays. A clock comparison alone does not supply the radius convention or angular momentum.

With orientation fixed, source reversal $J\mapsto-J$ flips $y_K$ and $J=0$ yields zero for this static apparatus. Reversing the oriented route reverses the sign of its odd integral. Exchanging the route labels changes the reported sign without changing either return event. Steering the pulses through different physical ports is a separate intervention. If the apparatus rotates at angular rate $\Omega$ relative to the given chart, use $\phi'=\phi-\Omega t$ and the new worldline $\phi'=\mathrm{const}$. Its coefficients are $A'=A+2\Omega B+\Omega^2 C$, $B'=B+\Omega C$. Timelikeness requires $A'<0$. A passive rewrite of the original static worldline leaves its proper-time readings unchanged.

#### An exact collision on the signed-delay record.

Even when $M$ and $r$ are fixed, a zero-spin Schwarzschild source and a moving apparatus can give the same $y$. For that second history 

```math
y_0(\Omega)=\frac{4\pi r^2\Omega}{c^2\sqrt{f-(r\Omega/c)^2}} .
```

 For any real target $y$ let $k=yc/(4\pi r)$ and set $r\Omega/c=\sqrt f\, k/\sqrt{1+k^2}$. This timelike worldline gives $y_0(\Omega)=y$. Taking $y=y_K(J)\ne0$ produces opposite answers to the question of source spin on the same signed-delay observation, including the same $M$ and $r$ if supplied. Taking $M=0$ in the rotating-apparatus formula also recovers the ordinary flat-spacetime Sagnac effect. The collision concerns a contract retaining the signed delay. A fuller record may include independent inertial tracking of the guide, the separate absolute return times or other metric measurements. The proof makes no claim of equality of such records.

For scale, prescribe $M=2.0\times10^{30}\,\mathrm{kg}$, $J=10^{41}\,\mathrm{kg\,m^2\,s^{-1}}$, $r=10^7\,\mathrm m$, $c=299792458\,\mathrm{m\,s^{-1}}$, and $G=6.67430\times10^{-11}\,\mathrm{m^3\,kg^{-1}\,s^{-2}}$ independently of the output. Equation (3) gives $y_K\simeq-2.08\,\mathrm{ns}$. An apparatus rotating near $-1.49\times10^{-7}\,\mathrm{rad\,s^{-1}}$ around the zero-spin source has the same delay. These illustrative SI inputs describe no actual instrument at that radius. In an experiment the mass, geometry, attitude, angular rate, write latency and propagation asymmetries would require calibration and uncertainties. At fixed $M,r$, an absolute delay uncertainty $u$ contributes $c^4r\sqrt f\,u/(8\pi G)$ to the uncertainty of an inferred $J$ under the static Kerr model.

The directional latch can receive tick encodings of these arrivals only after a clock origin, tick length, quantization rule, write delays and routing have been specified. A one-port receipt can certify an order under the timing hypotheses. It carries no general magnitude estimate. A measured $y$ with the static Kerr contract determines $J=-yc^4r\sqrt f/(8\pi G)$. The identification is conditional on that contract and on exclusion or independent measurement of nuisance delays. Numerical equality with a chosen Thalion delay supplies no law from native transport to $J$.

## Different records in three physical experiments

In a spin-$1/2$ model the internal state is a positive trace-one operator $\rho$ on $\mathbb C^2$. A preparation specifies $\rho$. An active rotation through $\theta$ about the unit vector $\mathbf n$ is represented by $U=\exp[-i\theta\,\mathbf n\cdot\boldsymbol\sigma/2]$. A calibrated ideal analyzer along the unit vector $\mathbf m$ returns $b=\pm1$ with probability $\operatorname{tr}(U\rho U^\dagger P_b)$, where $P_b=(I+b\mathbf m\cdot\boldsymbol\sigma)/2$ and $\boldsymbol\sigma$ is the Pauli triple. Changing the basis of every component consistently leaves these probabilities invariant. At $2\pi$, $U=-I$ leaves $\rho$ unchanged. Rotating only one arm in a coherent interferometer introduces a relative sign in its amplitude. Werner and colleagues ([Werner et al. 1975](#ref-werner1975)) observed this comparison through neutron precession in a magnetic field. Source angular momentum, a neutron’s intrinsic spin, the magnetic interaction and the orientation of a detector have separate experimental roles. A discrete internal sign could enter this equation only through a specified representation, a preparation, a controlled coupling and a readout.

Brady and Haldar ([Brady and Haldar 2021](#ref-brady2021)) calculate coincidence probabilities for interfering photons with specified propagation in a classical spacetime. For identical Gaussian packets, a balanced splitter, calibrated relative delay $s$, fixed visibility $0<V\le1$ and inverse time scale $\sigma>0$, their model has 

```math
p_c(s)=\tfrac12[1-V\exp(-\sigma^2s^2/2)] .
```

 A single zero-bias setting produces identical Bernoulli laws for the two signs of $s$, as do any fixed number of independent repetitions at that setting. A known relative bias $b\ne0$ yields distinct laws for $s$ and $-s$ when $s\ne0$, since $(b+s)^2-(b-s)^2=4bs$. This separates a specified pair at the ensemble level. The two settings with biases $0$ and $b$ identify any finite signed delay from their exact probabilities when $V$ and $\sigma$ are known, by recovering both squares and subtracting them. Counting noise, bandwidth, clock calibration and nonidentical packets affect an actual estimate. This is a two-photon model with a coincidence readout. The flat-space double-slit intensity in this paper requires neither source spin nor a coincidence detector.

Gravity Probe B measured orbital gyroscope drift with a guide-star reference ([Everitt et al. 2011](#ref-everitt2011)). That observation probes a different frame-dragging effect. The electromagnetic relative phase for a charged particle in the Aharonov–Bohm analysis ([Aharonov and Bohm 1959](#ref-aharonov1959)) likewise depends on a specified coupling and apparatus. None of these experiments tests whether a native edge implements the proposed transport on physical states. An implementable comparison needs an independently specified source-to-edge coupling, a physical reference, and a preparation and readout model that predicts the measured distribution before comparison with data.

# What closed, and what would test it?

The proposed reading of a screen has a precise meaning. A spatial pattern can record a position-dependent comparison of coherently transported contributions. The observed quantity combines their propagation weights with one prepared matrix element of the relative transport. It does not resolve the two histories separately. The finite construction contributes a four-valued comparison and an obstruction to reading it from an unaugmented endpoint. Fraunhofer propagation, the rule for adding amplitudes, and the conversion of squared norm to detection statistics enter separately.

<div class="center">

| Question                   | Answer under the named contract                                                                                                                                                                                                 |
|:---------------------------|:--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| What travels?              | A specified edge action transports a fiber state. On the marked product orbit, native actions transport two source factors and their coupled flux. In the physical extension two amplitudes arrive in a common detector fiber.  |
| What is retained?          | A bare vertex, an executed actor, an auxiliary carry, an oriented reference, a latch pair and a complete count transcript are six different records. Each experiment names its own.                                             |
| What is observable?        | A port flag reports a write by the deadline. A calibrated flux coordinate reports a projection. A screen bin or an analyzer coincidence has a law that depends on the stipulated instrument.                                    |
| What can be reconstructed? | At a fixed start in the 240-actor sector the endpoint and a four-valued supplement determine the actor. A calibrated reference can resolve the four prepared flux addresses. Neither result gives the word of a general walk.   |
| What matches physics?      | The interference expansion and the Kerr clock formula identify precise physical observables in prescribed models. The proposed native identifications stop at maps between the specified finite carriers.                       |
| What must be added?        | An encounter that acquires and applies the reference, preparation and detection probabilities, optical propagation and, for gravitational attribution, an independent law coupling source angular momentum to native transport. |

</div>

#### The next construction.

Build one admitted encounter that routes the reflection-fixed product preparation into a signal arm and a separately initialized reference arm. Specify its action on both registers, the initially allowed states and the comparator before evaluating any of its outputs. Require the same readout for the four signal operations $1,R,R^2,R^3$. With the two proposed reference preparations it must produce the four pairs of relative squared norms in Section 6, including the reference-only and sign-reversal controls. With both signal and reference rotated together the record must be unchanged. Then insert an independently defined quarter-phase bias on the second arm for the pair $(f,Rf)$. The complex-line model predicts zero relative intensity and the ordinary complexification of the real plane predicts two. If the orientation of the external bias is unknown, scan both signs. The unordered predictions become $\{0,4\}$ and $\{2,2\}$, so a relabeling cannot reconcile them. Both extensions agree on all the real reference tests. Failure on a predicted case falsifies that encounter or that specified complex extension. Success would supply the missing operational comparison on a finite domain. Wavelength, a spin Hamiltonian and a source law would still require independent evidence.

The useful physical conclusion is bounded. Even perfect recovery of a timing sign cannot establish its gravitational origin when the admissible source and apparatus histories collide. Even perfect native reconstruction of a phase does not make an unregistered phase visible. The apparatus and its retained reference decide which distinction an experiment can settle. No result here resolves classical P versus NP.

#### Acknowledgements.

Research and terminology are credited to Scott Allen Cave and the Center of Recursive Inquiry. The Thalion working specification and implementation were developed with ChatGPT. This paper continues that collaboration. The source ledgers identify the original mathematical and experimental contributions used here.

# Source lineage and the three different phase comparisons

The paper uses the December 5 quantitative revision of the historical-recovery manuscript and the December 1 draft of the native four-flux paper. Repository integration starts at the Planck transducer pin, which descends from the three timing commits. The quantitative manuscript is a sibling of the Planck branch. We cite it independently. No draft branch is presumed merged. The source inventory gives exact private file identities, byte hashes where available, theorem locators, producer paths and replay status. The later observer amendment, the QR actor tests and the new product replay each supersede a different earlier question.

<div class="center">

| Carrier                | What the comparison preserves                                                                                                      | What can erase it                                                                                                                                              |
|:-----------------------|:-----------------------------------------------------------------------------------------------------------------------------------|:---------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 240 actors on G60      | $g\mapsto k(g)$ is additive on composition for the selected subgroup.                                                              | Retaining $gx$ alone erases all four residues even with $x$ supplied.                                                                                          |
| Marked flux plane      | $(R,S)$ act by quarter-turn and complex conjugation in the basis $(f,Rf)$.                                                         | The norm is constant on the four prepared addresses. Equal flux actions of $b$ and $ab$ survive every subsequent flux-only readout.                            |
| Spatial turn and clock | A chosen section of the four-cycles, or a separately initialized carry and color, gives a cyclic coordinate for a named successor. | A deck-invariant read erases the central sign of the spatial coordinate. The carry clock read without its initial or elapsed-time promise loses full duration. |

</div>

A map defined on one of these carriers cannot be copied to a second merely because their phase tables agree. The decisive check is the commuting equation on the actual generators and the admissible inputs. Even a valid intertwiner into vectors must be followed by a readout that distinguishes the requested states or laws.

# A native cyclic coordinate and its exact observation cost

We can give the comparison equation a concrete source and target. On the pinned native spatial carrier $P=\{0,\ldots,29\}\times\{0,\ldots,59\}$, a pair represents ordered roots modulo simultaneous application of the native deck permutation $a$ (index 326). The twisted exchange is $T[x,y]=[c y,x]$, with $c$ the permutation at index 65. Its square is the induced operation $B[x,y]=[c x,c y]$. Thus $B$ below acts on pairs. The original permutations $a,c$, the induced $B$, and a central history operator have distinct domains. The archived incidence certificate and `G9000Geometry` give $T^2=B$, $T^4=1$, and $Bp\ne p$ for every pair. There are 450 cycles of length four. This spatial period coexists with period twenty for the five-frame machine $F(k,p)=(k+1\bmod 5,Tp)$.

#### Choose the reference.

Within each cycle choose the point $p_0$ with least row-major index $60u+v$. For $p=T^k p_0$, $0\leq k<4$, set $\Phi(p)=i^k$. The row order belongs to the pinned labelling. A relabelling can change the origin. There are four possible choices in each cycle before fixing that convention. The direction of $T$ is held fixed. The reference gives the exact identities 

```math
\Phi(Tp)=i\Phi(p),\qquad \Phi(Bp)=-\Phi(p).
```

 The first is an explicit intertwiner for this generator and its powers. It does not assign transports to every graph edge. For any readout $O$ with $O(Bp)=O(p)$, the second identity produces two inputs with equal observation and opposite requested phase. No image decoder exists. On the first cycle the successive pairs are $(0,0),(8,0),(8,8),(0,8)$ and the phase sequence is $1,i,-1,-i$. The first and third pairs give the same unordered deck class.

#### Exactly one supplemental bit.

If $O$ has precisely the deck-pair fibers, each fiber contains two phases. The high bit of $k$, zero on $0,1$ and one on $2,3$, takes opposite values on deck mates. Retaining it alongside $O$ suffices, and the collision rules out a singleton supplemental alphabet. This statement requires an encoder with access to the labelled phase or a mechanism that supplies the same distinction. There is also a sensor that never evaluates the requested phase. Record whether the row index of $p$ is less than that of $Bp$. If the receipt contains the smaller row and that comparison bit, the decoder takes the stored row when the bit is one and its deck mate otherwise. This reconstructs the full labelled pair. An arbitrary readout which merges several deck classes can require more. A separate implementation adds a mutable XOR bit to the alternating native five-frame walk. The departure color and that bit transform by the registered turn $r$ and implement the same quarter-turn action on their four-state code. The static per-cycle reference and the mutable register have different access requirements.

#### What the comparison preserves.

On states $(v,b)$ of the four-state machine, send $(0,0),(1,0),(0,1),(1,1)$ to $1,i,-1,-i$. The existing $r$ acts by multiplication by $i$ and its reflection $j$ acts by conjugation. Conjugation is real-linear. It does not give a one-dimensional complex-linear representation of the entire dihedral group. Inversion of $r$ changes every complete state and gives the same one-bit visible readout as $r$. For an involutive source generator $h$ any map $p$ with $p(hs)=i p(s)$ into the Gaussian integer plane is identically zero, since $p(s)=-p(s)$. The cyclic comparison succeeds for $T$ precisely because it supplies an order-four action and a reference. None of these constructions specifies a complex propagation amplitude, a detection rule, an $SU(2)$ action, or a gravitational source law.

#### How to test other edges.

Choose reversible paths $P_x$ from a root source fiber to $F_x$ and $Q_x$ from a root target fiber to $S_x$. A root map $K$ defines $\Phi_x=Q_x K P_x^{-1}$. For any admitted edge with maps $T_e,R_e$, 

```math
\Phi_yT_e=R_e\Phi_x
  \quad\Longleftrightarrow\quad
  K(P_y^{-1}T_eP_x)=(Q_y^{-1}R_eQ_x)K .
```

 The equivalence follows by composing with $Q_y^{-1}$ at the output and $P_x$ at the input. Testing such comparisons for every generating edge proves compatibility for their composites. The equation exposes exactly which native actions and target transports are still needed for a larger correspondence.

#### A closed-path obstruction at a common detector.

The coordinate that yields this comparison also limits its optical use. If an edge carries the scalar $\Phi(q)/\Phi(p)$, these factors cancel pairwise along any composite path. Two paths with the same labelled source and target therefore supply the same scalar. Every closed lifted path has unit scalar holonomy. For the single-generator native walk this holds for both directions, since $T^{-1}=T^3$. A two-step path closes in the deck quotient but lifts from $p$ to $Bp$, where the chart has opposite sign. Reading the same unresolved quotient label gives no rule for combining amplitudes at its two distinct lifts. A predicted interference change requires a coherent identification there or another path-dependent transport, interaction, or propagation term.

#### Proof dependencies and limits.

The repository extensions `FrameSpinObservation.lean` and `FrameSpinNative.lean` use Lean 4.16.0 and its bundled libraries. The supplement maps each theorem to its namespace, hypotheses and audited dependencies. Reversible edges and their inverse laws, the existing signed-incidence table, and the specified readout are explicit inputs. Supplemental-alphabet existence can use classical choice. The integer-mass support proof applies also to indicators of positive support, so it does not require a rational probability law in the experimental application. The finite stochastic optimal-success formula, the complex Hilbert-space expansion, the native permutation and matrix computations, and the Kerr calculation have separate mathematical proofs or executable checks. They are not presented as Lean theorems. No quantum or gravitational premise is introduced as a Lean axiom.

# Reproducing the results

Set `main.tex` as the Overleaf main file and select pdfLaTeX with BibTeX. All manuscript inputs and the screen figure are relative to the project root. No shell escape, external image download, or scientific software is required to typeset the paper. No PDF is distributed.

For a compact replay, run `python3 run_demo.py` from the extracted project. It checks the timing collisions, stochastic examples, native phase and product witnesses, reference table, and the prescribed physical example. It prints a separate status for each calculation. From the extracted project, `bash proofs/verify-portable.sh` rechecks the new Lean results with the pinned kernel. The README gives commands for the longer native and analyzer replays, the pinned Lean project, and the original timing producers. The exact algebra is distinguished from the optical curve and illustrative SI parameters. No counts were sampled. The archive contains the source and receipts needed to inspect these distinctions without access to the author’s earlier conversations.

# References

<div id="refs" class="references csl-bib-body hanging-indent" entry-spacing="0">

<div id="ref-aharonov1959" class="csl-entry">

Aharonov, Y., and D. Bohm. 1959. “Significance of Electromagnetic Potentials in the Quantum Theory.” *Physical Review* 115: 485–91. <https://doi.org/10.1103/PhysRev.115.485>.

</div>

<div id="ref-bell1964" class="csl-entry">

Bell, J. S. 1964. “On the Einstein Podolsky Rosen Paradox.” *Physics Physique Fizika* 1: 195–200. <https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195>.

</div>

<div id="ref-berry1984" class="csl-entry">

Berry, M. V. 1984. “Quantal Phase Factors Accompanying Adiabatic Changes.” *Proceedings of the Royal Society of London. A. Mathematical and Physical Sciences* 392 (1802): 45–57. <https://doi.org/10.1098/rspa.1984.0023>.

</div>

<div id="ref-brady2021" class="csl-entry">

Brady, Anthony J., and Stav Haldar. 2021. “Frame Dragging and the Hong-Ou-Mandel Dip: Gravitational Effects in Multiphoton Interference.” *Physical Review Research* 3: 023024. <https://doi.org/10.1103/PhysRevResearch.3.023024>.

</div>

<div id="ref-mixedtriality" class="csl-entry">

Cave, Scott Allen. 2026a. “<span class="nocase">Commuting Triality and Frame Symmetries in Finite Relational Mechanics: A Four-Dimensional Real Mutual-Commutant Sector of the Twelve-Section Closure Geometry</span>.”

</div>

<div id="ref-fourflux" class="csl-entry">

———. 2026b. “<span class="nocase">Exact Four-Flux Scaling and Computational Invariance in Native G60 Mechanics: Exact Channel Normalization, Reversible Transport, and Evaluation in Polynomial Time</span>.”

</div>

<div id="ref-coverlock" class="csl-entry">

———. 2026c. “<span class="nocase">Finite Relational Mechanics on AT4val\[60,6\]: Covers, Holonomy, Quadratic Twist, and Registered History</span>.”

</div>

<div id="ref-caveEPR" class="csl-entry">

———. 2026d. “<span class="nocase">From Registered History to EPR Correlations: A Native Preparation-and-Readout Conjecture on G60 and G1800</span>.”

</div>

<div id="ref-CaveRecovery" class="csl-entry">

———. 2026e. “<span class="nocase">P vs NP and the Conditions of Historical Recovery</span>.” CoRI Research Series, working paper, December 5. <https://github.com/rookinc/thalion/tree/01057adf4457074e2c440836070e0e129a72bcbc/paper/historical-recovery>.

</div>

<div id="ref-nativephase" class="csl-entry">

———. 2026f. “<span class="nocase">Registered History and Complex Phase in Finite Relational Mechanics: A Native $D_8\times C_2$ Comparison, Primitive Residual Winding, and the Action–Phase Frontier</span>.”

</div>

<div id="ref-caveTOM025" class="csl-entry">

———. 2026g. “<span class="nocase">Thalean Observer Mechanics: Registered History, Relational Distinguishability, and Quantum Measurement</span>.”

</div>

<div id="ref-nativeklein" class="csl-entry">

———. 2026h. “<span class="nocase">The Native Klein Register of AT4val\[60,6\]</span>.”

</div>

<div id="ref-charpenay2024" class="csl-entry">

Charpenay, Nicolas, Maël Le Treust, and Aline Roumy. 2024. “Side Information Design in Zero-Error Coding for Computing.” *Entropy* 26 (4): 338. <https://doi.org/10.3390/e26040338>.

</div>

<div id="ref-chsh1969" class="csl-entry">

Clauser, John F., Michael A. Horne, Abner Shimony, and Richard A. Holt. 1969. “Proposed Experiment to Test Local Hidden-Variable Theories.” *Physical Review Letters* 23: 880–84. <https://doi.org/10.1103/PhysRevLett.23.880>.

</div>

<div id="ref-chsh1970" class="csl-entry">

———. 1970. “Proposed Experiment to Test Local Hidden Variable Theories.” *Physical Review Letters* 24: 549. <https://doi.org/10.1103/PhysRevLett.24.549>.

</div>

<div id="ref-costa2021" class="csl-entry">

Costa, L. Filipe O., and José Natário. 2021. “Frame-Dragging: Meaning, Myths, and Misconceptions.” *Universe* 7 (10): 388. <https://doi.org/10.3390/universe7100388>.

</div>

<div id="ref-englert1996" class="csl-entry">

Englert, Berthold-Georg. 1996. “Fringe Visibility and Which-Way Information: An Inequality.” *Physical Review Letters* 77: 2154–57. <https://doi.org/10.1103/PhysRevLett.77.2154>.

</div>

<div id="ref-coriEPR042" class="csl-entry">

“<span class="nocase">EPR joint chiral transduction: heralded conditional Hilbert table, local-table obstruction and algebraic assembly</span>.” 2026.

</div>

<div id="ref-everitt2011" class="csl-entry">

Everitt, C. W. F., D. B. DeBra, B. W. Parkinson, J. P. Turneaure, J. W. Conklin, M. I. Heifetz, G. M. Keiser, et al. 2011. “Gravity Probe B: Final Results of a Space Experiment to Test General Relativity.” *Physical Review Letters* 106: 221101. <https://doi.org/10.1103/PhysRevLett.106.221101>.

</div>

<div id="ref-feynman1948" class="csl-entry">

Feynman, R. P. 1948. “Space-Time Approach to Non-Relativistic Quantum Mechanics.” *Reviews of Modern Physics* 20: 367–87. <https://doi.org/10.1103/RevModPhys.20.367>.

</div>

<div id="ref-fluxpackages" class="csl-entry">

“<span class="nocase">G60 Terminal Sign Witness, G9000 Terminal Detector, NRR043 Support Audit, Vertex-8 Flux Line, Vertex-8 Calibration, and G9000 Native Reference</span>.” 2026.

</div>

<div id="ref-openstaxoptics" class="csl-entry">

Ling, Samuel J., Jeff Sanny, and William Moebs. 2016. *University Physics Volume 3*. OpenStax. <https://openstax.org/books/university-physics-volume-3/pages/4-3-double-slit-diffraction>.

</div>

<div id="ref-coriEPRControl" class="csl-entry">

“Native EPR Bridge Checkpoint.” 2026.

</div>

<div id="ref-coriMeasure022" class="csl-entry">

“<span class="nocase">Registered measure correspondence: contextual multiplexing, local projector interface, face instrument boundary and program reclosure</span>.” 2026.

</div>

<div id="ref-simon1983" class="csl-entry">

Simon, Barry. 1983. “Holonomy, the Quantum Adiabatic Theorem, and Berry’s Phase.” *Physical Review Letters* 51: 2167–70. <https://doi.org/10.1103/PhysRevLett.51.2167>.

</div>

<div id="ref-coriRegistry" class="csl-entry">

“<span class="nocase">Structure registry: registered history conference operator and Clifford measure audits</span>.” 2026.

</div>

<div id="ref-becomingsynth" class="csl-entry">

“<span class="nocase">Thalean Relational Becoming: Native Four-Flux Coupling, Hidden-Sheet Distinguishability, and Registered Encounter History</span>.” 2026.

</div>

<div id="ref-coriSweep2" class="csl-entry">

“Thalean Structure Sweep 2.” 2026.

</div>

<div id="ref-ThalionPulse" class="csl-entry">

Thalion project. 2026a. “<span class="nocase">A single deadline read of two counter-propagating pulses</span>.” <https://github.com/rookinc/thalion/blob/fc5f413782b622b69c707c446968ef4c716f4a1b/docs/PULSE_CALIBRATION.md>.

</div>

<div id="ref-ThalionPlanck" class="csl-entry">

———. 2026b. “<span class="nocase">Exploring Planck measurement through the registered transducer</span>.” <https://github.com/rookinc/thalion/blob/5221a4a656649c868d88b5ea14e1c1c17fc3f162/docs/PLANCK_TRANSDUCER.md>.

</div>

<div id="ref-ThalionSwap" class="csl-entry">

———. 2026c. “<span class="nocase">Recovering arrival order by swapping the ports</span>.” <https://github.com/rookinc/thalion/blob/3eb90795815fb7a1899ce05f0726e139a2f663fc/docs/SWAPPED_PORTS.md>.

</div>

<div id="ref-ThalionDrift" class="csl-entry">

———. 2026d. “<span class="nocase">Swapping ports with bounded common drift</span>.” <https://github.com/rookinc/thalion/blob/a363794b8e434b4f734b9f29e7a9625d0e6cbd01/docs/BOUNDED_SWAP.md>.

</div>

<div id="ref-thalionspec" class="csl-entry">

“THALION: The Thalean Atom.” 2026.

</div>

<div id="ref-trc014" class="csl-entry">

“<span class="nocase">TRC-GRAV-014: Gravity as Collective Native Reciprocal Coupling</span>.” 2026.

</div>

<div id="ref-werner1975" class="csl-entry">

Werner, S. A., R. Colella, A. W. Overhauser, and C. F. Eagen. 1975. “Observation of the Phase Shift of a Neutron Due to Precession in a Magnetic Field.” *Physical Review Letters* 35: 1053–55. <https://doi.org/10.1103/PhysRevLett.35.1053>.

</div>

</div>
