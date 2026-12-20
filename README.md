# Circuit depth, logical control, and fault tolerance

This Lean 4 project formalizes Theorems 1–4 and Proposition 1 of the supplied manuscript by Yimin Lu and Zi-Wen Liu, together with the appendix results listed below. The comparison includes the fixed-distance constructions for both sharp bounds, the full physical rigidity statement, and the two examples in Appendices J and K.

[Challenge.lean](Challenge.lean) states the problems using Mathlib alone. [Solution.lean](Solution.lean) supplies the proofs under the same declaration names and types. [comparator.json](comparator.json) selects 27 targets in the namespace `CircuitDepth`. The 27 intentional proof holes occur only in the challenge. The challenge exceeds the recommended size for a short review. It keeps the model definitions visible alongside the theorems.

## What the theorems say

Let $q$ denote the maximum gate arity, written $\rho$ in the manuscript, and let $h$ denote a depth budget. For $q,d\ge 2$ put $T_q(d)=2\lceil\log_q d\rceil-1$. Logical gates are identified up to a scalar phase. The code has a protected factor of dimension $K\ge 2$ and a gauge factor of dimension $g\ge 1$.

| Manuscript | Comparator target | Conclusion |
| --- | --- | --- |
| Appendix A | `finite_evaluation` | Vanishing under the indicated field derivations gives a finite joint image bounded by the number of minimal primes. |
| Theorem 1 | `finite_below_distance` | Detection on supports smaller than $d$ gives finiteness and non-density at every positive depth below $T_q(d)$. |
| Theorem 1 | `finite_below_bare` | A lower bound on the bare distance suffices, including when the dressed distance is one. |
| Theorem 2(1) | `bare_threshold`, `subspace_threshold` | The first infinite image occurs at $T_q(d)$ for the respective distance. At that depth it contains a nontrivial closed circle subgroup. |
| Theorem 2(2) | `exact_generation` | The exact generation threshold is the maximum of the first infinite depth and the density threshold, allowing infinite thresholds. |
| Proposition 1 | `single_fault_finiteness` | For a subspace code the classes admitting detection of every single Pauli fault form a finite set at each depth. Their union is countable. |
| After Proposition 1 | `linear_infidelity` | Outside this set at the specified budget, every realization has optimal entanglement infidelity $\Theta(p)$ for each fixed full-support law. |
| Appendix I | `fault_window`, `witness_in_window` | An undetected fault is confined to layers $m$ through $h-m+1$ with $m=\lceil\log_q d\rceil$. Every realization outside the detection set has such a Pauli fault. At onset its layer is $m$. |
| Appendix C | `first_failure` | The exponent of the optimal entanglement infidelity equals the first order violating joint Knill–Laflamme correctability. |
| Theorem 3 | `suppression_bounds`, `suppression_one` | Both bounds hold for every stabilizer subspace code of actual distance $d\ge2$. The exponent is one if $d\le2q^{\lceil h/2\rceil}$. |
| Theorem 3, lower bound | `square_shor_simultaneous` | The same square Shor encoding works for every $q,h$. A depth-$h$ identity circuit achieves the specified order for every independent full-support noise law. |
| Theorem 3, upper bound | `css_high_rate` | At every $d\ge2$, every $\varepsilon>0$ and every length cutoff $N$, a CSS code of length $n>N$ and rate $k/n>1-\varepsilon$ attains the upper bound for every $q,h$. |
| Theorems 3 and 4 | `css_rigidity_and_saturation` | One threshold for $M$ works for every eligible $d$. The same CSS code gives the physical Pauli identity and the upper exponent. |
| Supplementary witnesses | `rectangular_lower`, `square_lower`, `uniform_upper_rigidity` | The earlier rectangular, restricted square and power-law witnesses remain available as separate checks. |
| Appendix G | `elongated_thresholds` | An elongated Bacon–Shor witness has first infinite depth strictly below the equal dense and exact thresholds. |
| Appendix H | `thirty_seven` | A 37-qubit distance-seven witness has dense, infinite-image and exact depths $1,3,3$ at arity three. |
| Appendix J | `gauge_separation`, `gauge_delay` | Odd chains of square Shor blocks have dressed distance $r$, bare distance $Mr$, an anticommuting minimum-weight pair and onset $T_q(Mr)$. At fixed $r$ the onset is unbounded. |
| Appendix K | `delayed_control`, `delayed_unbounded` | For $2\le r<R$ the nonstabilizer code encodes one qubit, has distance $r$ and has equal onset and exact depths $T_q(R)$. The depths are unbounded at fixed $r$. |
| Appendix K | `delayed_linear`, `delayed_beyond_log` | Choosing $R=2^r$ gives linear growth at fixed arity. The first infinite depth exceeds every proposed affine bound in $\lceil\log_q r\rceil$ at arbitrarily large distances. |

## Proofs of sharpness and rigidity

For independent full-support Pauli faults, the infimum over exact circuits and their noise laws satisfies

$$
m_- = \left\lceil\frac{d}{q^h+q}\right\rceil
\le m_{\rm pc} \le
\left\lceil\frac{d}{2q^{\lceil h/2\rceil}}\right\rceil = m_+ .
$$

[SquareFull.lean](Depth/SquareFull.lean) specifies the square encoding by equal row parities. [SQSchedule.lean](Depth/SQSchedule.lean) and [SQPacking.lean](Depth/SQPacking.lean) handle partial groups of rows. The code is chosen before $q$ and $h$. The circuit is chosen before the noise law, and its optimal terminal infidelity is $\Theta(p^{m_-})$.

[NewCSSFull.lean](Depth/NewCSSFull.lean) chooses a single $M_0$ and proves the following for every $M\ge M_0$ and every $d\ge2$ with $d\lceil\log_2d\rceil\le M$. The code has $n=M^6$, $k=M^6-M^2-M^4$ and actual distance $d$. It attains $m_+$ for every $q\ge2$ and $h\ge1$. If $2q^{\lceil h/2\rceil}<d$, every code-preserving circuit of arity at most $q$ and depth at most $h$ acts as a single tensor Pauli times a phase on the whole register. The rigidity implication also holds for $q=1$. [NewCSSRate.lean](Depth/NewCSSRate.lean) allows $M$ to grow with the distance held fixed.

* `IsCSSCode` requires the encoding range to equal the common fixed space of pure $X$ and pure $Z$ checks with orthogonal binary masks. `PhysicalPauli` requires an equality of physical matrices with a unit-modulus scalar.
* [NewCSSPlant.lean](Depth/NewCSSPlant.lean) counts bad check samples after prescribing a weight-$d$ word. [NewCSSParity.lean](Depth/NewCSSParity.lean) identifies the one possible parity dependence. At the circuit cut, [CSSTwoPhases.lean](Depth/CSSTwoPhases.lean) compares matrix entries on opposite parities. [NewCSSCircuit.lean](Depth/NewCSSCircuit.lean) uses those equalities to rule out every remaining non-Pauli phase.
* [AppJFull.lean](Depth/AppJFull.lean) uses $M$ odd, $M\ge3$, with one protected qubit and $M-1$ gauge qubits. [AppJAdjacent.lean](Depth/AppJAdjacent.lean) proves generation by neighboring pairs. [AppJMaskClass.lean](Depth/AppJMaskClass.lean) classifies the gauge and bare masks.
* [AppKProof.lean](Depth/AppKProof.lean) uses one square branch and one padded rectangular branch on $R^2$ data sites with $1+(R^2+1)q^{T_q(R)-1}$ markers. The proof uses marker projections to separate the branches. [OnsetGrowth.lean](Depth/OnsetGrowth.lean) proves the two unboundedness consequences for the gauge and subspace constructions.

## Mathematical conventions

* `Code` contains the encoding matrix and its isometry proof. `DetectsBelow` quantifies over every supported operator. `HasActualDistance` also requires a witness at the claimed weight.
* `GaugeSystem` spells out the subsystem assumption. A Pauli subgroup fixes the code space. The gauge group contains that subgroup, acts on the gauge factor and spans its full matrix algebra there. `BareLogical` requires commutation with this group and non-scalar action on the encoding. [BareOnset.lean](Depth/BareOnset.lean) proves the restriction to the protected factor. [GaugeTrace.lean](Depth/GaugeTrace.lean), [GaugePauli.lean](Depth/GaugePauli.lean) and [TraceDepth.lean](Depth/TraceDepth.lean) give the partial-trace version of the algebraic proof.
* The quotient is the matrix unitary group modulo scalar unitaries, with its quotient topology. A native layer is a finite list of disjoint supported gates. The depth thresholds take infima over positive budgets in the extended natural numbers. The generated subgroup consists of arbitrary finite words.
* The fault model uses disjoint gate slots. A nonempty identity gate is a location. Empty slots have no faults. [FaultHistoryExperimentNormalization.lean](Depth/FaultHistoryExperimentNormalization.lean) proves equality of the exponent with the gate-list model. The terminal channel is a finite Kraus family common to all histories. Its infimum is taken separately at each noise rate. [LinearFault.lean](Depth/LinearFault.lean) derives the Pauli tests from the clean history paired with every one-location history.
* [Depth.lean](Depth.lean) imports the full supporting library, including supplementary results on exact synthesis, other error measures and decoding. The comparison is limited to the named targets. Some internal module names and historical comments refer to earlier manuscript versions. The table above uses the supplied revision.

## Reproduction

Use Lean `v4.35.0` and the Mathlib revision pinned by the committed Lake manifest. From the project root, run

```sh
lake exe cache get
lake build Challenge Solution
lake env lean Checks.lean
lake build Depth
```

The challenge issues a proof-hole warning for each named theorem. The solution must build without proof holes. [Checks.lean](Checks.lean) prints the axioms of each target. The allowlist consists of `propext`, `Quot.sound` and `Classical.choice`.

On Linux with the required user namespaces and Bubblewrap, run

```sh
lake comparator --config comparator.json
```

The [preflight workflow](.github/workflows/palomar.yml) pins the [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92). It requires an authorized operator and a public GitHub commit. A successful mechanical preflight is separate from editorial review and registration. The [Palomar submission page](https://submit.palomar-registry.org/) asks for the public repository, the full commit SHA and `comparator.json`. This project uses the repository root and the default metadata file. See [Palomar's contribution guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

### Public comparison branch

The [comparison branch](https://github.com/Imine20/critical-depth-for-the-infinite-logical-set/tree/palomar-full-20261220) contains the Lean project at its root. The default branch retains the original development. The [workflow runs](https://github.com/Imine20/critical-depth-for-the-infinite-logical-set/actions/workflows/palomar.yml?query=branch%3Apalomar-full-20261220) identify the exact commit tested. Use the full SHA of the tested commit in the submission form.

The maintainer authorized the full mechanical check on this branch. The workflow recognizes the `[palomar-preflight]` marker in the commit message on this branch only. Its manual trigger requires the operator to select the applicable authorization statement.

## Provenance

* The supplied manuscript is `Submission.tex` by Yimin Lu and Zi-Wen Liu. Its SHA-256 is `271264425ca6183bc31b31bff95952cf4192615321e507daad44ddbd1483cb07`. The manuscript and figures are excluded from the source distribution.
* The starting point is [the MIT-licensed proof repository at commit 2011fff](https://github.com/Imine20/critical-depth-for-the-infinite-logical-set/tree/2011fff1b37e663b1bb938e285c448bec27d2734). The development splits its largest file, ports the proof modules to Lean's module system, and adds the proofs and comparison interface described above. The original [license](LICENSE) is retained.
* OpenAI Codex assisted with implementation and verification. [formalization.yaml](formalization.yaml) records the source relationship, automation, scope and review status. No earlier sign-off is carried over to this revision.
