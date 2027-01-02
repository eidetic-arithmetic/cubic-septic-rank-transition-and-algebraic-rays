# Cubic Integer Minimization: Shifted Septic Last-Height Resolution, the Sharp Rank-9/Rank-10 Logarithmic Power-Law Boundary, and Dependent-Block Effective Optimization at Algebraic Rays

## Updated and additional manuscript reading copies — 2 January 2027 UTC

- [Cubic septic last-height, rank transition and algebraic rays](research-drafts/staged-reading-copies-2027-01-02/cubic-septic-rank-transition-and-algebraic-rays/papers/cubic-septic-rank-transition-and-algebraic-rays/Cubic-Septic-Last-Height-Rank-Transition-and-Algebraic-Rays.pdf) — [source](research-drafts/staged-reading-copies-2027-01-02/cubic-septic-rank-transition-and-algebraic-rays/papers/cubic-septic-rank-transition-and-algebraic-rays/Cubic-Septic-Last-Height-Rank-Transition-and-Algebraic-Rays.tex), [proof audit](research-drafts/staged-reading-copies-2027-01-02/cubic-septic-rank-transition-and-algebraic-rays/papers/cubic-septic-rank-transition-and-algebraic-rays/PROOF-AUDIT.md). The last-height cutoff uses the named effective truncated Vojta input; the written and Lean portions are marked separately.

The PDFs, TeX and proof-scope documents are exact staged reading copies from Math commit `3734e4182357d9d09c98014022dae4b89d7f648d`. Prior public editions and their accompanying formalization packages remain untouched; where a newer staged edition is linked here it should be used for current mathematical scope. These copies are not a new Lean replay or peer-review claim.



**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

[Current research-draft credit edition](CREDIT-EDITION-2026-12-27.tsv); original public source snapshot [`31621b533367`](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/tree/31621b533367dab4f435b541c41dadef663ffd92) remains accessible. Earlier published papers and existing acknowledgments unchanged.

A unified paper and standalone Lean 4.36.0 + Mathlib v4.36.0 formalization resolving three structural frontiers of rational cubic integer minimization over rational polyhedra: uniform last-height cutoffs on shifted septic tubes (assuming OpenAI's Effective Truncated Vojta Inequality, Theorem A, December 11, 2026), the exact rank-9/rank-10 boundary for logarithmic power-law witness counting, and the ternary code-distance criterion governing dependent pure-cubic norm blocks at algebraic rays.

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/cubic-septic-rank-transition-and-algebraic-rays/Cubic-Septic-Last-Height-Rank-Transition-and-Algebraic-Rays.pdf) · [LaTeX source](papers/cubic-septic-rank-transition-and-algebraic-rays/Cubic-Septic-Last-Height-Rank-Transition-and-Algebraic-Rays.tex) · [Proof audit](papers/cubic-septic-rank-transition-and-algebraic-rays/PROOF-AUDIT.md)

## The results

1. **Theorem 1.1 (Uniform Shifted Last Height and Improved Septic Cutoff).** Assuming OpenAI's Effective Truncated Vojta Inequality (Theorem A, December 11, 2026), let $L = \mathbb{R}d \subset \mathbb{R}^n$ ($n \ge 2$) be spanned by $n$ $\mathbb{Q}$-linearly independent algebraic coordinates, fix any real algebraic shift $a \in \mathbb{R}^n$, and fix a rational width exponent $\beta > 1/(n-1)$. Every $x \in m^{-1}\mathbb{Z}^n$ with $\|x\|_\infty \le MT$, $T \ge 2$, and $\operatorname{dist}(x, a + L) \le B T^{-\beta}$ either lies on $a + L$ (at most one computable rational point) or satisfies $T \le C_\varepsilon m^{p(n,\beta)+\varepsilon} B^{q(n,\beta)+\varepsilon}$, where $p(n,\beta) = \max\{2/\beta,\, (n+1)/((n-1)\beta - 1)\}$ and $q(n,\beta) = (n-1)/((n-1)\beta - 1)$. On the shifted $6$-coordinate septic tube ($n = 6$, $\beta = 1/2$, $T = x_0 \ge 2$), this gives
   $$T \le C_\varepsilon m^{14/3+\varepsilon} B^{10/3+\varepsilon} \qquad\text{and}\qquad T \le C'_\varepsilon m^{14/3+\varepsilon}\big(1 + \max(0, b)\big)^{5/3+\varepsilon/2}$$
   on stationary septic sublevels $f(x) \le b$ (strictly improving the exterior tangent-minor exponents $42/5$, $22/5$, and $11/5$, which are also derived in full, together with a complete self-contained deduction of the effective real Subspace Theorem from OpenAI Theorem A in Section 2.3).
2. **Theorem 1.2 (Sharp Rank-9 / Rank-10 Logarithmic Power-Law Boundary).** Unconditionally (using Baker–Wüstholz linear forms in logarithms):
   - **(a) Through rank nine:** Every nonempty bounded-below rational cubic sublevel witness set $X^*$ of recession rank $r \le 9$ obeys a two-sided logarithmic power law $\#(X^* \cap B(0, H)) \asymp H^s (1 + \log H)^q$ for integers $s, q \ge 0$.
   - **(b) Failure in rank ten:** An explicit bounded-below cubic instance of recession rank $r = 10$ built from $\mathbb{Z}[\sqrt[3]{2}]$ and $\mathbb{Z}[\sqrt[3]{3}]$ has minimizer count $N(H)$ satisfying $0 < \liminf_{H\to\infty} N(H)/H < \infty$, bounded normalized logarithmic averages, and unbounded peaks $N(H) \gg H \log\log H$, ruling out every two-sided law $H^s (1 + \log H)^q$.
3. **Theorem 1.3 (Ternary Distance-5 Criterion, Golay 11-Block Recovery, and Critical Obstruction).** Unconditionally, for shared-variable pure-cubic norm blocks $N_{m_i}(x, y_i, z_i)$ with radicands encoded by a full-row-rank ternary matrix $A \in \mathbb{F}_3^{s \times r}$:
   - **(a) Exact code dictionary:** $\dim_\mathbb{Q} V^k = |A(\mathcal{B}_k)|$, the minimal field-recovery depth equals the covering radius of $\ker A$, and automatic block-polar quadratic completion holds if and only if $\delta(A) = \min\operatorname{dist}(\ker A) \ge 5$ (yielding unconditional effective optimization on $\mathbb{N}^{2r+1}$, and $\mathsf{NP}$ threshold / $\mathsf{FP}^{\mathsf{NP}}$ minimization on the critical branch when two radicands are fixed as $2$ and $5$).
   - **(b) Golay 11-block optimal recovery:** The $5 \times 11$ punctured ternary Golay matrix $A_{\mathrm{Golay}} = [I_5 \mid D_*]$ has exact minimum distance $5$ and covering radius $2$, giving $11$ dependent cubic blocks in $n = 23$ rationally independent coordinates over a degree-$243$ field with $\dim V^2 = 243$, attaining the sharp lower bound $n \ge 23$ for quadratic recovery in degree $243$.
   - **(c) Critical obstruction at distance $3$:** For $(m_1, m_2, m_3) = (2, 5, 10)$ ($\delta = 3$), the explicit cubic $f_{\mathrm{obs}} = N_2 + N_5 + N_{10} + xy_3 - y_1y_2 + \frac{1}{3}z_3$ is bounded below on $\mathbb{R}_{\ge 0}^7$ with zero transverse minimum along $a + \mathbb{R}d$, yet admits no rational affine alignment for any block, no rational point on $a + \mathbb{R}d$, and defeats every affine-linear embedding-budget test over the normal closure (Theorem 4.7).

## Formalization status

| Paper result | Status | Lean declarations |
| --- | --- | --- |
| Prop. 2.1 & Cor. 2.2 — septic $j \ge 2$ exterior-minor ratios (`42/5`, `22/5`) | Lean / Paper | `exterior_minor_pos`, `exterior_minor_exponents_at_two`, `exterior_minor_eq_at_two` |
| Theorem 2.3, Lemmas 2.4–2.5, & Prop. 2.6 — effective real Subspace Theorem from OpenAI Theorem A | Paper | |
| Lemmas 2.7–2.8 — subspace exponents (`14/3`, `10/3`) and height compression | Lean | `septic_proper_subspace_exp`, `septic_full_space_exp`, `septic_sharp_exponents`, `general_subspace_exponent_bounds`, `shifted_tube_height_compression` |
| Theorem 1.1 — abstract affine dimension descent shell and budget conversion | Lean / Paper | `uniform_shifted_last_height_on_space`, `septic_uniform_shifted_last_height`, `septic_moving_objective_budget` (over `EffectiveSubspaceDescent`) |
| Prop. 3.1 — polar trilinear annihilation $B(W, W, V) = 0$ and branch decomposition | Lean / Paper | `SymmetricTrilinearForm.cubic_add`, `cubic_add_smul`, `cubic_expand_three`, `local_nonneg_cubic_grad_hessian`, `polar_trilinear_annihilation_diag`, `polar_trilinear_annihilation` (branch decomposition and rank-$\le 9$ counting on paper) |
| Lemmas 3.2–3.3 — rank-$\le 9$ block dichotomy and lexicographic aggregation | Lean | `rank_nine_block_bound`, `geom_times_poly_sum_bound`, `power_law_aggregation` |
| Norm-form algebra, Lemma 3.4, & Prop. 3.5 — cubic disjointness, rational elimination, and $\log U / \log V \notin \mathbb{Q}$ | Lean | `normForm_factorization`, `normForm_nonneg`, `normForm_eq_zero_iff`, `int_normForm_eq_zero_iff`, `cbrt_basis_linIndep`, `cbrt_not_in_cbrt_field`, `unitU_norm_and_gt_one`, `unitV_norm_and_gt_one`, `int_cube_sub_two_cube_ne_zero`, `cbrt2_rational_elimination_identity`, `log_unit_ratio_irrational` |
| Theorem 1.2(b) — Dirichlet, Baker–Wüstholz spacing, non-proxy integer-lattice $\log\log H$ peaks, and no power law | Lean / Paper | `dirichlet_infinitely_many`, `baker_wustholz_index_separation`, `no_logarithmic_power_law`, `rank_ten_counterexample_structure`, `rank_ten_unconditional_loglog_peaks`, `pure_cubic_unit_coord_approx`, `rank_ten_integer_unit_loglog_peaks` |
| Prop. 4.1 & Theorem 4.2 — polars, distance-$5$ equivalence, and $|\mathcal{B}_2|$ | Lean / Paper | `pure_cubic_polars_vanish`, `injOn_ball_iff_minDist`, `minDist_ge_five_iff_ball2_inj`, `card_hammingBall_two` |
| Prop. 4.4 & Prop. 4.5 — Golay 11-block $\delta = 5$, covering radius $2$, and $n \ge 23$ | Lean / Paper | `D_conf_sq_and_symm`, `extended_golay_wt_dvd3`, `extended_golay_minDist_six`, `golay_minDist_five`, `golay_exact_weight_five`, `golay_bijective_on_ball2`, `golay_explicit_radicands`, `quadratic_recovery_coord_lower_bound` |
| Theorem 4.6 — critical obstruction $f_{\mathrm{obs}}$ and failure of rational alignment | Lean / Paper | `obs_codeword_weight_three`, `transverseHess_pos_def`, `obs_exact_critical_identity`, `obs_no_rational_block_alignment` |
| Corollary 4.3 & Theorem 4.7 — complexity bounds and normal-closure Fourier obstruction | Paper | |

The formalization is built in Lean 4.36.0 with Mathlib v4.36.0. The [axiom audit](Lean/AXIOM-AUDIT.txt) covers 54 declarations, which depend only on `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, and zero custom axioms (`EffectiveSubspaceDescent` and `BakerWustholzMeasure` are passed as explicit typed parameters). See [PROOF-AUDIT.md](papers/cubic-septic-rank-transition-and-algebraic-rays/PROOF-AUDIT.md) for the exact claim-by-claim fidelity breakdown.

## Reproduce

Install [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
bash scripts/verify.sh
```

This checks `SHA256SUMS`, fetches the Mathlib cache, builds the Lean library, runs `Audit.lean`, and compares the axiom output against `Lean/AXIOM-AUDIT.txt`. Set `VERIFY_LOG_DIR` to choose the log directory, or pass `--checks-only` to check the manifest without running Lean.

For the Lean build alone:

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
```

To build the manuscript:

```sh
cd papers/cubic-septic-rank-transition-and-algebraic-rays
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Septic-Last-Height-Rank-Transition-and-Algebraic-Rays.tex
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Septic-Last-Height-Rank-Transition-and-Algebraic-Rays.tex
pdflatex -interaction=nonstopmode -halt-on-error Cubic-Septic-Last-Height-Rank-Transition-and-Algebraic-Rays.tex
```

## License

The Lean formalization and code are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.

## Research draft — algebraic-ray optimization

- [Effective Optimization at Algebraic Rays](research-drafts/algebraic-ray-optimization/README.md), original 16–17 December 2026 research; public archival draft 25 December 2026. The shifted-tube application uses the numerical EffectiveSubspace input and requires the actual direction rank; [Corollary 12.3 has a counterexample to its printed distinct-class hypothesis](research-drafts/algebraic-ray-optimization/COROLLARY-12-3-NOTICE.md). It does not establish unconditional general rank-six optimization. The earlier independent [integer-grid conditional Lean implication](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/tree/main/research-drafts/integer-grid-shifted-tubes) records the exact missing transverse row-cover inputs.

## December 26, 2026 — dated research-draft continuation

- [Rank-ten jump law and higher-rank unit families](research-drafts/rank-ten-jump-law/README.md) — original dated source, exact proof notes, finite verification and scope limits.
- [Classical effective stopping on dependent cubic rays](research-drafts/dependent-ray-classical-stopping/README.md) — original dated source, exact proof notes, finite verification and scope limits.

## December 26, 2026 — further dated research drafts (08:42 UTC)

- [Classical stopping for rank-six shifted triangles and dependent blocks](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/README.md) — exact sources, provenance, earlier public inputs and scope limits.

- [Quadratic-lift norm obstruction in the same six-block collection](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/quadratic.md) — 26 December 2026 UTC. Exact proof retains the equal block-weight and distinct-coefficient-pair hypotheses; no lattice cutoff or general rank-six decision claimed. Related [variable-grid and simultaneous witness law drafts](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/tree/main/research-drafts).

## December 26, 2026 UTC — successive exponents for unit-generated rows

- [Sharp one-row and seven-row exponents](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/README.md#december-26-2026-utc--the-exact-successive-exponents-for-unit-generated-rows) — fixed-field bounded-length unit combinations, exact exponent one for the first six independent tests and one half for seven; quantitative tradeoff under cited arithmetic input. Not an unrestricted rank-six stopping theorem.

## December 26, 2026 — correction and growing dependent-block complexity

- **[Erratum to the six-block neutral example](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/ERRATUM-2026-12-26.md)** — equation (2) uses the corrected coefficient \(2/9\), with \(\ell=-1/3\) in the printed example; earlier drift was not zero. Archive retained and exact independent stationary checks pass. [Dependent block complexity and rank results](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/README.md#december-26-2026-1641-utc--active-rank-growing-dependent-blocks-and-complexity), under stated assumptions and arithmetic inputs.

## December 26, 2026 — shared products and dense block continuations

- [Shared products and simultaneous curves](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/README.md#december-26-2026--shared-products-and-dense-curves) — structural classification under stated private-coordinate/uniqueness and independence hypotheses, fixed-size height scale under cited joint prime count, polynomial bit bounds for specific full-projective weight families. No general arbitrary-rank or rank-six classical cutoff.

## December 27, 2026 UTC — latest research draft continuation

[Generic quadratic measurements and neutral-block optimizer costs](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/README.md) — sharp restricted field-degree obstruction and effective costs for neutral-block families; the unrestricted optimizer bound remains open.

## December 27, 2026 UTC — further research draft continuations

- [Succinct neutral-block optimization](research-drafts/dependent-ray-classical-stopping/six-block-choices-2026-12-26/README.md): compact descriptions and canonical certificates under the stated hypotheses, not unrestricted polynomial witness bits.
