# Classical stopping for rank-six shifted triangles and dependent blocks

**Dated research draft — 26 December 2026.** Jason Gray mathematics programme.

The simultaneous Hermite–Padé row construction gives an effective cutoff for specified large-common-denominator shifted nonics and dependent six-block families. Changing rows extends to arbitrary rational lower perturbations in these families. The six-block code ending e1−e2+e4 has a separate fourth-point elimination argument for arbitrary independent cube classes, positive rational weights and rational lower terms, without size restrictions. The other code with three representations of a shared product can have zero drift and no bounded nonconstant affine norm over any field; on its neutral end all other signed degrees vanish, with the remaining opposite product triples either zero or a basis for the sum-zero plane. The last height with arbitrary fixed radicals remains open. General unconditional rank six and arbitrary-rank minimization are not proved. Two exact regression scripts included, no fresh independent analytic or Lean audit; Markdown source only.

The private handoff and external Gemini comparison in the unchanged originals are contextual references, not part of this publication or proof inputs; no external input text is included. The public triangle dependency is in the companion arbitrary-rank repository. Read rows/triple, families/fourth, then pairs.

## Original proof sources and checks

Exact Git blob copies from source snapshot `ffbc160bc53d68695f3ea7b5295495e079227cd4`; relevant source commits `13e0449ec35356b0c305bb11d759555a335fb727`, `af0eff12b800a2a59c3f01f2b5b91ef67942064f`, `b387e0e87cdb5313fa8eee7739af3e73c8a394a9`.

- [rows.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/rows.md) — Git blob `ad37fb5b7c81bd532883207172dd5ab9df9987c8`.
- [triple.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/triple.md) — Git blob `a0deece07a21bf791315dae6c3bc4e8fd43d31b4`.
- [families.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/families.md) — Git blob `6c337953ce2bae8067cc2e165c6b4f422fb0621a`.
- [fourth.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/fourth.md) — Git blob `fe633f00b3f93fe9ecc2ea4b76a161be3cacd2d0`.
- [pairs.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/pairs.md) — Git blob `f9379734c4229d7f47d9edf7dcae8a64fb8b8301`.
- [check_fourth.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/check_fourth.py) — Git blob `d490f1d655bdc9c71bc778a01e0cfd131cd94980`.
- [check_pairs.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/check_pairs.py) — Git blob `763fb9ca9f5e7cf29c17752ddfa029c91f697c72`.

## Earlier proof dependencies

Original relative links in the preserved source point into the original working layout; use these pinned public equivalents. All matches below were checked by identical Git blob SHA against the source snapshot.

- [opposite-products.md](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/754fe8144cafd96b906636e721f5a45707ec0455/research-drafts/dependent-ray-classical-stopping/source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/opposite-products.md) — `f72bd6eacdd7661a3de057bac9351c5d3377a1be`.
- [unit-phase.md](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/754fe8144cafd96b906636e721f5a45707ec0455/research-drafts/dependent-ray-classical-stopping/source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/unit-phase.md) — `76f627ed5928a5c79b0644fecd7a73c86d3b3ad8`.
- [check_collisions.py](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/754fe8144cafd96b906636e721f5a45707ec0455/research-drafts/dependent-ray-classical-stopping/source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/check_collisions.py) — `bae612adad731b7613b88f5ea802d0e88afbf744`.
- [triangle.md](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/blob/a0a759185ce67bf1590ed49d59dc57bd908ad7ca/research-drafts/rank-six-height-and-triangular-shifts/source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/general/triangle.md) — `edbd6a2d58e5bcc43b54cc33a798823f3d32ace3`.

## Fresh verification

[Finite exact replay](REPLAY.txt) passed all provided checks. The verification is scoped to those identities, not an independent audit of the main proof.

## December 26, 2026, 08:43 UTC — arbitrary quadratic lifts on the dependent three-pair end

[Quadratic readings cannot recover a unit on three pairs](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/quadratic.md) extends the previously published affine-norm obstruction to all nonconstant polynomials of degree at most two over any number field, with corresponding coefficient conjugates. It assumes the equal weights in the specified stationary construction and distinct ordered coefficient pairs (automatic for three pairs when the two lists span the sum-zero plane). It also holds on open patches of the limiting ellipsoid on levels above contact. This rules out an affine reading on a quadratic lift that would have a bounded nonconstant norm there. It is an obstruction on a real tube, **not** a lattice cutoff, not a prohibition on moving-denominator arguments and not a proof of undecidability. Exact prior triple/pairs proofs are already in this collection at the pinned blobs. The contextual reference to the external Gemini note is unchanged; that note is not supplied or a proof dependency. No new script was supplied with the source, no independent analytic or Lean audit. Source checkpoint 80a9cb67c4 and exact snapshot 7d33ba0673d4e027c8ffe1d0657c0d049c215332.

## December 26, 2026 UTC — the exact successive exponents for unit-generated rows

**Dated research drafts; exact source checkpoint `5c4d7833eec64c3614aa95c1365febabb65be841`.** The mathematical notes [What changing rows built from units can achieve](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/unit-rows.md) and [Seven independent tests](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/dec26/seven-units.md) distinguish arbitrary integer rows from bounded-length fixed-field unit combinations. The first six independent tests can attain exponent one with bounded shift error; all seven independent affine tests attain exponent one half simultaneously, and beating that exponent on the leading reading forces coefficient/prime-product growth even with only bounded shift error. The general weighted-system formula is computed by rational incidence tests. The quantitative coefficient and prime-product tradeoff invokes the stated Alpöge–Anonymous–Claude numerical arithmetic input; the fixed-prime fixed-coefficient impossibility follows classically (ineffective threshold). Neither this result nor the fixed-degree polynomial variant proves a general lattice cutoff. The earlier six-block conclusions retain their exact hypotheses.

The publicly available exact triangle and residual notes and numerical-input normalization are reproduced as direct mathematical dependencies. Other original source contextual links are retained unchanged; the private handoff is not included. Fresh [finite replays](REPLAY-2026-12-26-1249.txt) passed 36 leading / 126 joint ranks and 1,260 / 504 mixed incidences, including the mixed pivot. No full analytic proof or fresh Lean audit.
