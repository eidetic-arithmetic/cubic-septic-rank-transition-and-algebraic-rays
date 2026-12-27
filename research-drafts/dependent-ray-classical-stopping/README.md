# Classical effective stopping on dependent cubic rays


**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

Attribution-only edition: mathematical text unchanged; original source identities and original public edition retained at [`31621b533367`](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/tree/31621b533367dab4f435b541c41dadef663ffd92). The [credit-edition register](../../CREDIT-EDITION-2026-12-27.tsv) maps original and credited public files. Existing source registers identify the original, not the edited credit line.

**Research draft — publicly archived December 26, 2026 (UTC).** Jason Gray's research program; original research checkpoint(s): **2026-12-26 00:20:51 and 00:32:30 UTC**. Exact original commit(s): [6efd6e8148285e1b153d81b73fa227a531cd0192](https://github.com/Jason1649/Math/commit/6efd6e8148285e1b153d81b73fa227a531cd0192); [ec82ddb2ad](https://github.com/Jason1649/Math/commit/ec82ddb2ad). Source snapshot: `5d4b23dea4` (2026-12-26 00:41:57 UTC); this archive preserves the source blobs rather than re-dating the mathematics.

The unit-phase proof claims a computable last height using only classical arithmetic for the specified distance-three dependent triple (including the original f_obs example) and its stated family, and corresponding threshold/minimum decisions. The zero-drift collision argument proves the distance≥4 result under its projective cap hypothesis, including every code through five blocks and stated overlapping families of unbounded rank. This is not a full unrestricted distance-four or arbitrary-dependent-block theorem, and supplies no small input complexity bound. The earlier numerical Subspace approach is preserved.

Read unit-phase.md and opposite-products.md. Their main supporting paper and coded block source are already public in [algebraic-ray-optimization](../algebraic-ray-optimization/README.md).

## Original source files

- [unit-phase.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/unit-phase.md)
- [check_phase.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/check_phase.py)
- [opposite-products.md](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/opposite-products.md)
- [check_collisions.py](source/papers/09-Cubic-Integer-Minimization/Arbitrary-Rank/six-next/check_collisions.py)

The manuscript is preserved in the original Markdown/source format; no new PDF or full independent proof certification is claimed. Additional exact sources in the package are listed in SOURCE-BLOBS.tsv.

## Fresh verification at publication

**check_phase.py:** passed.

```text
Six polynomial identities, permutation symmetries, weights and phase exclusions passed.
```

**check_collisions.py:** passed.

```text
Ternary collision test and checks on 21 trees and both six-block patterns passed.
```

These finite checks are not proofs of the general theorems or a substitute for independent review. The SHA256 manifest covers this package; the source blob register records exact source identities.

[26 December continuation: six-block stopping, quadratic lifts and successive unit-row exponents](six-block-choices-2026-12-26/README.md).
