# Fresh targeted verification — 25 December 2026 UTC

**Historical receipt:** the line claiming a rank bound for all distinct blocks is not a valid input-rank test. See the [26 December correction](COROLLARY-12-3-NOTICE.md). A new exact regression code checks inverse classes and 100 integral unit-orbit points; the original transcript below is preserved.

Original source copied without edits. The six local Python scripts were run with Python 3 and `-B`; all exited 0. Exact algebra and finite checks, not a proof of the universal arithmetic claims.

```text
Exact rank rows (blocks, field degree, quadrics, image, kernel, polar defect):
  (1, 3, 6, 3, 3, 0)
  (2, 9, 15, 9, 6, 1)
  (3, 27, 28, 19, 9, 2)
  (4, 81, 45, 33, 12, 3)
  (5, 243, 66, 51, 15, 4)
Exact rational completions: 36; nonkernel and residual controls: 6
No-global-rational-center rank obstruction: 5 -> 6
Dependent third radical: cross-block relation outside local polar span
Integral unit orbit: 32 exact levels = 108; product identities: 6
Exact gcd versus rational LCD: 1120; orbit denominator checks: 32
Offset filter: 6 identities; raw Hankel identity: 1; gap exponent cases: 7200
PASS: exact symbolic and finite checks; analytic theorems remain paper proofs.
==== check_coded_blocks.py
Conference identity C^2=5I; 729 codewords; weight distribution: {0: 1, 5: 132, 6: 132, 8: 330, 9: 110, 11: 24}
Certified family (blocks, degree, quadratic image, depth): (2, 9, 9, 2)
Certified family (blocks, degree, quadratic image, depth): (5, 81, 51, 3)
Certified family (blocks, degree, quadratic image, depth): (11, 243, 243, 2)
Weight-three and weight-four dependencies rejected; triple has 19 quadrics
Exact coded rational completions: 4 ; nonkernel controls: 2
Dependent critical triple: exact stationarity, zero drift, f(a)=-1/135
PASS: finite algebra and exact identities; all-height proofs are in the manuscript.
==== check_recurrence_extension.py
32 exact polynomial-jet filter identities
6 minimal annihilators modulo rational sequences
3 rational checks of the explicit cutoff
==== check_products_extension.py
18 admissible ordered two-point supports; each has offset multiplicities 2,2,2,1.
Canonical exact table (g, slope, constant coefficient, omega coefficient):
(0, 0) (Fraction(1, 1), Fraction(0, 1)) 2/3 1/3
(0, 1) (Fraction(0, 1), Fraction(0, 1)) 0 0
(0, 2) (Fraction(0, 1), Fraction(0, 1)) -1 -1
(1, 0) (Fraction(0, 1), Fraction(0, 1)) 0 0
(1, 1) (Fraction(-1, 1), Fraction(0, 1)) 2/3 1/3
(1, 2) (Fraction(0, 1), Fraction(0, 1)) -1 0
(2, 0) (Fraction(0, 1), Fraction(0, 1)) -1 -1
(2, 1) (Fraction(0, 1), Fraction(0, 1)) -1 0
(2, 2) (Fraction(0, 1), Fraction(0, 1)) 2/3 1/3
Recovered-product anchor groups 4/1, 2/1, 2/2; exact optimum R_aff = 4.
800 exact full-product gcd/LCD comparisons.
==== check_subspace_tubes.py
rd= 4: margin=1/2, (h, B)=(10, 6), sublevel (h, 1+b_+)=(10, 3)
rd= 5: margin=1, (h, B)=(6, 4), sublevel (h, 1+b_+)=(6, 2)
rd= 6: margin=3/2, (h, B)=(14/3, 10/3), sublevel (h, 1+b_+)=(14/3, 5/3)
rd= 7: margin=2, (h, B)=(4, 3), sublevel (h, 1+b_+)=(4, 3/2)
rd=11: margin=4, (h, B)=(3, 5/2), sublevel (h, 1+b_+)=(3, 5/4)
rd=23: margin=10, (h, B)=(12/5, 11/5), sublevel (h, 1+b_+)=(12/5, 11/10)
Sharpness boundary verified: beta*(3-1) - 1 = 0.
minpoly(2^(-1/3)+5^(-1/3)) degree=9, irreducible=True, [K(omega):Q]=18.
Homogenized 8x8 tube frame determinant = 1 (unimodular / linearly independent).
f_obs critical expansion verified: q^3=0, q^2=0, q^1 is PD quadratic (min eig = 2.8508 > 0).
Dependent-block lower bound r_d >= 5 verified for all r >= 2 distinct blocks.
ALL SUBSPACE-TUBE CHECKS PASSED.
==== coded_blocks.py
{'blocks': 5, 'variables': 11, 'radicands': (2, 5, 7, 11, 770), 'field_degree': 81, 'quadratic_image': 51, 'product_depth': 3}
{'blocks': 11, 'variables': 23, 'radicands': (2, 5, 7, 11, 13, 10010, 385385, 286286, 37180, 9100, 26950), 'field_degree': 243, 'quadratic_image': 243, 'product_depth': 2}

```
