# Correction notice: Corollary 12.3 — inverse cube classes

**26 December 2026.** The [original source, pp. 45–46](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/3203ac405bec37f672858fa309e662a326c57457/research-drafts/algebraic-ray-optimization/subspace_tubes.tex#L193-L222) and [original PDF](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/3203ac405bec37f672858fa309e662a326c57457/research-drafts/algebraic-ray-optimization/Effective-Optimization-at-Algebraic-Rays.pdf#page=46) remain archived. The all-points cutoff in Corollary 12.3 is false as printed: distinct nontrivial cube classes need not generate different cubic fields. In particular 2 and 4 are inverse classes. Their joint direction has rational rank three, not five. At width exponent 1/2 the required margin is zero.

## Exact counterexample

Take \(C=N_2(x,y_1,z_1)+N_4(x,y_2,z_2)\), with \(N_m(x,y,z)=x^3+my^3+m^2z^3-3mxyz\), and zero lower terms. Set \(\alpha=\sqrt[3]2\), \(\theta=1/\alpha\). The direction is \((1,\theta,\theta^2,\theta^2,\theta/2)\). The cubic is nonnegative on the orthant. The point at the origin minimizes it; this does not bound every point of a sublevel. Write

\[
 (1+\alpha+\alpha^2)^{4k}=x+y\alpha+z\alpha^2.
\]

The base unit has norm one; its fourth power is one modulo two, hence y is even. The nonnegative integral vector \((x,y,z,z,y/2)\) has both norms equal to one and x grows without bound. The squared modulus of the complex conjugate is the reciprocal of the positive real unit. It also equals half the sum of squared differences of \(x,\alpha y,\alpha^2 z\). Since the real unit is at least x, each transverse difference from the direction at parameter x is bounded by \(2/\sqrt{x}\). This gives an unbounded sequence with grid denominator one and a fixed tube width.

The argument requiring rank at least five must assume at least two **nonproportional** nonzero ternary columns (or directly assume that rank); count distinct exponent vectors among \(0,\pm a_i\) in the independent cube-class basis. This fixes the rank implication, not the separate effective row-extraction requirement in Theorem 12.1. The historical replay's hard-coded independent-pair test did not validate the input cube classes. [Regression check](check_inverse_cube_classes.py) tests the counterexample directly, including exact cube inequalities. The original TeX, PDF, checkers, replay and formal estimates remain unchanged historical artifacts, to be read with this notice. The separate distance-five construction excludes proportional columns, and newer neutral-block results require projectively distinct nonzero columns and their own hypotheses. No blanket correction to those separate results or generic rank-six decision is asserted.
