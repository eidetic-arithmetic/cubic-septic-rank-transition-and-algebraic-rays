# All lower terms in two families of leading cubics

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Quantitative row construction](rows.md#2-a-row-lemma-with-a-rank-choice) · [Fourth-point elimination without a size condition](fourth.md#1-the-six-block-decision)

The Hermite–Padé cutoff depends on how many rationally independent **differences of normalized offsets** survive rational translation. Two operations bound that number before the lower terms of the objective are known. The first moves the three vertex shifts of a nonic triangle onto the plane of the three midpoint shifts. The second takes the rational rank of the incidence matrix of signed pair representations.

## 1. A triangle with every rational perturbation

**Theorem 1.** Put
$$
             A=1+3/M,\qquad B=1+6/M,\qquad M\equiv1\bmod9 .
$$
Assume $M$ positive, $[\,\mathbb Q(A^{1/3},B^{1/3}):\mathbb Q\,]=9$ and $M\ge M_0$ from [the row lemma](rows.md#2-a-row-lemma-with-a-rank-choice) for the six exponents of $1,a,a^2,b,b^2,ab$ with $a=A^{1/3},b=B^{1/3}$, parameters $c=(3,6)$, $\beta=1+1/24$ and $\epsilon=1/96$. For the [triangle leading cubic](../general/triangle.md#1-what-persists-at-rank-six) with arbitrary positive rational weights, **every rational perturbation of degree at most two** admits exact minimization and strict and weak threshold decisions on the nonnegative orthant, its rational subpolyhedra and full-rank rational affine lattices, by classical arithmetic. Whenever bounded below, fixed sublevels are effectively finite.

There are infinitely many eligible $M$. Prescribe $M+3,M+6$ to be divisible exactly once by respectively two different primes greater than three, together with the indicated congruence at three. The two valuations give cube-class independence. The lower bound on $M$ is independent of all weights and lower terms.

**Proof.** The only difficult case has vanishing quadratic value at the direction and vanishing stationary minimum of the linear coefficient. The [normal form for the stationary classes](../general/triangle.md#2-the-stationary-classes-and-a-diagonal-plane-cubic) applies. Its mixed terms require a nonzero rational solution of
$$
                 e_0^3+A e_1^3+B e_2^3=0 .
$$
Reduce a primitive integer solution modulo nine after multiplying by $M$. The coefficients are $1,4,7$ and the possible cube residues are $0,\pm1$. No nonempty signed sum of distinct elements of $1,4,-2$ is zero modulo nine. Hence all three entries would be divisible by three. This excludes the mixed terms.

For clarity, the next step works for **every** unmixed stationary triangle, independently of the congruence restriction. Use the normalized offsets $P_i,M_i$ of its three vertices and three midpoints in cyclic order, with indices modulo three. In this proof $M_i$ is a midpoint and $M$ is the specialization denominator. The normal form gives
$$
    T_0=\tau_0+\tau_1+\tau_2,\qquad
    c_i'=\frac{1/k_i}{\sum_j 1/k_j},\qquad
    P_{i+1}-P_i=c_i'T_0-\tau_i,\qquad
    M_i=P_i+\tfrac12 c_i'T_0-\tau_i .
$$
Here $k_i>0$ are the rational weights and
$(\tau_0,\tau_1,\tau_2)\in\mathbb Q\times a\mathbb Q\times b\mathbb Q$.
Set $P_0=0$ by choosing the ray parameter. In a formal three-dimensional rational space take basis $\tau_i$, mapped to the actual numbers afterward. Thus this argument also permits some of the numbers to be zero.

Define the linear functional $J$ by
$$
            J(\tau_i)=\tfrac12(c_{i-1}'+c_i'),\qquad J(T_0)=1 .
$$
All three midpoints have the same $J$ value, since
$$
          M_{i+1}-M_i=\tfrac12(c_i'+c_{i+1}')T_0-\tau_{i+1}.
$$
For each vertex replace $P_i$ by $P_i-\rho_i\tau_i$, where
$$
              \rho_i=\frac{c_{i-1}'}{c_{i-1}'+c_i'} .
$$
This makes its $J$ value equal to that of $M_i$. The change is a rational translation in the original coordinates because the three vertex multipliers are $1,a^2,b^2$. All six normalized offsets now have differences in a plane. Their images after evaluation span at most two dimensions of differences over $\mathbb Q$. Thus $d\le3$ in [Theorem 1 on changing rows](rows.md#1-the-cutoff), exactly sufficient with $N=6$. A translation only requires enlarging the denominator of the fixed grid when applying the cutoff.

The sign tests and final enumeration are given in §3. This proves Theorem 1. In particular no local test on the diagonal cubic is needed if the stationary mixed coefficients are already known to vanish. $\square$

## 2. A rank test for dependent blocks

Use the [distance-four code model](../opposite-products.md#1-a-distance-four-theorem) with $r\ge2$ blocks, but take independent generating cube classes represented by $\pi_j=1+c_j/M$, where the $c_j$ are distinct nonzero integers. Work only at $M$ for which these numbers are positive and independent modulo cubes. Such $M$ are available by prescribing distinct large prime divisors exactly once in $M+c_j$, avoiding all nonzero $c_i$ and $c_i-c_j$. Use the exponent vectors of $1,\theta_i,\theta_i^2$ in the row lemma, with the signs dictated by $\theta_i=m_i^{-1/3}$. Rational rescalings to other representatives are allowed. These vectors are distinct modulo three.

In the free rational space on the $2r$ signed slots define a subspace $D$ as follows. For every pair of representations of the same signed sum, include the vector
$$
              E_p+E_q-E_u-E_v,\qquad p+q=u+v ,
$$
where $E_z$ is the unit vector of the signed slot $z$. Use only sums from distinct blocks. Take both orientations and compute rank over $\mathbb Q$.

**Theorem 2.** If $\dim D\le 2r-4$, every rational lower perturbation of every positive rational weighting admits the decisions of Theorem 1 for $M\ge M_0$ of [Lemma 2](rows.md#2-a-row-lemma-with-a-rank-choice), with $N=2r+1$, $\beta=1+1/(4N)$ and $\epsilon=1/(16N)$. One may omit classes already eliminated by the [opposing equations](../opposite-products.md#2-the-two-opposing-equations) or the [fourth-point rule](fourth.md#2-a-deletion-rule) in the neutral case.

**Proof.** The [block polar reduction](../opposite-products.md#2-the-two-opposing-equations) gives separate rational translations and a cross term $G_2$ with coefficient values summing to zero at each signed degree. Its normalized gradient $(P_i,R_i)_i$ at the mark is a real algebraic linear combination of the generators of $D$, by subtracting a reference representation at each signed sum. The entries of this gradient therefore span a space of dimension at most $\dim D$ over $\mathbb Q$.

Translate the $y_i,z_i$ slots by their own rational block translations and keep the common $x$ fixed. In the order of the corresponding two marked coordinates the normalized stationary offsets are
$$
           -b_i-\frac{2P_i+R_i}{9\lambda_i},\qquad
           -b_i-\frac{P_i+2R_i}{9\lambda_i}
$$
with $b_i$ rational. The additional $x$ offset is zero. Hence their differences span at most $1+\dim D$ rational dimensions and $d\le2+\dim D\le 2r-2=N-3$. Apply the row cutoff and §3. This proves Theorem 2. $\square$

**Examples.** For each of the two six-block codes the exact incidence rank is seven, as checked in [the script](check_fourth.py). The second one has the stronger unrestricted conclusion of [the fourth-point theorem](fourth.md#1-the-six-block-decision). The first one has [neutral perturbations that defeat every affine norm](triple.md#1-a-neutral-end-with-three-representations), yet here the cutoff works for all its lower terms in the indicated range of $M$.

More generally take $s\ge3$ pairs with columns $p_i,q_i=h-p_i$ as in [the construction](triple.md#1-a-neutral-end-with-three-representations), using $2s$ blocks. The only words of weight four are differences of two pairs, by the description of the kernel. The representations of $h$ and $-h$ therefore give at most $2(s-1)$ dimensions. Every remaining generator, up to overall sign, compares either
$$
    p_i-p_j=q_j-q_i
        \quad\text{or}\quad p_i-q_j=p_j-q_i
$$
or an opposite representation. In these comparisons the entries on $p_i,-q_i$ are negatives of one another and likewise those on $-p_i,q_i$, at every pair index $i$. This initially gives at most $2s$ more dimensions. In the resulting $2s$ coordinates on $p_i,q_i$ the total sum is zero, since each comparison has one positive and one negative entry in those slots. Thus the combined bound is $4s-3$ before accounting for intersection. To see the needed extra saving, let $v_i=E_{p_i}-E_{-q_i}$, $w_i=E_{q_i}-E_{-p_i}$. All the differences $v_i-v_j$, $w_i-w_j$, $v_i-w_j$ for $i\ne j$ occur among these remaining generators, by using the two comparisons and interchanging signs or indices. They span the full space of coefficient sum zero in $v_i,w_i$. For any $\sum_i t_i=0$ the vector $\sum_i t_i(v_i+w_i)$ also belongs to the first subspace, being a difference of the positive and negative pair comparisons. This gives intersection of dimension $s-1$. In fact the intersection has exactly this dimension, since the first subspace consists of equal entries on each positive pair and equal entries on each negative pair with both lists summing to zero. Hence
$$
                           \dim D=3s-2\le4s-4.
$$
This proves the rank criterion for arbitrary length in this family, with no restriction to a single occupied product.

## 3. From a tube cutoff to a decision

The [triangle Hessian](../general/triangle.md#1-what-persists-at-rank-six) and the separate positive binary forms of the blocks have positive definite transverse restriction at their unique orthant zero ray $p$. Test feasibility first. If the ray is outside the recession cone the leading form dominates beyond an effective box by compactness and real elimination. Otherwise every nonzero rational wall opens strictly at $p$ by independence. Negative quadratic value at the mark gives unboundedness by rounding on the ray. At zero quadratic value and negative transverse minimum the line with the minimizing shift visits every small open ball modulo the lattice arbitrarily late by density of the continuous linear flow. All these late visits are feasible and give unboundedness. A positive first nonzero value gives growth by the positive transverse estimate. More explicitly one completes the transverse quadratic, and in a sufficiently narrow cone the cubic in the error is absorbed by half the positive quadratic times the height, up to an additive constant. These arguments and the handling of translations are detailed in [the earlier decision proof](../unit-phase.md#6-thresholds-and-minima).

At neutral drift this estimate gives a width bound $BT^{-1/2}$ at every fixed sublevel, with a constant and a starting box obtainable by real elimination. The preceding theorems bound every lattice visit outside that box. For minimization take any feasible value as incumbent, then enumerate the finite sublevel box on the original coset with all the original domain tests. The same argument applies to either threshold convention. Only the ordinary density statement is used for a negative decision on boundedness. No estimate for the first dense visit enters the algorithm.
