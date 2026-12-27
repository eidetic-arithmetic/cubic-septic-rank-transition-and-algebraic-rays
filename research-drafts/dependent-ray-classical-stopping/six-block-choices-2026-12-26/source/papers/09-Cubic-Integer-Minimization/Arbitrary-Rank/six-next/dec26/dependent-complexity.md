# The cost of an actual optimizer on dependent blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Uniform height theorem](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) · [An all-active neutral family](triple.md#1-a-neutral-end-with-three-representations) · [Exact checks](check_dependent_complexity.py)

## The complexity theorem

Consider the [neutral block problem](active-rank.md#the-sharp-bound) on a rational subpolyhedron of the nonnegative orthant, on a full-rank rational affine lattice. The data are explicit binary rationals. Write $L$ for total bit length, $r$ for the number of blocks, and assume $r\ge2$. The stated hypotheses, including neutrality, are promises. Use either of the following classes.

1. At least two blocks have at most $b$ neighbors each in the quadratic cross terms, with $b\ge1$ fixed.
2. The ternary rank is at least $(1/2+\delta)r$, with $0<\delta\le1/6$ fixed.

**Theorem.** In either class every point in a supplied rational sublevel has $O(L)$ bits **per coordinate**, including the threshold in $L$. Every nonempty instance has an attained finite minimum. Every optimizer has $O(L)$ bits per coordinate without a supplied threshold. Both the per-coordinate bound and the total $O(rL)$ for ordinary separate binary coordinates are optimal. The upper bounds use OpenAI's joint prime count through the [uniform projection theorem](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks).

* Both threshold tests are strongly $\mathsf{NP}$-complete.
* Exact value and an actual optimizer, with an empty status, can be computed in $\mathsf{FP}^{\mathsf{NP}}$. The value and the lexicographically least optimizer are complete for this class under polynomial-time metric reductions. The hardness proof can decode the answer from **any** optimizer.
* Parity of the minimum is $\mathsf P^{\mathsf{NP}}$-complete on the additional promise of a nonempty feasible set with integer minimum.

All lower bounds already use the full orthant and an integral affine lattice of full rank. In the first class the hard inputs can have **one common product**, all weights equal, every block touched in that product and no bounded conjugate product of any nonconstant affine or quadratic polynomial over any number field on the real tube, even on any open supercritical level patch. In the second class the construction can have ternary rank exactly $2r/3$ and every block touched, with independent copies of the six-block group. The complexity results allow the lattice to be part of the input.

## From a local height to the optimizer

Use [Theorem 1 and Lemma 2](dependent-heights.md#finding-the-blocks-by-sampling-columns) there with $k=2$, and a fixed tolerance. A common denominator $M$ for the affine lattice is at most $2^{O(L)}$ by multiplication of input denominators. The height parameter for a supplied sublevel is at most $2^{O(L)}$. This proves the point bound and finiteness of sublevels. All constants are computable and depend only on the fixed class parameters.

For precision, if there is any feasible point there is one of coordinate size $2^{O(L)}$ before using the objective. Write the lattice as $X=v+B z$, and $z=z^+-z^-$ with nonnegative integer parts. Homogenize the polyhedral constraints and the lattice equation with a nonnegative variable $t$. In the resulting nonnegative real cone, primitive integral extreme rays have coordinate size $2^{O(L)}$. Indeed after clearing denominators one row at a time the sum of the logarithms of the nonzero row norms is $O(L)$, by the explicit input length and $\log k\le k$ for a row with $k$ entries. Sign splitting only duplicates entries a bounded number of times. Coordinate rows cost nothing. Apply the minor formula and Hadamard's inequality. Decompose a feasible lift at $t=1$ into at most the ambient dimension many such rays. The rays with $t>0$ have coefficients at most one. On every other ray subtract the floor of its coefficient. This preserves integrality of the two $z$ parts and feasibility. The resulting lift has the desired size.

The incumbent therefore has absolute objective value at most $2^{O(L)}$, so the same point bound applies to every optimizer. A nonempty finite incumbent sublevel attains its minimum. For the algorithms clear a common denominator in the objective values using the coefficient denominators and $M^3$, still with $O(L)$ bits. Guess and check the bounded points for the threshold test. Lattice membership is rational linear algebra. Binary search on the scaled objective gives the exact value. Further binary searches on the grid numerators give the lexicographically least optimizer. All these searches can use a single ordinary $\mathsf{NP}$ oracle for bounded tuples, without deciding the promises.

## Encoding a Boolean objective by parity equations

For a three-literal CNF with $t\ge1$ variables and $m\ge1$ clauses take bits $b_i$ equal to the complements of the truth values. For every clause introduce seven bits, the complements of the parities of the seven nonempty sublists of its three literal values, indexed by positions. These are affine parity equations in the bits. Put $N=t+7m$ and write $z$ for the full bit vector. A false clause contributes seven ones in its group. A true clause contributes three, since a nonzero vector in $\mathbb F_2^3$ pairs to one with four of the seven nonzero vectors. This includes repeated literals.

Give every clause bit weight $A$ and each $b_i$ weight $a_i$, positive integers. Then the weight of a solution with $v$ false clauses is
$$
                A(3m+4v)+\sum_{i=1}^t a_i b_i .                  \tag{1}
$$
For the two threshold tests take $A=t+1$ and $a_i=1$. Satisfiability is exactly weight at most $3mA+t$. For the exact output take $A=2^t$ and $a_i=2^{t-i}$. The remainder modulo $A$ of the minimum encodes the lexicographically greatest truth assignment among those with fewest false clauses.

We recall why access to that assignment suffices. In a deterministic polynomial-time computation with an $\mathsf{NP}$ oracle, guess its transcript, using leading bits for the oracle answers in order. Require a valid witness at each yes answer, with the query computed from the preceding transcript. Pad unused queries deterministically. Encode this polynomial-size verification and its output bits by a Boolean circuit and then a three-literal CNF, placing the transcript variables first. The formula is satisfiable, and the lexicographically greatest transcript is correct by induction on the first variable still to be chosen. A yes answer is preferred exactly when a witness exists, because the continuation can always take all remaining answers to be no. Thus one assignment recovers the function output. For a decision problem include a variable equal to the complement of the output bit, so the corresponding $b_i$ is the desired answer. This argument gives the asserted reductions directly.

## A single active product for all the bits

Write $w_j$ for the $N$ weights of (1) and $W=\max_j w_j$. Take $3N$ pairs, with columns $p_i,h-p_i$, the $p_i$ and $h$ independent. Use $\pi_0=2$ for $h$ and distinct odd primes $\pi_i>3$ for the $p_i$. The positive radicands of a pair are $\pi_i,2\pi_i^2$. Every weight of the **leading cubic** is one. Use the [neutral construction](triple.md#1-a-neutral-end-with-three-representations), grouping consecutive triples of pairs. In triple $j$ set
$$
 u=j(1,1,-2),\qquad v=j(1,-2,1),\qquad
 b_p=j(-8/9,2/9,0),\qquad b_q=0 .
$$
Here $p,q$ denote the first and second blocks of a pair. Write $F$ for the resulting sum in the shared $x$ and all block variables, so its added linear coefficient is $-\frac13\sum_j j^2$. The two neutral equations hold separately on each triple, since they are homogeneous of degree two under this scaling. All $3N$ coefficient pairs $(u_i,v_i)$ are distinct and both entries are nonzero. Thus the [quadratic norm obstruction](quadratic.md#1-the-norm-theorem) applies to the entire system. There is just one occupied projective degree, and every block has exactly one neighbor.

The objective for the reduction is
$$
                       G=\frac{729}{2}(F-F(0)).
$$
For each triple $j$ leave free just the $y$ coordinate of the **second** block in its first pair. Denote this slot by $Y_j$ and its odd prime by $\pi_{i(j)}$. On the slice with the other coordinates and $x$ zero one has
$$
                G=\frac{729}{2}\sum_j P_j Y_j^3,\qquad
                       P_j=2\pi_{i(j)}^2 .                        \tag{2}
$$
All mixed terms vanish here. The other slots will still be genuine lattice directions.

Set $P_{\max}=\max_j P_j$ and $D=48N P_{\max} W$. Choose $s_j$ to be the largest positive integer of a prescribed parity at most $D(w_j/P_j)^{1/3}$. Integer cubing and binary search suffice. Prescribe even parity for all slots except that in the parity reduction prescribe odd parity at the one designated $b_i$. Rounding down by less than two gives
$$
                 0\le w_j-\frac{P_j s_j^3}{D^3}
                   \le \frac{6P_{\max}W}{D}\le\frac1{8N}.        \tag{3}
$$
Indeed the derivative of the cube up to the target is at most three times its square, and $P_j^{1/3}w_j^{2/3}\le P_{\max}W$.

Use $Y_j=s_j k_j$ for integer $k_j$ whose residue vector modulo two solves the affine equations on $z$. Impose on $x$ and every other slot the condition of being a multiple of an even integer $J$. This is a full-rank affine lattice. A basis with polynomially bounded entries in the threshold reduction is immediate by using the $b_i$ as free residues, lifting the affine linear equations as integer expressions and allowing an independent multiple of two on each dependent coordinate, then applying the diagonal spacings. Orthant feasibility requires all the coordinates to be nonnegative. In particular it requires $k_j\ge0$.

Choose
$$
                         U_0=\frac{729}{2}D^3(1+\sum_j w_j).
$$
Let $H$ be the bound in the [local height theorem](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) for this threshold and the actual coefficients of $G$. Take $J$ even, larger than $H^C$ for the fixed integer exponent of that theorem with $k=2,b=1,M=1$. This uses the enclosing **integer grid**, so $J$ has no effect on $H$ or on the exponent. Thus the entire feasible sublevel $G\le U_0$ lies on the slice (2). Every bit solution has a representative there with $k_j=z_j$. In particular the sublevel is nonempty. On it the least cost at fixed residues has exactly $k_j=z_j$ by strict increase of the cubic on nonnegative numbers. By (3) the scaled cost $2G/(729D^3)$ differs downward from the integer cost (1) by at most $1/8$. The integer minimum is recovered by rounding, and every optimizer encodes an optimum bit vector.

For either threshold convention, use $(729/2)D^3(3mA+t+1/2)$. For parity, the unscaled value of $G$ in (2) is $729\sum_j \pi_{i(j)}^2 s_j^3 k_j^3$, whose parity is precisely the designated bit. In fact $G$ is integral everywhere on this lattice. After multiplication by $729$ all denominators of $F-F(0)$ clear, and all monomials have an even coordinate factor except pure powers on the free slots, which in (2) already have even coefficient before division by two.

Distinct primes of the required size are available by sieving an initial interval of polynomial length. All coefficient heights, $D,U_0,J$ and lattice entries are polynomial in $t+m$ for the threshold weights, proving strong hardness. For the exact outputs their bit lengths are polynomial. Although the universal exponent for $J$ can be large, it is a single computable constant independent of the Boolean input.

## Independent product groups at the sharp rank

For the second class use distinct primes $\rho_j>3$ for the common products of different triples, independent also of every $\pi_i$. Now the ternary rank is $4N$ on $6N$ blocks. Take $u=(1,1,-2)$ and $v=(1,-2,1)$ in each triple. The [two independent equations](triple.md#1-a-neutral-end-with-three-representations) with $\kappa=1/\rho_j$ have the solution
$$
       b_q=0,\qquad b_p=\frac4{9\rho_j}(-\rho_j-2,\rho_j-1,0).
$$
The extra linear term in triple $j$ is $-2x/(3\rho_j)$. Multiply each entire triple objective by $81\rho_j^2$ and sum to obtain $F$. Use $G=F-F(0)$. The multiplier clears the denominators of every nonconstant coefficient, including the $3b_p^2$ contributions to the shared linear coefficient. Thus the actual coefficients are integers of polynomial magnitude. The first free slot of each triple now costs $P_jY_j^3$ with $P_j=81\rho_j^3\pi_{i(j)}^2$ odd. The argument (2)–(3) applies with the scalar $729/2$ replaced by one. On the optimizer slice the value has the designated parity. This gives both complexities at rank $2r/3$.

## An output length obstruction for every optimizer

Use the first family with increasing $r$, and keep the ordinary integral slots except for
$$
                              x\equiv 2^h\pmod {2^{h+1}}.
$$
Take $h$ larger than the total length of the other data and tending sufficiently rapidly to infinity. Then $L=O(h)$. At $x=2^h$ round each shifted slot to a nearest integer. The point is positive for large $h$ and its cost is at most $H_0^{O(1)}2^h$ by the expansion in [the real estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection), with $H_0$ bounding $r$ and the coefficient and radicand heights alone.

Every optimizer has $x\ge2^h$. In the normalized coordinates of that estimate its distance $D_0$ from the unshifted direction is at most $H_0^{O(1)}$. Indeed the leading lower bound is a fixed inverse power of $H_0$ times $\max(x,D_0)D_0^2$ and the lower terms cost at most $H_0^{O(1)}(xD_0+D_0^2+x+D_0+1)$. Divide the comparison with the incumbent by $\max(x,D_0)$ and solve the resulting quadratic inequality. Each original slot is therefore at least $2^h H_0^{-O(1)}$ for sufficiently large $h$. Choose $\log H_0=o(h)$. All coordinates of **every** optimizer require $\Omega(L)$ bits, hence the ordinary output requires $\Omega(rL)$ bits. One may use the second family identically. This concerns explicit coordinates and places no lower bound on compressed descriptions.
