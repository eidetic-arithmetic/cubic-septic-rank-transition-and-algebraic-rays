# Ternary lines exclude the simultaneous curves

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The common curve](one-curve.md#the-simultaneous-conclusion) · [The projection obstruction](dense-projections.md#a-simultaneous-obstruction-for-all-choices-of-rows) · [Checks](check_ternary_lines.py)

## A uniform bound at every neutral shift

Take all $r=(3^s-1)/2$ projective columns of $\mathbb F_3^s$, with independent cube classes from distinct primes as in [the full system](dense-curves.md#the-height-alternative). Use arbitrary rational lower terms satisfying the two neutral conditions. Take $n=2r+1$, and let $H\ge2$ bound $n$, the radicands, the coefficient heights including weights, the absolute sublevel threshold and the grid denominator.

**Theorem.** There are absolute computable integers $c,s_0$ with the following properties.

* If all block weights are equal and $s\ge2$, every point of the given orthant sublevel on the grid satisfies
  $$
                            \|X\|_\infty\le H^{n^c}.               \tag{1}
  $$
* If $s\ge s_0$, it suffices that all weights are equal **outside a ternary subspace of codimension at least $s_0$**. In this range (1) follows by elementary height estimates, projective curve theory and algebraic elimination. There is no arithmetic approximation input in this step.

For $s<s_0$ the bounded-degree result used below for (1) is the [real-place estimate](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) from OpenAI's joint prime count. The full result gives polynomial bit bounds for **every** point and for every optimizer, also with rational cuts and full-rank rational affine lattices by the [incumbent argument](dependent-complexity.md#from-a-local-height-to-the-optimizer). In particular it applies to all the equal-weight examples where [every linear projection needs growing field degree](dense-projections.md#a-simultaneous-obstruction-for-all-choices-of-rows). An explicit bound for the codimension is given below. We do not determine the least possible codimension.

The geometric ingredient is independent of integral points. On a curve of genus zero or one take functions with distinct single double poles. A difference of two such functions has finite fibers. If its value at a third pole is prescribed by the first two functions, the third pole is algebraic over their data. Three evaluations then determine a function with a prescribed double pole. Applied to parallel triples this gives an affine ternary dependence of bounded tuples in characteristic zero. We show that such a dependence cannot have arbitrarily large rank.

## Symmetry at conjugate marks

Suppose a point exceeds the height cutoff of [the common-curve theorem](one-curve.md#the-simultaneous-conclusion). Use its notation $Y_i,P_i$ for the degree-two functions and their distinct double poles, labelled by $i\in\mathbb F_3^s$. The same symbols $Y_i$ denote the ambient conjugate coordinates. Recall that $Y_k(P_i)=u_k^i$ for $k\ne i$.

In these coordinates the leading cubic is
$$
                \sum_{\{i,j,k\}} c_{ijk}Y_i Y_j Y_k,
$$
over unordered triples of distinct indices. For a block labelled by $g$, its contribution to $c_{ijk}$ is $27\lambda_g$ if $g\cdot i,g\cdot j,g\cdot k$ are all distinct, and zero otherwise. Indeed the normalized slots of this block and the shared slot are the three Fourier readings of the three sums of $Y_i$ at the respective values of $g\cdot i$. The factorization of the cubic norm is the product of three times each of these sums. In particular no slot occurs twice in a monomial in the conjugate coordinates.

Write $Q$ for the homogeneous quadratic. The stationary condition gives
$$
                      H_C(d_i)a^i+\nabla Q(d_i)=0
$$
in the original coordinates, with $H_C$ the Hessian of the leading cubic. It holds on the transverse space by minimization, and on $d_i$ by homogeneity and $Q(d_i)=0$. The $j$th reading after the coordinate change therefore identifies $-\sum_{k\ne i,j} c_{ijk}Y_k(P_i)$ with the mixed $ij$ entry of the Hessian of $Q$. Its symmetry gives
$$
                  \sum_{k\ne i,j}c_{ijk}\bigl(Y_k(P_i)-Y_k(P_j)\bigr)=0 .
                                                                    \tag{2}
$$

Suppose that the weights outside a subspace $W$ are all $\lambda$. Take $i,j$ distinct and in $W^\perp$. Blocks $g\in W$ cannot distinguish these two indices, so in (2) the coefficients are exactly those of the equal-weight case. When $k=-i-j$ each $g$ distinguishing $i,j$ counts. For any other $k$ the two differences $i-j,k-j$ are independent, and exactly a third as many count. Thus the coefficient is a common positive constant, tripled at $k=-i-j$. The third index also belongs to $W^\perp$.

For **all** marks put
$$
         V_i=\sum_{l\ne i}Y_l(P_i),\qquad B_i=Y_i+V_i .
$$
In particular the sum includes marks outside the chosen subspace. Each $B_i$ still has pole divisor $2P_i$. On any three distinct indices $i,j,k$ of $W^\perp$ with $i+j+k=0$, (2) becomes
$$
               2\bigl(B_k(P_i)-B_k(P_j)\bigr)=B_j(P_i)-B_i(P_j).
                                                                    \tag{3}
$$
Indeed the unweighted sum in (2) is $V_i-V_j-Y_j(P_i)+Y_i(P_j)$ up to its common factor.

The three cyclic versions give
$$
\begin{aligned}
 B_i(P_j)+B_j(P_i)&=B_j(P_k)+B_k(P_j)=B_k(P_i)+B_i(P_k),\\
 B_i(P_k)-B_j(P_k)&=\tfrac12\bigl(B_i(P_j)-B_j(P_i)\bigr).
\end{aligned}                                                       \tag{4}
$$
For example add the three equations to see that the two cyclic sums of the six evaluations agree, then substitute in (3).

## Three evaluations recover the next function

Work over an algebraically closed field of characteristic zero. On the same smooth projective curve of genus zero or one suppose the marks are indexed by an affine space over $\mathbb F_3$ and satisfy (4) on all lines. Include the coefficients of a fixed model of the curve in the base field.

Choose a one-dimensional ternary subspace and group the indices into its cosets. Write $Z_I$ for all the data of the three points and three functions in coset $I$. These have uniformly bounded presentations. In genus zero take an affine parameter avoiding infinity at the marked points, and write
$$
              B_i(t)=b_i+c_i/(t-t_i)+a_i/(t-t_i)^2,\qquad a_i\ne0.
$$
In genus one take a short Weierstrass model with origin outside the marks. Then
$$
                     B_i(P)=a_i x(P-P_i)+b_i,\qquad a_i\ne0 ,
$$
by the two-dimensional space of functions with poles bounded by $2P_i$. In each case twelve field coordinates per coset suffice.

Whenever $I,J,K$ are distinct cosets with $I+J+K=0$, every coordinate of $Z_K$ is algebraic over the field generated by $Z_I,Z_J$. Indeed for each $k\in K$ take $i\in I$ and the unique $j\in J$ with $i+j+k=0$. The second equation of (4) restricts $P_k$ to one fiber of $B_i-B_j$. This function is nonconstant, since its poles are distinct. The fiber is finite. With $P_k$ known, use all three choices of $i$ in $I$. The first equation of (4) now gives three values $B_k(P_i)$. These determine $B_k$ uniquely in the space of functions with poles bounded by $2P_k$, since a nonzero difference cannot have three distinct zeros. Solving the resulting linear system proves the algebraicity assertion. This argument includes the cases where just two evaluations would be dependent.

## A finite ternary obstruction in characteristic zero

Here is a general version with an explicit bound. Use an algebraically closed field $L$ of characteristic zero. Write $T=\mathbb F_3^3$, with basis $a,b,c$.

**Lemma.** Let $S$ be a finite set of tuples in $L^m$. Suppose a constructible set of arrays $(Z_i)_{i\in T}$ satisfies the following conditions.

* $Z_0$ is fixed. Every triple in $S^3$ occurs as $(Z_a,Z_b,Z_c)$ in some array with **all** entries in $S$. Repetitions are allowed.
* In every array, over every algebraically closed extension of $L$, each tuple on an affine line of $T$ is algebraic over $L$ and the other two tuples.
* The set is a union of at most $h$ locally closed sets, each given by equations of degrees at most $q\ge1$ and open conditions.

Then
$$
             |S|\le D_m,\qquad D_0=1,\qquad
             D_{j+1}=h q^{27m}D_j^{28}.                           \tag{5}
$$

**A drop in dimension.** Take an affine algebraic set $V\subseteq L^m$ of dimension $d>0$ containing $S$. Restrict every entry of the constructible set to $V$. The closure $R\subseteq V^3$ of the projection to $(Z_a,Z_b,Z_c)$ has dimension strictly less than $3d$.

Indeed if it had dimension $3d$, take a generic array on a locally closed component with this image dimension. In an algebraic closure $K$ of its function field the entries $Z_a,Z_b,Z_c$ together have transcendence degree $3d$ over $L$. For each $i$ let $A_i$ be the $K$-span of the differentials of the entries of $Z_i$ in $\Omega_{K/L}$. In characteristic zero the dimension of such a span equals the transcendence degree of the entries, by extending an algebraically independent subset to a transcendence basis and using separability. In particular $\dim A_i\le d$, $A_0=0$, and $A_a,A_b,A_c$ have dimension $d$ in direct sum. Dependence on the lines gives
$$
        A_{-i-j}\subseteq A_i+A_j,\qquad A_{-i}=A_i,\qquad
        A_{i+j}\subseteq A_i+A_j .
$$
The first inclusion for $i=j$ is automatic and the second follows by taking $j=0$ in both directions.

Identify the three summands with copies of a $d$-space. Both projections of $A_{a+b}$ in the first two summands are onto, using for instance $A_a\subseteq A_{a+b}+A_b$. Its dimension is at most $d$, hence it is the graph of an isomorphism. Likewise for $b+c$. Choose the identifications to give
$$
               A_{a+b}=\{(x,x,0)\},\qquad A_{b+c}=\{(0,x,x)\}.
$$
Now $A_{a+b+c}$ lies in the intersection of $A_{a+b}+A_c$ and $A_a+A_{b+c}$, and projects onto the third summand. It is exactly the diagonal $\{(x,x,x)\}$. Hence $A_{a+c}=\{(x,0,x)\}$ by projection along $A_b$ and the bound $d$. Intersect $A_{a+c}+A_{b+c}$ with $A_a+A_b$ to obtain $A_{a-b}=\{(x,-x,0)\}$, using again surjectivity on the first coordinate. Similarly $A_{b-c}=\{(0,x,-x)\}$.

But $a+b+c=(a-b)+(c-b)$ in the ternary space. Thus every diagonal vector must lie in $A_{a-b}+A_{b-c}$, whose coordinates sum to zero. This forces $3x=0$ for all $x$, impossible.

**A drop on the entire finite set.** Write $D$ for the sum of the degrees of the irreducible components of $V$. We have
$$
                          \deg R\le M=h q^{27m}D^{27}
$$
in the same convention. Indeed $V^{27}$ has degree at most $D^{27}$ by intersecting the cylinders of its factors. On each component where one equation fails identically to vanish, cutting by it costs a factor at most $q$ by Bézout and lowers the dimension. Repeat on each surviving component while needed, at most $27m$ times on any branch. An open condition simply discards components when taking the closure. Linear projection and closure do not increase degree. For an irreducible component this follows by pulling back a general linear section of the image of complementary codimension, then cutting the general fibers by further general hyperplanes.

For every dimension-$d$ component $W$ of $V$, some polynomial of degree at most $M$ vanishes on $R$ without vanishing identically on $W^3$. To see this, choose a point of $W^3$ outside $R$. Separate it from each irreducible component of $R$ by a polynomial of degree at most that component's degree and multiply. Such a polynomial comes from projecting the projective closure of a dimension-$e$ component to $\mathbb P^{e+1}$ from a general center. Its image is a hypersurface of degree at most the original degree, and the fiber through the chosen point misses the component by dimension.

Since $(S\cap W)^3\subseteq R$, there must be a polynomial of degree at most $M$ in **one** tuple, vanishing on $S\cap W$ without vanishing identically on $W$. In fact if evaluation on $S\cap W$ were injective for polynomial functions of degree at most $M$ on $W$, its third tensor power would be injective. This contradicts the preceding polynomial on $W^3$, of degree at most $M$ separately in each tuple.

Cut each such $W$ by its polynomial and keep the lower-dimensional components of $V$. This still contains all of $S$, has dimension at most $d-1$ and has degree at most $DM$. Iterating from $V=L^m$ reaches dimension zero in at most $m$ steps, proving (5). $\square$

## A computable cutoff in the rank

Apply the lemma to the set $S$ of all three-point coset tuples, using a linear splitting and a fixed ordering of the three positions in each coset. Thus $m=12$ and $|S|=3^{\dim W^\perp-1}$. Fix $Z_0$ equal to the tuple at the zero coset. To obtain an array realizing a triple at $a,b,c$, pull back along the linear map from $T$ sending $a,b,c$ to the three coset labels of that triple. In particular there is **no** requirement that the original labels be independent.

For the constructible conditions allow any kernel of this map. Impose equality of tuples in the same kernel coset and pairwise disjoint marks on distinct cosets, with three distinct marks in each tuple. On an uncollapsed line impose (4) for every choice of positions in the three tuples summing to zero in $\mathbb F_3$. This suffices for algebraicity by the three-evaluation argument. On a collapsed line all three tuples coincide and algebraicity is automatic. The array conditions also impose the indicated presentations of all points and functions on the fixed model.

For clarity one can take
$$
            h=3^9 2^{\binom{81}2},\qquad q=12 .
$$
Every kernel is the kernel of a ternary three-by-three matrix. In genus one, on distinct marks with different $x$ coordinates use the usual secant formula for $x(P_i-P_j)$. If the $x$ coordinates agree, the marks are opposite, and use the doubling formula with nonzero denominator. These two charts for each relevant pair suffice. Each evaluation has numerator of degree at most five and denominator of degree at most two, so clearing denominators in any equality in (4) costs degree at most eleven. The equations for chart choices, point membership, equalities and open conditions also fit the claimed bounds. In genus zero the displayed rational formula is already sufficient.

For instance one may take $s_0=2+\lceil\log_3 D_{12}\rceil$ using (5). For $\dim W^\perp\ge s_0$ no high visit from the common-curve theorem is possible. This proves (1) there by the [real sublevel estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection), enlarging $c$ to absorb its bounded powers. For the remaining finitely many $s<s_0$ use the [local height theorem](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) with two blocks, $b=3^{s_0}$ and $M\le H$. Its fixed exponent can again be absorbed in $n^c$. This completes the proof.
