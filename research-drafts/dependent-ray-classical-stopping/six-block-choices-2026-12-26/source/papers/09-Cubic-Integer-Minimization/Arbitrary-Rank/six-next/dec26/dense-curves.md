# A classical polynomial bit bound or simultaneous curves of bidegree two

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Why small-field projections can all fail](dense-projections.md#a-simultaneous-obstruction-for-all-choices-of-rows) · [The real estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection)

## The height alternative

Use the full projective system of the [projection obstruction](dense-projections.md#a-simultaneous-obstruction-for-all-choices-of-rows), with **arbitrary positive rational weights**. Thus $n=3^s\ge81$ is both the number of coordinates and the degree of the radical field $K$, and the direction $d$ is a basis of $K$ over the rationals. Let $E=K(\omega)$ with $\omega$ a primitive cube root of unity. The $n$ conjugate directions $d_i$, indexed by $i\in\mathbb F_3^s$, form the columns of an invertible matrix $D$, with $d_0=d$. Put
$$
              Y=D^{-1}X,\qquad u^i=D^{-1}a^i ,
$$
where $a^i$ is the conjugate of the minimizing shift $a$, taken with first coordinate zero in the original coordinates. Thus the $i$th conjugate stationary line is parallel to the $i$th coordinate axis in the new coordinates.

Assume neutrality. Let $H\ge2$ bound $n$, all radicands, the multiplicative heights of the weights and lower coefficients, the grid denominator $M$, and the absolute value of the sublevel threshold. The points under consideration are in the given sublevel on $M^{-1}\mathbb Z^n$ in the nonnegative orthant.

**Theorem.** There is an absolute computable $c$ such that any such point with first coordinate $x>H^{n^c}$ forces all of the following conditions.

1. For **every** two indices $i\ne j$ the $n-2$ pairs
   $$
                      (u_i^k,u_j^k)\qquad(k\ne i,j)
   $$
   and the actual pair $(Y_i,Y_j)$ lie on the same absolutely irreducible curve over $E$ of bidegree $(1,1)$ or $(2,2)$. These curves have coefficient bits polynomial in $n,\log H$ and can be computed from the input **before knowing the point**.
2. Some pair must have bidegree $(2,2)$. The pairs of bidegree $(1,1)$, together with the diagonal, are exactly the pairs within cosets of a proper ternary subspace.
3. For the curves in item 1 the point $(\infty,u_j^i)$ lies on the curve, and likewise with $i,j$ exchanged. If all points of this kind are simple roots in the finite variable, the height bound holds. Thus at least one of the quadratic curves must have a repeated root at infinity.

In particular, **one** pair whose offset pairs do not lie on any curve of bidegree at most $(2,2)$ gives an unconditional polynomial bit bound on every point. One test is a nonzero $9$ by $9$ minor evaluating $U^a V^b$, $0\le a,b\le2$, on the offset pairs. For every choice of weights this test holds off a proper algebraic subset of the quadratics vanishing at the direction. The height argument uses elementary field norms, linear algebra and resultants. In particular it applies on a dense open subset of the family defeating **every** small-field rational linear projection.

The bound is for one sublevel with the stated input heights. It also bounds every optimizer on a rational affine lattice in a rational subpolyhedron of the orthant when a feasible point is given or found by the [small incumbent argument](dependent-complexity.md#from-a-local-height-to-the-optimizer). The exceptional systems with simultaneous quadratic curves are not settled by the theorem.

## Two conjugate coordinates at a time

We use the following quantitative conventions. An element of $E$ is small if its conjugates have size at most $H^{n^{O(1)}}$ and a positive integer at most that size makes it integral. A polynomial of degree $n^{O(1)}$ in a fixed number of variables is small if its coefficients are small, with the same bound for a common denominator. All exponents below are absolute and computable. Only a bounded number of successive stages is used. At each stage the new polynomial bounds can be taken from the previous ones by products, sums, determinants, factorization or resultants of the indicated sizes. The constant $c$ in the theorem is chosen larger than the final exponents.

Every nonzero small element is at least $H^{-n^{O(1)}}$ in absolute value at every embedding, by the norm in degree $2n$. The entries of $D,D^{-1}$ and all offsets are small. In fact $D$ is a Fourier matrix with rows rescaled by the directional entries. The formula for its inverse and the [explicit formula for $a$](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) use only sums of polynomially many products of bounded length. The denominators are cleared by polynomially many input factors and powers of the radicands. These bounds also give polynomial bit sizes in the radical basis by Fourier inversion, pairing the two choices of $\omega$ for the basis $1,\omega$ over $K$.

The [real width estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) gives, with $e_0$ the coordinate vector,
$$
                Y=x e_0+u^0+O(H^{n^{O(1)}}x^{-1/2}).              \tag{1}
$$
The coordinates of $Y$ have a common integer denominator at most $H^{n^{O(1)}}$ in the ring of integers of $E$. They are permuted by the Galois action on the marks, because $X$ is rational. This action consists of translations of the ternary index set and their composites with sign reversal, by independent cube classes and complex conjugation. In particular each $Y_i$ has a conjugate of size at least $x/2$. No nonzero small univariate polynomial of the degrees used below can vanish at $Y_i$, by the root bound after applying the corresponding automorphism.

Fix $i\ne j$. For nonnegative $a,b$ with
$$
                           a+b\le(n-3)/2
$$
take the space of polynomials $P(U,V)$ over $E$ of bidegree at most $(a,b)$ vanishing at the $n-2$ offset pairs. There is a basis of small polynomials by minors, since the interpolation matrix has at most $n$ rows and $O(n^2)$ columns. For each basis polynomial,
$$
 \big|{\rm N}_{E/\mathbb Q} P(Y_i,Y_j)\big|
                   \le H^{n^{O(1)}} x^{\,2(a+b)-(n-2)} .          \tag{2}
$$
Indeed for an automorphism $\sigma$ put $k=\sigma^{-1}(0)$. When $k=i$ or $j$ the evaluation after conjugation has growth at most $x^a$ or $x^b$ respectively up to the small coefficient factor. For all other $k$ the conjugate polynomial vanishes at
$(u_{\sigma i}^0,u_{\sigma j}^0)$, since $\sigma(u_i^k)=u_{\sigma i}^{\sigma k}$. Estimate by (1) and the mean value bound on a polydisc. Each $k$ occurs twice. This proves (2). Its exponent is at most $-1$ and a nonzero norm would have a denominator at most $H^{n^{O(1)}}$. Thus all the interpolation polynomials vanish at the actual pair.

## A common curve of small degree

Take the two rectangles
$$
                 (2,(n-7)/2),\qquad ((n-7)/2,2).
$$
Each interpolation space has dimension at least $3(n-5)/2-(n-2)>0$. Compute small bases. All nonzero basis polynomials must share an irreducible factor through $(Y_i,Y_j)$.

Here are details about height and uniqueness in this step. Clear denominators and factor over $E$. Normalize a chosen factor by its lexicographic leading coefficient. Multiplication by the leading coefficient of the original polynomial makes that factor integral by the multiplicativity of the Gauss norm at every finite place. At infinity substitute $(U,V)=(t^{n+1},t)$, which preserves the individual coefficients of the polynomial and of its factors. Each normalized factor has small coefficients by the one-variable root bound for the product and elementary symmetric functions in at most $(n+1)^2$ roots. Thus all factors used have small representatives. The same argument works with any fixed larger polynomial degree bound by increasing the substitution exponent.

No factor through the actual point can be univariate. Two distinct irreducible factors through it give a nonzero resultant in one variable, vanishing at that coordinate. The Sylvester determinant has polynomial size and small coefficients, contradicting the univariate bound. This argument also excludes a singular point of the irreducible factor, by taking a nonzero partial derivative. A nonsingular $E$-point of an irreducible curve over $E$ guarantees absolute irreducibility, since otherwise all conjugate geometric components through it would give a singularity. The same resultant argument gives uniqueness among small irreducible equations with the degree bounds needed in the proof.

It follows from the two rectangles that the unique factor $P_{ij}$ through the actual pair has degree one or two in each variable. Compute the gcd of the two interpolation spaces using their bases. The following observation shows why this gcd recovers the required factor without knowing the point.

For each $k\ne i,j$, apply an automorphism sending $k$ to zero to the equation at the actual pair. By (1) the image of $P_{ij}(u_i^k,u_j^k)$ is at most $H^{n^{O(1)}}x^{-1/2}$. Since this value is small in the arithmetic sense too it must be zero. At $k=i$ divide the equation by the highest power of the first variable before using the same argument. It forces vanishing of its leading coefficient at $u_j^i$. This gives the point $(\infty,u_j^i)$, and the other point follows by symmetry. The factor $P_{ij}$ itself therefore belongs to both interpolation spaces, and it divides every basis polynomial of both. Their gcd is exactly $P_{ij}$ up to scaling. This proves the claimed uniqueness and gives the algorithm. If any required factor is missing the height bound already holds.

## The restrictions on these curves

By uniqueness the equations through the point are permuted by the Galois action. If a bidegree were $(2,1)$, one of the variables would be a rational function of degree two of the other over $E$. The translations by $j-i$ and $2(j-i)$ give two further relations of the same orientation on the three-cycle. Composition gives a rational function of degree eight fixing $Y_i$. The equation is nonzero and small, impossible. This also excludes $(1,2)$.

A pair of bidegree $(1,1)$ gives an invertible fractional linear map between its two coordinates. The maps compose, and the degrees and heights for one composition are bounded as before. Thus by uniqueness these pairs together with the diagonal define an equivalence relation. Translation invariance gives cosets of a ternary subspace.

It remains to show that some pair must have a repeated root as in the theorem. Suppose all the projected points at infinity are simple roots in the finite variable. On the actual end at $i=0$, divide each equation by the highest power of $Y_0$. By (1), the derivative of its leading coefficient at $u_j^0$ has absolute value at least $H^{-n^{O(1)}}$. The terms of lower degree cost at most $H^{n^{O(1)}}/x$. Hence
$$
           Y_j=u_j^0+O(H^{n^{O(1)}}/x)\quad(j\ne0).
$$
The shared original coordinate is the sum of the $Y_j$, and the original shift has first coordinate zero. Consequently $X=xd+a+w$ with $w_0=0$, $\|w\|\le H^{n^{O(1)}}/x$.

Use the exact identity $f(td+a+w)=t q(w)+f(a+w)$ with $q$ a positive definite transverse quadratic. Every component of the original gradient at $X$ now has size at most $H^{n^{O(1)}}$. In fact in the $d$ direction the derivative is $q(w)=O(H^{n^{O(1)}}/x^2)$, and in the transverse coordinates the only growing multiplier is $x\,dq_w$. The gradient is rational with denominator at most $H^{n^{O(1)}}$. Its scalar product with $d$ is a small algebraic number, so this scalar product must vanish. Positivity gives $w=0$. But $X=xd+a$ on a rational grid implies $x$ bounded by $H^{n^{O(1)}}$, by subtracting a conjugate line with a different direction and using the height bound on the offsets. This contradiction gives the repeated root, hence a pair of bidegree $(2,2)$ and a proper equivalence subspace.

## Why the simple determinant test holds generically

For a fixed pair $i,j$, use the description by [independent entries on edges of the conjugate basis](dense-projections.md#all-quadratics-and-the-derivative-of-the-center) over the algebraic closure, valid also for unequal weights. For each $k\ne i,j$ the pair $(u_i^k,u_j^k)$ depends linearly on just the entries of the symmetric matrix incident to $k$. This map has rank two. Indeed the transverse Hessian identifies the full space of incident entries with the original transverse space. In conjugate coordinates the latter is the hyperplane of coordinate sum zero, projecting onto the two indicated slots.

For each $k$ choose two incident entries witnessing rank two. On the $n-2$ indices draw directed edges to their other ends when these ends are also among the $n-2$. The resulting undirected graph has at most twice as many edges as vertices in every induced subgraph. By deleting a vertex of degree at most four and its neighbors repeatedly it has an independent set of size at least $(n-2)/5$. Choose nine such vertices. Their two selected entries per vertex can be varied independently, without affecting any of the other eight pairs of readings. Prescribe the nine pairs to be a three by three Cartesian grid of distinct coordinates in each variable. The indicated determinant is then a product of nonzero Vandermonde determinants. Thus its nonvanishing defines a nonempty open condition. Since the original space of quadratics is rational affine space, rational choices exist and can simultaneously avoid the proper closed set from the projection obstruction.
