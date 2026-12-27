# Equations of small height on a translated matrix ray

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition

[The saturated example](../dec26/Equal-Division.tex#L68-L99) · [Why all quadratics can fail](../dec26/quadratic-tube.md#the-degree-two-obstruction) · [Finite checks](check_minor_equations.py)

A square minor of any size grows at most linearly along a line of rank-one direction. One can multiply many such minors, erase the few dangerous terms in the Taylor expansion, and still prescribe distinct leading monomials. We use this to control the **dimension** of the common zero set. The construction takes arbitrary translations in the indicated field. It gives equations before knowing any of the large points, even before imposing rationality on the points.

## A common locus of linear dimension

Let $U,V$ be $p$ by $q$ matrices in a number field $K\subset\mathbb R$ of degree $D$, with $\operatorname{rank} U\le j$, $1\le j\le\min(p,q)$. Let $H\ge1$ be an integer. A common positive integer $Q\le 2^H$ clears their entries to algebraic integers of absolute value at most $2^H$ in every embedding. Put
$$
 s=j(p+q),\qquad d=32(s+\lceil\log_2 D\rceil),\qquad
 L=2^{16d(H+\lceil\log_2(d+1)\rceil)}.
$$

**Theorem 1.** There is an effective finite family of integral polynomials in the $pq$ entries of a matrix, of degrees at most $d$ and coefficient norms at most $L^3$, with both properties below.

* Their common zero set over $\mathbb C$ has dimension less than $d$.
* For each polynomial $P$ in the family and every $x\ge1$,
$$
 \left|P(xU+V+W)\right|\le L^3 x^{-1/2}
            \qquad(\|W\|_\infty\le 2^H x^{-1/2}).                \tag{1}
$$
Here and below the matrix norm is the maximum entry norm. In particular **every integral matrix in this tube with $x>L^6$ belongs to this one locus**. Rational grids are included by applying the result to the matrix multiplied by a grid denominator and increasing $H$ accordingly.

At most $2^{p+q}(d+1)^{p^2+q^2}$ polynomials are needed. The assertion when $d>pq$ uses the empty family. The coefficient and threshold bit bounds involve $\log D$. There is no polynomial runtime assertion for constructing these equations. The use of one clearing integer and a bound at all embeddings is explicit.

### Independent cells on a variety

A Ferrers set of cells is closed under decreasing either index. We need the following form of a change of coordinates.

**Lemma 2.** If a complex irreducible subvariety of the matrix space has dimension at least $d$, there are matrices $A$ of size $p$ and $B$ of size $q$, with entries in $\{0,\ldots,d\}$, such that on this variety the entries of $AXB$ on some Ferrers set of size $d$ are algebraically independent. Invertibility of the two changes is unnecessary.

**Proof.** Take a $d$-plane $T$ in the tangent space at a smooth point. Give the cells distinct integer weights strictly decreasing in row-major order, of the form $a_i+b_k$, with both sequences decreasing. For example take $a_i=-qi$, $b_k=-k$. Consider the Plücker coordinates of $ATB$ as $A,B$ range over invertible complex matrices. Among the index sets on which the coordinate is not identically zero choose one, $S$, of greatest sum of weights.

At a generic change of coordinates all the coordinates that are not identically zero are simultaneously nonzero. The greatest weight basis of this linear matroid is unique. Indeed greedy selection maximizes the size in every initial segment, and the successive weights strictly decrease. Scaling the rows by $t^{a_i}$ and columns by $t^{b_k}$ and taking $t\to\infty$ therefore gives the coordinate plane on $S$ in the Grassmannian. Every Plücker coordinate of strictly larger weight vanishes also after any fixed invertible row and column changes on this limit, since it vanishes before passage to the limit.

If $(i,k)\in S$ but $(i-1,k)\notin S$ for $i>1$, adding row $i$ into row $i-1$ on this plane gives a nonzero coordinate replacing just $(i,k)$ by $(i-1,k)$. This has greater weight. The same applies to columns. Thus $S$ is Ferrers. Its coordinate on the original family is a nonzero polynomial in the entries of $A,B$, of degree at most $d$ in each entry, by the determinant of a projected basis. The integer grid in the statement suffices by univariate interpolation in succession. Full differential rank there makes the projected coordinates algebraically independent, by the submersion theorem at the chosen point. $\square$

### Many products with few powers of the large variable

Fix $A,B$ in this grid and a Ferrers set $S$ of $d$ cells. First treat $Z=(Z_{ik})_{(i,k)\in S}$ as independent variables. For each subset $J\subset S$ form a polynomial $P_J$ as follows. Partition $J$ by the difference $i-k$. On each nonempty part take the minor with those row and column indices, in increasing order. Multiply the minors, taking the empty product to be one.

Each minor lies wholly in $S$, since its last diagonal cell dominates every entry in it. With the row-major lexicographic order its leading term is its diagonal. The $2^d$ products are independent because the leading monomials are exactly the squarefree monomials indexed by $J$. There are at most $p+q-1$ factors in each.

Substitute $Z=(A(xU+V)B)|_S+E$ with an independent vector of errors $E$ on $S$. Every minor has degree at most $j$ in $x$ by multilinearity in columns, including in the presence of these errors. Thus powers of $x$ in a product are at most $s$. We seek one nonzero integral combination whose coefficients at
$$
                       x^a E^\nu,\qquad 0\le a\le s,\quad
                       |\nu|\le 2s                                  \tag{2}
$$
all vanish. It suffices to have this combination in the independent variables $Z$, even if its pullback for some of the changes is identically zero.

### Pay for the field by counting the equations

Write $m=2^d$, $R=(s+1)\binom{d+2s}{2s}$. Then
$$
                    8DR<m .                                         \tag{3}
$$
Indeed $D,s+1\le2^{d/32}$ and
$\binom{d+2s}{2s}\le (17e)^{d/16}<2^{6d/16}$, by $2s\le d/16$ and the elementary binomial bound. Here $e$ is the base of the natural logarithm.

The coefficients in (2) for each $P_J$, multiplied by $Q^d$, are algebraic integers of absolute value at most $L$ at all embeddings. For details, each entry after clearing one $Q$ has sum of absolute coefficient values at most $3 d^4 2^H$, using $p,q\le d$ and the grid bound. The product of the factorials of the minor sizes is at most $d^d$. Use $Q$ for each unused degree. The same $L$ bounds the coefficient sum for the pullback $P_J((AXB)|_S)$, and for the expansion in $x$ and the entries of $W$ after substituting $X=xU+V+2^H W$ in that pullback, without clearing. In the last case the bound per entry before multiplying minors is again $3d^4 2^H$.

Give each $P_J$ a multiplier in $\{0,\ldots,L\}$. For a single cleared output coefficient in (2) there are at most $(1+8mL^2)^{2D}$ possible values. Indeed place its embeddings in complex squares of side $1/3$. Distinct algebraic integers must be separated by at least one in some embedding by the norm. All outputs have modulus at most $mL^2$. For the $R$ outputs together the count is at most $L^{8DR}$, smaller than $(L+1)^m$ by (3). Subtract two choices with the same outputs. The resulting polynomial is nonzero in $Z$, with multipliers of modulus at most $L$. This construction is effective by finite search with exact number-field operations.

### Conclusion of the proof

Take one such polynomial for every shape and change of coordinates, pulled back to the original matrix. There are at most $\binom{p+q}p$ shapes, by their boundary paths. The absolute coefficient sums of a pullback and of its expansion at $xU+V+2^H W$ are at most $mL^2\le L^3$. The substitution $E=(A(2^HW)B)|_S$ is linear homogeneous in the errors, so all surviving terms have error degree at least $2s+1$ and $x$-degree at most $s$. On taking $\|W\|_\infty\le x^{-1/2}$ this gives (1). Integrality gives exact vanishing past the claimed bound. A component of dimension at least $d$ would give independent entries by Lemma 2, contradicting the nonzero polynomial constructed in just those entries. This proves Theorem 1. $\square$

## Arbitrary scales and frames in the saturated rectangle

See [the sharp cell threshold](cell-threshold.md#the-threshold-is-one-cell-per-vertex) for smaller measured rectangles with degree sublinear in the number of row radicals.

Use the [array with equal division](../dec26/late-stars.md#the-count), $N$ vertices and $2N-1$ positions. Fix the objective and the rational grid denominator $M$. Restrict to the nonnegative orthant throughout, including for the optimizer assertion. Include a supplied sublevel threshold in the binary input length $b$. The following holds at every choice of the ordered scales and rational orthogonal frame, including the [generic obstruction to quadratics](../dec26/quadratic-tube.md#the-degree-two-obstruction).

**Corollary 3.** There is a rational algebraic set of dimension $O(N)$, defined by integral polynomials of degrees $O(N)$ and polynomial bit size **per coefficient**, containing all the orthant sublevel points of that grid beyond a polynomial coordinate bit threshold. Both the set and the threshold are effective. They are uniform over rational subpolyhedra of the orthant and lattice restrictions in this grid. For optimizers use the [small feasible incumbent](../dec26/dependent-complexity.md#from-a-local-height-to-the-optimizer) and include the constraints in $b$.

In fact the equations can all ignore $x$. Apply Theorem 1 separately to $MY$ and $MZ$. In the [tube calculation](../dec26/late-stars.md#relations-with-short-coefficients) their directions are the rank-one matrices
$$
              (M E_i F_k)_{ik},\qquad (M E_i^2 F_k^2)_{ik}.
$$
The shifts use the same $N$ row and $2N-1$ position radicals. One can use $D\le 3^{3N-1}$ and polynomial $H$. To see the size assertion, each radical satisfies $E_i^3=1/\pi_i$ or $F_k^3=1/\rho_k$, and multiplication by the corresponding prime clears it to an algebraic integer. Inverses are integral. The formulas for the shifts in [the radical basis](../dec26/quadratic-tube.md#marking-the-radicals) use polynomially many rational sums and bounded-length products of these factors with explicit rational coefficients. The translations are recovered by division by squared norms in the given frame, or from the expanded objective as in [the equal division proof](../dec26/Equal-Division.tex#L128-L140). Products of the denominators used in the sums have polynomial bits, and the triangle inequality applies at every embedding. The [real sublevel estimate](../dec26/dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) gives the required error and bounds all other coordinates for small $x$. Taking a product of the two loci and a free $x$-coordinate proves the corollary. $\square$

Even a **single** measured square of side $\lceil 16\sqrt N\rceil$ inside $Y$ suffices for a nonconstant equation once $N$ is sufficiently large. Indeed on that square $s=O(\sqrt N)$ and $d\le(96\log_2 3+o(1))N<256N$. The same holds on any such square of $Z$. The field for the coefficients of these equations is just $\mathbb Q$.

The dimension conclusion is about equations that decay on the whole real tube, with coefficients of controlled size. The [short list of actual grid points](../dec26/late-list.md#the-list-theorem) alone need not give equations of this kind. Conversely, our equations contain the exact affine line and its conjugates. Their existence does not decide how far out a rational point can occur. A useful next test is to determine which other directions or singular branches they permit at infinity.
