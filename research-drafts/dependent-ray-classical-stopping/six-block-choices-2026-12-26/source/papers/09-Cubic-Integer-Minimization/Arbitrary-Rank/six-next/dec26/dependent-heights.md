# Uniform heights from a few blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Neutral rank and equality cases](active-rank.md#the-sharp-bound) · [Changing arithmetic data](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) · [Sharp complexity](dependent-complexity.md#the-complexity-theorem)

## A local height bound independent of the number of blocks

Use the [neutral block problem](active-rank.md#the-sharp-bound), with $r\ge2$ blocks, and the nonnegative orthant. In particular all weights are positive rational and the ternary columns are nonzero and projectively distinct. Write $f=C+Q+L+c$, $d=(1,\theta_1,\theta_1^2,\ldots)$ with $\theta_i=m_i^{-1/3}$, $Q(d)=0$, and assume the transverse minimum is zero. Throughout, the multiplicative height of a rational number is the larger of the absolute numerator and denominator in lowest terms.

Let $H\ge2$ bound $r$, the heights of the individual $m_i,\lambda_i$, the coefficients of the lower terms and the absolute value of a sublevel threshold. A neighbor of $i$ is any other block occurring with $i$ in a cross term of $Q$ with nonzero coefficient.

**Theorem 1.** Fix an integer $k\ge2$ and a bound $b$. Suppose $k$ of the blocks each have at most $b$ neighbors. For every rational $\epsilon>0$ there is a computable $C_{k,b,\epsilon}$ such that on every given sublevel all points of $M^{-1}\mathbb Z^{2r+1}$ satisfy
$$
 \|X\|_\infty\ \le\
 H^{C_{k,b,\epsilon}}\,
 M^{\,2(k+1)/(k-1)+\epsilon} .                                  \tag{1}
$$
Here $M\ge1$ is integral. The bound holds for any subset of this grid with no dependence on its index. We may replace the neighbor hypothesis by requiring that the $k$ blocks and their neighbors use only a bounded ternary rank, since distinct projective labels in fixed rank are bounded in number.

In particular two such blocks give a **linear bit bound** on every integral point in the sublevel, even when the degrees of the other shifts are unbounded. This applies to arbitrarily many coupled pairs with one common product and to arbitrarily many copies of either group in the [rank equality classification](active-rank.md#the-sharp-bound). The [sampling argument below](#finding-the-blocks-by-sampling-columns) gives the same conclusion whenever the ternary rank exceeds half the number of blocks by any fixed proportion, with no degree or sparsity hypothesis on the individual shifts.

The arithmetic input is OpenAI's joint prime count through the [varying-places theorem](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places), with infinity alone. In particular, the coefficient-height term and the height control on the exceptional spaces are needed.

## The real estimate and the arithmetic projection

Normalize $y_i,z_i$ by dividing by $\theta_i,\theta_i^2$. Denote the new coordinates by $Y_i,Z_i$ and set
$$
               D=\max_i\max(|Y_i-x|,|Z_i-x|).
$$
In normalized variables the leading part is the sum of $\lambda_i N(x,Y_i,Z_i)$ with $N(x,y,z)=(x+y+z)((x-y)^2+(y-z)^2+(z-x)^2)/2$. Thus on the orthant
$$
                C\ \ge\ \tfrac12\min_i\lambda_i\,\max(x,D)D^2 .
$$
The lower terms have absolute value at most $H^{O(1)}(xD+D^2+x+D+1)$ because the pure quadratic on the direction vanishes. The exponents here and in the other real estimates are absolute and effective, by counting at most $(2r+2)^2$ coefficients and using $H^{-1}\le m_i,\lambda_i\le H$. Hence $D\le H^{O(1)}$ on the sublevel.

Let $a$ be the minimizing shift in original coordinates, $a_x=0$. With $Q_i=\partial_{y_i}Q(d)$ and $R_i=\partial_{z_i}Q(d)$, completion of the binary quadratics gives
$$
   a_{y_i}= -\frac{2\theta_i^2 Q_i+\theta_i^3 R_i}{9\lambda_i},
   \qquad
   a_{z_i}= -\frac{\theta_i^3 Q_i+2\theta_i^4 R_i}{9\lambda_i}.
                                                                    \tag{2}
$$
Each shift has size $H^{O(1)}$. Write $X=xd+a+w$, $w_x=0$. The exact expansion is $f(X)=x q(w)+f(a+w)$, where $q$ is the sum of the positive forms $3\lambda_i(u_i^2-u_i v_i+v_i^2)$ on $(u_i,v_i)=(w_{y_i}/\theta_i,w_{z_i}/\theta_i^2)$. The bound on $D$ controls the last term by $H^{O(1)}$. Thus
$$
                  \|w\|_\infty\le H^{O(1)} x^{-1/2}
                             \qquad (x\ge1).                      \tag{3}
$$
No lower bound for the nonzero values of a sum of many radicals has been used.

Keep the shared coordinate and the two entries of each selected block. Denote the restricted direction and shift by $p,u$, in dimension $n=2k+1$. By (2), these data are in a field of degree at most $3^{k(1+b)}$ and their logarithmic heights are $O_{k,b}(\log H)$. Indeed every derivative needed uses only its own block, the common coordinate and the neighbors. The number of summands and the heights of all factors are bounded accordingly.

More generally take $p=(1,p')$ with rationally independent entries and any $u=(0,u')$ in a real-embedded field of bounded degree, of logarithmic heights $O(\log H)$, in fixed dimension $n\ge4$. Let $T=X_0\ge2$ and $\|X-Tp-u\|_\infty\le B T^{-1/2}$ with $B\ge1$ and $MX$ integral. Put $e=(n-3)/2$. Then
$$
 T\le H^{C_\epsilon} M^{(n+1)/e} B^{(n-1)/e}(MB)^\epsilon .         \tag{4}
$$
The constant is computable for the fixed dimension, degree and height multiplier. To see this, take the integer vector $(MX,M)$ and the independent forms giving
$$
           MT,\qquad M,\qquad M(X_i-p_iT-u_i) \quad(i>0).
$$
The matrix has determinant of modulus one. The product is at most $M^{n+1}B^{n-1}T^{-e}$. After dividing by the gcd the upper bound persists, and the ordinary size is at most $H^{O(1)}MBT$. The [real-place estimate](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) gives a product lower bound $H^{-C_\eta}(MBT)^{-\eta}$ outside the proper rational exceptions for every positive rational $\eta$. Solving with $\eta$ sufficiently small gives (4).

Each exceptional space has a nonzero integral normal $(v,j)$ with coefficients bounded by a power of $H$, by the Plücker height bound and pivot minors. An equation with $v=0$ is impossible. Independence gives $v\cdot p\ne0$, whose absolute value is at least $H^{-O(1)}$ by the fixed degree and the height inequality. Thus $T\le H^{O(1)}(1+B T^{-1/2})$, sufficient for (4). This proves (4) uniformly. Taking $B$ as in (3) proves (1) since all remaining coordinates are bounded in terms of $x,D$.

## Finding the blocks by sampling columns

**Lemma 2.** Fix $0<\delta<1/2$. Suppose the ternary rank of all $r$ columns is at least $(1/2+\delta)r$. For $Q(d)=0$, at least $\delta r$ blocks have at most $b(\delta)$ neighbors. More generally the same holds within any union of components of the relation hypergraph below if that union has this rank proportion. Thus any fixed $k\le r$ in Theorem 1 is available with a bound depending only on $k,\delta$, using also the trivial bound $r-1$ if $\delta r<k$.

**Proof.** Use one vertex for every block, including those with no cross terms. As in [the active support construction](active-rank.md#the-support-with-three-term-relations-allowed), every active pair is covered by a ternary relation on three or four different vertices. When its sum is a signed column, use that column as reference. Otherwise compare with another active representation, which exists by $Q(d)=0$. Two representations sharing a block have opposite signs there, giving a three-term relation. Keep just the different supports of these relations. Each fixed triple of vertices belongs to at most five supports. Besides the triple itself, there are at most four possible signed sums up to overall sign, each permitting at most one fourth projective column.

Take $\rho=\delta/2$ and an integer $m$ such that $(1-\rho^3)^m\le\rho$. Say a vertex is large if it occurs in more than $30m^2$ supports. For any large $i$ there are $m$ supports with common intersection either $\{i\}$ or $\{i,j\}$, pairwise disjoint outside that intersection. Indeed greedily select disjoint sets after removing $i$. If this stops before $m$, their union has fewer than $3m$ vertices and meets every set. One $j$ therefore lies with $i$ in more than $10m$ supports. Remove both. Each remaining vertex occurs in at most five of the resulting sets of size one or two, so selecting one deletes at most ten, giving the required $m$ choices.

Independently sample each column with probability $\rho$ and quotient by the span of the sample. For each large vertex the probability that none of its $m$ disjoint remainders lies entirely in the sample is at most $\rho$. Outside this failure its column in the quotient is zero or proportional to another nonzero column, by the relation for a successful remainder. Let $l$ count vertices which are not large, $Z$ the sample size and $F$ the number of failures. Among the nonzero images, at most $l+F$ belong to projective classes represented just once. Hence the original rank is at most
$$
                   Z+\frac{r-Z+l+F}{2}.
$$
Taking expectations gives rank at most $r/2+\rho r+l/2$, so $l\ge\delta r$. Each of these $l$ blocks has at most $90m^2$ neighbors. The proof works unchanged on the stated unions. $\square$

The proportion $1/2$ is the limit for this conclusion using only the rank and $Q(d)=0$. With $s$ pairs $p_i,h-p_i$ of rank $s+1$, take all differences of representations
$$
                       p_i-p_j=(h-p_j)-(h-p_i)
                       \qquad(i\ne j)
$$
as quadratic relations, scaling by rational coefficients to cancel at $d$. Each product occurs in its indicated signed comparison only, so every block has at least $s-1$ neighbors. This example concerns the sampling lemma. It makes no claim of neutral minimum. For a single common occupied product at any rank the actual neighbor count is one.

## The precise scale for the common product

Take $s\ge3$ pairs $p_i,h-p_i$ with $h,p_1,\dots,p_s$ independent. Suppose the only occupied cross degrees are $h,-h$, and every pair is touched, with arbitrary positive rational block weights. Set $n=4s+1$, $e=(n-3)/2$. Use (2) as the shift. For the remaining statements $s$ is fixed. Write $p$ for the full direction and $u$ for the shift in the original coordinates.

**Theorem 3.** For every rational $\eta>0$, the largest $T=X_0\ge2$ in
$$
 X\in m^{-1}\mathbb Z^n,\qquad M\le m\le2M,\qquad
                   \|X-Tp-u\|_\infty\le B T^{-1/2}
$$
is at most $H^{C_\eta} S (MB)^\eta$, with
$$
                S=M^{(n+1)/e}B^{(n-1)/e},\qquad B\ge1.
$$
For $MB\ge H^{C'_\eta}$ a point exists with $T\asymp S(MB)^{-\eta}$, in any prescribed nonempty open patch of the normalized transverse errors inside the unit box, for all sufficiently small fixed $\eta>0$. One can require that $m$ be the least denominator. All bounds are effective and uniform in the inputs of height at most $H$, with constants allowed to depend on a supplied rational inner box for the patch. In particular for six blocks the powers are **$14/5$ and $12/5$**. For $M\ge H^{C'_\eta}$ the exponent $14/5$ holds up to $\eta$ also for the largest height on any fixed rational sublevel strictly above contact, including in the orthant. In this last statement $H$ bounds the height of the threshold too.

### Why the rational projection cannot shorten this scale

The upper bound is (4). We check the exact obstruction in the [variable-grid theorem](grid.md#1-the-scale-in-every-dimension). Let $K_0=\mathbb Q(g)$, $0\ne g\in K_h$, and let $K$ be the compositum of all block fields. Up to rational translations the four slots of a pair, in two groups, have direction labels
$$
                     \{p_i,-(h-p_i)\},\qquad
                     \{h-p_i,-p_i\}.
$$
Within each group the two radicals span two distinct lines in the same coset of the degree subgroup generated by $h$. The shift divided by its own directional entry belongs to $K_0$ by (3) of the [rank calculation](active-rank.md#the-support-with-three-term-relations-allowed).

Let $W_\alpha=\{z\in\mathbb Q^n:z\cdot(u-\alpha p)\in\mathbb Q\}$. If $\dim W_\alpha>4$, then for each pair there is a nonzero row in this space avoiding its four slots. The quotient expressing $\alpha$ from that row lies in the field generated by $g$ and all the other pairs. The intersections of these fields are exactly $K_0$ by the radical basis. Hence $\alpha\in K_0$.

In pair $i$ let the evaluations of its two signed terms be $A_i g,D_i g^2$ with $A_i,D_i$ rational, at least one nonzero. Write $c_p,c_q$ for the two positive inverse weights $1/(9\lambda)$ and $b_p,b_q$ for the rational common-coordinate translations. In the first group the two shift ratios after the rational translations are
$$
 -b_p-c_p(2A_i g+D_i g^2),\qquad
 -b_q-c_q(A_i g+2D_i g^2).
$$
The second group exchanges $p,q$. Equality in both groups would require $2c_p=c_q$ and $2c_q=c_p$ if $A_i\ne0$, or the reversed requirements if $D_i\ne0$. Thus at least one group has unequal ratios. For $\alpha\in K_0$ this gives a nonzero column of $u-\alpha p$ modulo $\mathbb Q$ in a nonzero coset of the $h$ subgroup. The cosets used for different pairs are distinct. We obtain
$$
            \dim W_\alpha \le n-s=3s+1,\qquad
                      4(3s+1)<3(n+1).
$$
The same bound is automatic when the dimension is at most four. By the [comparison of exponents](grid.md#4-the-cubic-threshold-at-seven-coordinates) no projection improves $S$.

### Uniformity of the lower bound

We give the height bookkeeping for applying the [dual lattice and counting proof](grid.md#2-why-just-one-projection-suffices), whose constants there are for a fixed direction and shift. In fixed dimension and bounded field degree, an invertible matrix of logarithmic coefficient heights $O(\log H)$ has the following property. For a nonzero integral vector of norm at most $U^A$ with $U\ge H$, restrict the rows to a rational space containing the vector, selecting independent rows greedily in any given order until the dimension of the space is reached. One can take this space to have Plücker height $H^{O(1)}$ and the product of the selected evaluations to be at least
$$
                        H^{-C_\epsilon}U^{-\epsilon}.             \tag{5}
$$
Indeed start on the full space and apply the real-place theorem as for (4), using the determinant lower bound from its height and clearing the gcd. On any proper exceptional subspace parametrize by pivot coordinates of the original vector. These are integral and the graph has rational coefficients of height $H^{O(1)}$ by the Plücker ratios. Re-select independent rows on this space, so their square matrix is invertible with the same form of height bound. Pulling back a further rational exception costs another bounded power by minors. Repeat in decreasing dimension. Dimension one follows directly from the nonzero coefficient height bound. This proves (5) with constants depending on the fixed bounds, $A$ and $\epsilon$.

Take $U=MB$, $U^\eta\le L\le S U^{-\eta}$, and write $H_1=ML$, $E=MBL^{-1/2}$. On a nonzero integral vector $(z,j)$ the dual coordinates are
$$
                     M(j+z\cdot u),\quad H_1(z\cdot p),
                          \quad (E z_i)_{i>0}.                   \tag{6}
$$
If their norm is at most $U$, the ordinary vector has norm at most $U^{O(1)}$ by inversion. For $z\ne0$ apply (5), choosing $z\cdot p$ first, then $j+z\cdot u$ if independent, then the other rows. The first does not vanish identically on the rational space. In dimension $a$ the scale product if both are retained is $H_1 M E^{a-2}\ge\min(H_1M,U^{\eta e})$. Otherwise the space projects inside a $W_\alpha$ of dimension at least $a$. The scale product is $H_1 E^{a-1}=M^a B^{a-1} L^{-(a-3)/2}$. For $a\le3$ it is at least $U^\eta$ for small $\eta$. For $a>3$, at $L=S$ its $M,B$ exponents are nonnegative by $4a\le3(n+1)$ and $a\le n$. The actual product thus saves a fixed power of $U$. Take $\epsilon$ in (5) sufficiently small and then $U\ge H^{C'_\eta}$. This gives a minimum $\gg\min(M,U^c)$ for some $c>0$, the $M$ allowing $z=0$. For $M\le U^{\eta e/4}$ the dual with $m$ fixed omits the $M$ coordinate and the shift. Its scale products are at least $\min(H_1,U^{3\eta e/4})$, giving a power bound by the same argument.

The [transference and primitive counting step](grid.md#3-prescribing-the-patch-and-retaining-the-exact-denominator) now applies uniformly. Its only lattice inputs are these two dual bounds and an inverse first minimum at most $U^{O(1)}$, which follows from (6) and the primal matrix bounds. In particular with $L=S U^{-\eta}$ it gives
$$
   B^{n-1} L^{-e}
   \left(\operatorname{vol}(\Omega)\sum_{M\le m\le2M} J_n(m)
              +O(M^{n+1}U^{-c'})\right)
$$
for the scaled box $\Omega$ of that theorem, where $J_n(m)=m^n\prod_{\ell\mid m,\ \ell\ \mathrm{prime}}(1-\ell^{-n})$, with uniform $c'>0$. A small box around $(1,z)$ places the actual normalized errors in the chosen open patch. This proves the assertion on the tube.

For the sublevel take $B=1$. By fixed degree and height the positive excess $l-f(u)$ is at least $H^{-O(1)}$ when $l$ is a rational threshold strictly above contact. In the last count a box of side $H^{-C}$ around $(1,0)$, for a sufficiently large fixed $C$, still gives a positive main term dominating the error when $M\ge H^{C'_\eta}$ after enlarging the latter exponent. On this box $Tq(w)$ is at most half the excess and $f(u+w)-f(u)$ is smaller still. Positivity of the coordinates follows from $p_i\ge H^{-O(1)}$. This proves the lower bound. For the upper bound use (3) and (4) with tolerance smaller than $\eta$ and absorb the power of $H$ by the same scale separation.
