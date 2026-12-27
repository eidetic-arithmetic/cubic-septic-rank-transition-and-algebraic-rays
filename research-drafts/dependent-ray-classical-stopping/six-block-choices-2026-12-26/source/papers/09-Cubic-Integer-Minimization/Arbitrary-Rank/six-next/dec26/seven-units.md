# Seven independent tests from units have exponent one half

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The exponent of one test](unit-rows.md#2-the-sharp-exponent-for-the-fixed-triangle) · [The seven desired tests](rows.md#4-seven-tests-for-a-shifted-triangle)

Fix the directions and shifts
$$
       p=(1,a,a^2,b,b^2,ab),\qquad a=\sqrt[3]2,\quad b=\sqrt[3]3,
       \qquad u_i/p_i=(0,-5,-4,-1,-2,-3)_i/6.
$$
Use rows $(r,k)\in\mathbb Z^6\times\mathbb Z$. The first six independent tests can each reach $|r\cdot p|\ll H^{-1}$ with bounded shift error and coefficients $O(H)$ by taking traces of units. For seven tests the best exponent drops to $1/2$.

**Theorem 1.** For every $H\ge2$ seven independent integer rows satisfy
$$
      \|r\|+|k|\ll H,\qquad
              |r\cdot p|+|r\cdot u-k|\ll H^{-1/2} .             \tag{1}
$$
Each row is a bounded sum of fixed algebraic vectors multiplied by units of a fixed field. Conversely, let a row with $r_5\ne0$ satisfy
$$
       \|r\|\ll H,\qquad |r\cdot p|\ll H^{-1/2-\nu},
                       \qquad |r\cdot u-k|\ll1
$$
for a fixed rational $\nu>0$. In every bounded-length representation of the row over a fixed number field as in [Theorem 1 on unit rows](unit-rows.md#1-the-exponent-for-a-weighted-system),
$$
                 1+W+\Lambda\gg_\nu\log H .                    \tag{2}
$$
Here $W$ is the maximum logarithmic height of the coefficient vectors, including one, and $\Lambda$ is the log product of the norms of the distinct finite primes used by the multipliers. The implied constant also depends on the field, length bound and size constants. In particular (2) applies to at least one row in any family of seven independent tests beating the exponent in (1) on the first reading, even with the second requirement relaxed to bounded error. For fixed coefficients and primes the impossibility follows classically from Schmidt's theorem in its number-field form. The numerical version of (2) uses Alpöge, Anonymous and Claude via the cited theorem.

## 1. From one vector to the successive ranks

In the notation of [the weighted theorem](unit-rows.md#1-the-exponent-for-a-weighted-system) put
$$
    g(v)=\frac1{[K:\mathbb Q]}\sum_\sigma w(\sigma v).
$$
For each value $t$ let $V_t$ be the rational span of the traces $\operatorname{Tr}(cv)$ for all $c\in K$ and all $v$ with $g(v)\le t$. These spaces are computable by the same finite set of linear tests. Indeed each nonempty weight pattern is an open subset of a linear space obtained by removing finitely many proper subspaces. It spans that linear space. For the traces, use a rational basis of $K$.

The optimal exponent of the maximum weighted norm of $j$ independent rows is
$$
                 \gamma_j=\min\{t:\dim V_t\ge j\}.
$$
For the upper bound choose finitely many vectors of weight average at most $\gamma_j$ whose traces suffice. For each vector the [balanced unit construction](unit-rows.md#one-unit-attains-the-bound) offers all the traces with multipliers $b_i t_H$, using an integral basis $b_i$ and one unit $t_H$. Multiplication by that unit preserves the rational span of the multipliers. We thus obtain the required rank with weighted norms $O(H^{\gamma_j})$. For the lower bound use as ignored subspace the span at values strictly below $\gamma_j$. Every vector with smaller average lies in its scalar extension, by the nondegenerate trace pairing against rational annihilators. At least one of the $j$ independent rows is outside this subspace, so the cited estimate (2) for one vector applies with exponent at least $\gamma_j$.

## 2. A mixed coefficient cannot disappear often enough

As in the [single-row computation](unit-rows.md#2-the-sharp-exponent-for-the-fixed-triangle), after absorbing $p_i$ in the coefficients, the two equations on each conjugate mark are given by
$$
     L=(1,z,z^2,w,w^2,zw,0),\qquad
     U=(0,-5z,-4z^2,-w,-2w^2,-3zw,-6),
                 \qquad z^3=w^3=1.
$$
For a nonconstant coefficient vector let $P$ now **count** marks with nonzero $L$ and $Z$ count marks killing both rows, out of nine. The previous computation gives $P\ge3$ and $Z\le3$.

**Lemma 2.** If the coefficient on $zw$ is nonzero, then $P\ge 2Z$. Equality is attained at $(P,Z)=(6,3)$.

It suffices to rule out $P\le3$ with $Z\ge2$ and $P\le5$ with $Z\ge3$. Thus impose the first equation on a set $I$ of six or four marks and the second on $J\subset I$ of two or three marks, respectively. Call a configuration an edge case if in one coordinate $I$ takes exactly two values and $J$ takes only one.

The [integer certificate](check_seven_units.py) computes the ranks after sending a primitive cube root of unity to $7$ modulo $19$. Among $1260$ and $504$ configurations respectively, each list has $36$ edge cases. In each list the rank is seven outside the edge cases and six on them. This gives lower bounds on the ranks over the cyclotomic field. In an edge case, say with first coordinate values $z_1,z_2$, use the leading polynomial $(z-z_1)(z-z_2)$, and choose the final coefficient to cancel $U$ at the common first coordinate of $J$. This gives a nonzero kernel vector with zero mixed coefficient. It spans the kernel by the rank bound. The other coordinate works identically. This proves the inequality.

On the three marks $(1,1),(1,\omega),(\omega,1)$ impose both equations. The six columns remaining after deleting the mixed column have rank six over the same residue field. Thus over the cyclotomic field we can set the mixed coefficient to one and solve. Now $Z\ge3$ and $P\le6$, proving equality.

## 3. Attainment and obstruction

Use weights $\alpha,\beta,-1$ on the first, second and remaining five readings as in [Proposition 2](unit-rows.md#2-the-sharp-exponent-for-the-fixed-triangle). With $\alpha=1/2+\nu$ and $\beta=0$, every vector with nonzero mixed coefficient has
$$
           g(v)=((1/2+\nu)P-Z)/9\ge\nu/3.
$$
Ignoring the rational hyperplane $r_5=0$ now gives (2). For $\alpha=\beta=1/2$, the vector attaining equality in Lemma 2 has $g(v)=0$. Its traces supply a row outside the hyperplane, by §1.

For the remaining six rows use the affine examples
$$
 h+x/a+z'/a^2+(5\omega+4\omega^2)/6,
       \qquad h+y/b+v'/b^2+(\omega+2\omega^2)/6
$$
on actual entries $(h,x,z',y,v',w')$, with the constants interpreted as $-k$. Each has $P=Z=3$, so $g(v)=0$ both for $\alpha=\beta=1/2$ and for $\alpha=1,\beta=0$. In each example the four nonzero coefficients are rationally independent, since the first three are independent real numbers and the last is nonreal. The traces therefore span the whole corresponding four-dimensional coordinate space. Together these two spaces span $r_5=0$. The balanced traces give all the stated attainments. $\square$

Thus using independently synchronized powers of any fixed units leaves a polynomial gap in the seven-test method. The [Hermite–Padé families](rows.md#4-seven-tests-for-a-shifted-triangle) allow large sums and varying prime products. The present theorem places no upper bound on the exponent from those operations.
