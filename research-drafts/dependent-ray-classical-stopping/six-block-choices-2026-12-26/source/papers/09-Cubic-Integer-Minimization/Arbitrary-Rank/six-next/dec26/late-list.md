# A polynomial list of late points across all grids

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [Real tube](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) · [Variable ranks](signed-class-cost.md) · [Computational consequences](late-complexity.md) · [Checks](check_late_list.py)

## The list theorem

Fix a [neutral pure cubic block objective](active-rank.md#the-sharp-bound) $f$ with $r\ge2$ blocks, allowing every dependence among the nonzero projectively distinct ternary columns. The weights are positive rational. Use $x$ for the common coordinate, $n=2r+1$ and $d=(1,\theta_1,\theta_1^2,\ldots,\theta_r,\theta_r^2)$ with $\theta_i=m_i^{-1/3}$. In particular $Q(d)=0$ and the minimum transverse linear coefficient is zero. Let $B\ge2$ be an integer bounding the explicit binary length of the objective data. Consider the **one set**
$$
 \mathcal P_B=\{P\in\mathbb Q_{\ge0}^n:f(P)\le2^B,\quad
                 \operatorname{den}(P_i)\le2^B\ \text{for each }i\}.
$$
The denominators may vary independently and from point to point. There is no specified lattice or polyhedron. Write $s$ for the ternary rank, $t$ for the [comparison rank](signed-classes.md#comparing-signed-representations), and $u=\min(s,r/t)$.

**Theorem 1.** There are effective absolute constants $C_0,C$ with the following properties.

* Points with $x<2^{C_0 B}$ have $O(B)$ bits per coordinate.
* For every real $T\ge2^{C_0 B}$ there is **at most one point** of $\mathcal P_B$ with $T\le x\le T^{3/2}$.
* The whole remaining list, with $x\ge2^{C_0 B}$, has at most $(2+u)^C$ points. It can be computed, with the actual rational coordinates, in deterministic bit time
  $$
                   B^{O(1)}\exp\!\big((2+u)^C\big).                 \tag{1}
  $$

The same conclusions hold with any fixed exponent $A>1$ in place of $3/2$, allowing constants depending on $A$. The variable-rank cost enters in finding a **last band**. Inside each band the uniqueness proof does not use any degree estimate for the shift. For $3/2$ even the search dimension is six.

## Subtraction before the arithmetic estimate

By the [real estimate (2)–(3)](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection), with $a$ the minimizing displacement in original coordinates, for some absolute integer $c$ we have
$$
        \|P-xd\|_\infty\le 2^{cB},\qquad
        \|P-xd-a\|_\infty\le 2^{cB}x^{-1/2}\quad(x\ge1).           \tag{2}
$$
The former estimate and the direction bounds prove the short assertion. Keep $x$ and both entries of each of any two blocks. On this projection, write $p$ for the five direction entries. They are rationally independent and lie in a field of degree nine. Their logarithmic heights are $O(B)$.

We prove a stronger separation statement. Two rational five-tuples in the band, with denominators at most $2^{5B}$ individually and within $2^{(c+4)B}T^{-1/2}$ of the same translated line at their respective first coordinates, must coincide. The translation can be **arbitrary real** with first coordinate zero.

Indeed subtract them and multiply by the product of the ten denominators to obtain an integer vector $Z$. The translation cancels. With coordinate indices starting at zero,
$$
 |Z_0|\le2^{50B}T^{3/2},\qquad
 |Z_j-p_j Z_0|\le 2^{O(B)}T^{-1/2}\quad(1\le j\le4).
$$
Suppose $Z\ne0$. The product of the five displayed linear forms in absolute value is at most $2^{O(B)}T^{-1/2}$ and $\|Z\|\le2^{O(B)}T^{3/2}$. Off the rational exceptional spaces, the [one real place case](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) with tolerance $1/6$ gives the lower bound $2^{-O(B)}T^{-1/4}$. The matrix has determinant one. Dividing by the gcd only decreases the upper bound and the height, so primitivity poses no issue. We use here the theorem deduced there from OpenAI's joint prime count.

On a rational exception there is a nonzero integral normal $b$ of size $2^{O(B)}$ killing $Z$. Then $|b\cdot p|\ge2^{-O(B)}$ by independence, bounded degree and the height bound. Hence
$$
               |Z_0|\le2^{O(B)}T^{-1/2}.
$$
For $C_0$ sufficiently large this first forces $Z_0=0$ and then $Z=0$. The two cases prove the separation statement. For actual points of $\mathcal P_B$ with the same projection, the remaining coordinates agree too. Their pairwise differences are at most $2^{1+cB}T^{-1/2}$ and two distinct rationals of allowed denominators differ by at least $2^{-2B}$.

For exponent $A$ choose a fixed integer $k>A$, keeping $k$ blocks. The product exponent is now $A-k<0$, and one can use any positive tolerance less than $(k-A)/A$ and at most $1/2$. All fixed denominator multipliers can be enlarged. If $r<k$ the [bounded-neighbor theorem](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) excludes the whole late range after increasing $C_0$. Indeed the product of all coordinate denominators has $O_A(B)$ bits then.

## The number of bands

The [cost proof for signed classes](signed-class-cost.md#keeping-track-of-the-coefficients) gives
$$
             \log_2 \max(2,x)\le W=B\exp\!\big((2+u)^{C_1}\big)     \tag{3}
$$
with an absolute effective $C_1$. To see explicitly why a common grid is unnecessary, that proof uses either two blocks over the field of degree $3^s$ or $O(r/t)$ blocks selected from two classes. In either case clear just the denominators of the selected coordinates and the first coordinate, using $O((1+u)B)$ bits when using the better alternative. This replaces the grid factor in that proof without changing (3). The bound comes from the [single-exponential arithmetic theorem](../../complexity-next/arithmetic/sharp.md#1-the-estimate) using the results of Alpöge, Anonymous and Claude.

Round $C_0$ up to an integer. Start at $m=C_0 B$ and replace $m$ by $m'=\lfloor 3m/2\rfloor$, using closed bands $[2^m,2^{m'}]$ and suppressing duplicate endpoints. The number required through (3) is $O(1+\log(W/B))$, as claimed. Use a computable integer majorant such as $B\,2^{(2+\lceil u\rceil)^{C_2}}$ for $W$. The ranks can be read from the columns. If just the radicands are given, make a gcd-free basis of their numerators and denominators. Repeatedly split two distinct overlapping factors at their gcd, recording multiplicities and identifying equal factors. The sum of logs of the distinct factors falls by at least $\log 2$ at each step. Drop perfect cubes. The remaining pairwise coprime noncubes give independent cube classes by valuations. Both ranks then follow by ternary linear algebra, using the actual occupied pairs for the comparisons.

## Recovering the point without fixing its denominator

In a band take rational approximations $\widehat d_i,\widehat a_i$ to the entries of $d,a$ with errors at most $2^{-4m}$. This costs polynomial time in $B+m$ by integer cube root approximation and [the explicit sums for the displacement](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection). Each expression uses polynomially many sums of products of bounded length, with magnitudes and reciprocal rational divisors at most $2^{O(B)}$. Thus $4m+O(B)$ fractional bits before multiplication suffice, increasing the absolute constant for the sums.

For the two selected blocks solve just the following rational linear inequalities in **six integers** by the [fixed-dimensional integer programming theorem of Lenstra](https://doi.org/10.1287/moor.8.4.538). Write $i=1,\ldots,4$ for their slots. Put $R_m=2^{cB+1-\lfloor m/2\rfloor}$.
$$
 \begin{gathered}
     1\le q\le 2^{5B},\qquad 2^m q\le h\le 2^{m'}q,\\
        |v_i-\widehat d_i h-\widehat a_i q|\le R_m q
                                      \qquad(1\le i\le4).
 \end{gathered}                                                     \tag{4}
$$
Any actual point supplies a solution by clearing the five denominators. In fact the rounding cost after division by $q$ is at most $(2^{m'}+1)2^{-4m}$. Conversely **every** solution gives the same rational projection $(h/q,v_1/q,\ldots,v_4/q)$ by the stronger separation statement, since $R_m+(2^{m'}+1)2^{-4m}\le 2^{(c+4)B}2^{-m/2}$. A false candidate cannot hide a true one. There is no need to impose reduced denominators in (4).

Set $x=h/q$. For every remaining slot find a rational of denominator at most $2^B$ within $R_m$ of $\widehat d_i x+\widehat a_i$, or reject. There is at most one, and ordinary continued fractions suffice since $R_m<2^{-2B-2}$, by Legendre's criterion including exact equality. Check the whole candidate by **rational** arithmetic against $\mathcal P_B$, with its individual denominator tests. The search is polynomial in $B+m$ in each band, giving (1). For the fixed exponent variant one can simply retain the enumeration by the shorter bands in (4) when $A\ge3/2$, and the original theorem already suffices when $A<3/2$.

This still permits a single point whose coordinates have superpolynomial bit length. The distinct roles of its size and of the size of the list are used in the [complexity consequences](late-complexity.md).
