# Changing integer rows from simultaneous Hermite–Padé approximation

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The seven requested tests](../../../../../research/cubic-transfers/Handoff-2026-12-26.md#build-seven-changing-integer-tests-for-the-shifted-nonic) · [The six-block obstruction](triple.md#1-a-neutral-end-with-three-representations)

## 1. The cutoff

The [shifted triangle](../general/triangle.md#1-what-persists-at-rank-six) can have no bounded rational polynomial except a polynomial in the objective. For infinitely many such triangles the lattice cutoff nevertheless follows from Taylor series, linear algebra and the pigeonhole principle. The same construction works for the [six blocks with no affine norm](triple.md#1-a-neutral-end-with-three-representations) after a specialization of the cube classes. The restriction is quantitative. The radicands have to be close to one with a common large denominator in the presentation below.

Fix distinct nonzero integers $c_1,\ldots,c_b$ and $N$ integer vectors $e_i$ of length $b$ distinct modulo three. Use the germs
$$
          f_i(z)=\prod_{j=1}^b (1+c_jz)^{e_{ij}/3},
                   \qquad f_i(0)=1,\qquad p_i=f_i(1/M).
$$
Negative exponents are allowed. For a list of real algebraic numbers $a_i$ put
$$
                 d=1+\dim_{\mathbb Q}\langle a_i-a_1:1\le i\le N\rangle .
$$

**Theorem 1.** Suppose $N\ge d+3$. For every sufficiently large positive integer $M$, with a computable threshold depending only on $c,e$, there is an effective upper bound on $T\ge1$ satisfying
$$
       X_i=p_i(T+a_i)+O(BT^{-1/2}),\qquad X\in h^{-1}\mathbb Z^N,       \tag{1}
$$
for given $h\in\mathbb Z_{>0}$ and $B>0$. Here and below the error bound in each coordinate is $BT^{-1/2}$. The cutoff may depend on $M,a,h,B$. The threshold on $M$ is independent even of the heights of the $a_i$. Hence those numbers may be computed *after* specialization. Rational coordinate rescaling and rational translation are permitted by changing the grid and width.

The proof makes the **same** integer coefficients small against all the required readings. The extra readings can be entirely unrelated to one another. A choice of a coordinate subset by linear rank is needed because the simultaneous equations can concentrate their solutions on a smaller set. We never require a second lattice visit.

## 2. A row lemma with a rank choice

Let $U$ be a rational matrix of column count $N$, first row all ones, rank $d$. For a nonempty subset $J$ of the columns write $d_J=\operatorname{rank} U_J$. Choose a rational $1<\beta\le2$. Maximize
$$
                  \lambda(J)=|J|-\beta(d_J-1)
$$
over nonempty subsets and take a maximizer $I$ minimal under inclusion. Write $\lambda=\lambda(I)$ and suppose $\lambda>\beta$. Let $0<\epsilon<1/2$ be rational and $\lambda-\epsilon>\beta$. All the choices of $I$ and $d_J$ below are made by finite linear algebra.

**Lemma 2.** For all sufficiently large integers $M$ and all sufficiently large positive integers $n$ we can construct $|I|$ independent integer rows $r$ on $I$ satisfying
$$
 \begin{aligned}
 \|r\|_\infty&\le M^{(1+\epsilon)n},\\
 \left|\sum_{i\in I} r_i p_i\right|&\le M^{-(\lambda-1-\epsilon)n},\\
 \left|\sum_{i\in I} U_{ji} r_i p_i\right|&\le M^{-(\beta-1-\epsilon)n}
                            \qquad\text{for the remaining rows}.       \tag{2}
 \end{aligned}
$$
Here take only a basis of the restricted rows including the first, dropping redundant rows. The bound for $M$ depends on $c,e,\beta,\epsilon$ alone. The lower bound for $n$ can depend on the entries of the chosen basis.

For precision we give generous constants. Write $\beta$ in lowest terms with denominator $q$ and set
$$
\begin{aligned}
 \delta&=\min\{1/(4q),\ \epsilon/(16(b+1))\},\\
 C&=\left(100(1+N+b+\max_j |c_j|)\right)^{
                  10(1+b+\max_i\sum_j|e_{ij}|)},\\
 K&=C^{\lceil 200(N+b+1)^3/\delta\rceil},\qquad
 M_0=\left\lceil K^{4/\epsilon}\right\rceil .
\end{aligned}
$$
Scale each chosen basis row to integers and let $A$ be the maximum of 1 and the magnitudes of all these entries. For rational rows take the multiplier to be a positive integer, so dividing back cannot worsen the bounds. It suffices to have
$$
 M\ge M_0,\qquad n\ge 100(N+b+1)^3/\delta,\qquad C^n\ge A .          \tag{3}
$$
These constants are chosen for transparency in the proof, with no size claim.

### The simultaneous equations

Put $s=|I|$, $r_0=d_I$, $\alpha=\lambda-\delta$, $m_1=\lfloor\alpha n\rfloor$, $m_j=\lfloor\beta n\rfloor$ for $2\le j\le r_0$. Below $U$ denotes the selected and scaled rows with the first kept as ones. Seek polynomials $P_i\in\mathbb Z[z]$, $\deg P_i\le n$, satisfying
$$
              L_j=\sum_{i\in I} U_{ji}P_i f_i=O(z^{m_j}).
                                                                  \tag{4}
$$
There are $s(n+1)$ variables and at most $(s-\delta)n$ homogeneous equations.

The coefficients of $f_i$ in degree $k$ have denominator dividing $9^k$ and magnitude at most $C^{k+1}$. Indeed $\binom{e/3}{k}$ is integral at every prime other than three, by approximation of $e/3$ by nonnegative integers there. At three the denominator costs at most $3^{k+v_3(k!)}$. For the magnitude use $\left|\binom{e/3}{k}\right|\le 2^{|e|+k}$ by bounding the factors by those for a negative integer exponent of magnitude $|e|+1$. The number of ways to distribute $k$ among $b$ factors is at most $2^{b+k}$. These estimates also apply to individual products of binomial coefficients.

Writing $V=s(n+1)$, clearing each equation in (4) by $9^k$ at Taylor degree $k$ gives integer entries of magnitude at most $H=C^{(4N+6)n}$ by (3), since $k\le Nn$. For $m=\sum m_j$ take
$$
                D=\left\lceil (4VH)^{V/(V-m)}\right\rceil .
$$
Two vectors in $\{0,\ldots,D\}^V$ give the same list of $m$ answers, since $(D+1)^V>(2VHD+1)^m$. Their difference gives a nonzero solution with coefficients at most $D\le K^{n/4}$. The last bound follows from $V/(V-m)\le 2N/\delta$ and $4V\le C^{3n}$. This estimate keeps the height of all shared coefficients, even when the matrix changes with $M$.

### The determinant forces every selected coordinate to occur

Write $D_0(z)=\prod_j(1+c_j z)$ and use the coefficient rows indexed by $\ell\ge0$,
$$
      B_{\ell i}(z)=
        \frac{D_0(z)^\ell}{f_i(z)}
                  \frac{(P_i f_i)^{(\ell)}(z)}{\ell!}.
$$
They are polynomials of degrees at most $n+(b-1)\ell$, with denominators dividing $9^\ell$. Indeed in the Leibniz expansion a term with $k_0+\cdots+k_b=\ell$ is
$$
 \frac{P_i^{(k_0)}}{k_0!}
 \prod_{j=1}^b \binom{e_{ij}/3}{k_j} c_j^{k_j}
                          (1+c_j z)^{\ell-k_j}.                  \tag{5}
$$
For $\ell\le n$ the sum of absolute coefficients is at most $K^{n/2}$. The derivative costs at most $(n+1)2^n D$, the product at most $C^{(b+2)n}$ and the number of terms at most $2^{b+n}$.

Take the actual support $J=\{i:P_i\ne0\}$, $t=|J|$. The determinant of $B_{\ell i}$ on $0\le\ell<t$, $i\in J$ is nonzero. The functions $P_i f_i$ are linearly independent over the constants by continuation around the distinct points $-1/c_j$ and character separation, since the $e_i$ are distinct modulo three. Their Wronskian is nonzero, as one also sees by a constant change of basis giving distinct initial orders and then the Vandermonde determinant. The determinant in question differs from this Wronskian by a nonzero factor. Its degree is at most
$$
                       tn+(b-1)t(t-1)/2 .
$$

Multiply the columns by $f_i$ and make a constant invertible column change putting $d_J$ independent readings of (4) first, including the first reading. The determinant order at zero is unchanged. Each of these columns has order at least its prescribed order less $t-1$, since only the first $t$ derivative rows occur. The order is therefore at least
$$
              (\lambda-\delta+\beta(d_J-1))n-N^2-N.              \tag{6}
$$
For a proper subset of $I$, $\lambda(J)\le\lambda-1/q$. Thus (6) would exceed the degree by (3). We have proved $J=I$. The excess of the degree over the forced order at zero is at most $\delta n+(b+2)(N+1)^2$.

### Full rank at the evaluation point

At $z_*=1/M$ the determinant has order at most that excess. The Wronskian has the same order there, since $D_0,f_i$ are units at $z_*$. Differentiate the Wronskian to the first nonvanishing order. Some term is a nonzero determinant of derivative rows with indices at most
$$
                   s-1+\delta n+(b+2)(N+1)^2\le 2\delta n.
$$
The corresponding $B_{\ell i}(z_*)$ are also independent. Choose them by ordinary rational elimination. For each such row clear denominators by taking
$$
                r_i=9^\ell M^{n+(b-1)\ell}B_{\ell i}(1/M).
$$
The height is at most $K^n M^{n+(b-1)\ell}$ by (5).

For the readings, the same row multiplier gives exactly
$$
       9^\ell M^{n+(b-1)\ell}D_0(1/M)^\ell
                                     L_j^{(\ell)}(1/M)/\ell! .
$$
For example, each degree $k$ coefficient of $L_j$ is bounded by $N(n+1)AD C^{k+1}$. The derivative divided by $\ell!$ costs a factor at most $2^k$ in that degree before evaluation at $1/M$. Summing from $k=m_j$ gives a bound
$$
      2 N(n+1)AD C(2C)^{m_j} M^{\ell-m_j}
$$
for the divided derivative, since $M\ge4C$. With $|D_0(1/M)|\le C$, the reading is bounded by $K^n M^{n+b\ell-m_j}$. Finally $K\le M^{\epsilon/4}$, $2b\delta\le\epsilon/8$ and $1/n\le\epsilon/8$. This gives (2), including rounding losses. $\square$

## 3. From moving rows to one late visit

Choose a rational basis $\xi_2,\ldots,\xi_d$ of the span of the differences $a_i-a_1$. In addition to the all-ones row take their rational coordinate rows in this basis. This matrix $U$ has rank $d$ because the difference columns span and the first difference vanishes. On any selected subset $I$, the restriction of $a=(a_i)$ is a fixed algebraic combination of the chosen basis of restricted rows. Let $F\ge1$ bound the sum of absolute coefficients in that combination, found by exact elimination.

Set $\beta=1+1/(4N)$ and $\epsilon=1/(16N)$. Then
$$
                 \lambda\ge N-\beta(d-1)\ge 15/4 .
$$
Use Lemma 2 with $n=\lfloor(9/20)\log_M T\rfloor$. For each resulting row the integer $h\sum_{i\in I} r_i X_i$ is bounded in magnitude by
$$
 h\left\{T M^{-(\lambda-1-\epsilon)n}
             +F M^{-(\beta-1-\epsilon)n}
             +N B T^{-1/2}M^{(1+\epsilon)n}\right\}.               \tag{7}
$$
Each term tends to zero by a fixed power. For an explicit stopping procedure use $M^{20n/9}\le T<M^{20(n+1)/9}$ in (7), taking the larger endpoint in the first term and the smaller in the last. All three resulting geometric ratios are less than one. Increase $n$ from the bound (3) until this bound is below one and $p_i(M^{20n/9}-|a_i|)>B$ throughout $I$. For this and all larger $n$ the selected integer coordinates $hX_i$ are all nonzero but independent rows kill the entire selected vector. This contradiction gives Theorem 1. It is enough to use one subset of coordinates. No extending of a partial row basis on that subset to a basis on the original coordinates is needed.

## 4. Seven tests for a shifted triangle

Fix $b=2$, $(c_1,c_2)=(1,2)$, $A=1+1/M$, $B'=1+2/M$, and $a=A^{1/3}$, $b'=B'^{1/3}$. In this section $B'$ is a radicand. In the order of the [seven-test question](../../../../../research/cubic-transfers/Handoff-2026-12-26.md#build-seven-changing-integer-tests-for-the-shifted-nonic) write
$$
 p=(1,a,a^2,b',(b')^2,ab'),\qquad
 u_i=p_i v_i,\qquad v=(0,-5/6,-2/3,-1/6,-1/3,-1/2).
$$

**Corollary 3.** For every $M\ge M_0$ in (3) with $\beta=8/5$, $\epsilon=1/50$ and the displayed monomials, every sufficiently large real $R$ admits seven independent integer rows $(r,k)$ with
$$
              \|r\|_\infty\le R,\qquad
              |r\cdot p|\le R^{-3},\qquad |r\cdot u-k|\le R^{-1/2}.
$$

Indeed the two rows of $U$ are $1,v$. Every two columns are independent and $\lambda=6-8/5=22/5$ is attained only by the full set. Take $n=\lfloor(19/20)\log_M R\rfloor$. The first six rows use $k=0$. For the seventh, take any fixed real vector $z$ with $z\cdot p=0$, $z\cdot u=1$ by independence. Expand $z$ in these six rows, round each coefficient to a nearest integer and use the resulting integer vector with $k=1$. The cost is at most three times each initial row bound, with the fixed $\|z\|_\infty$ added for the height. These bounds suffice since
$$
 \tfrac{19}{20}(1+\epsilon)<1,\quad
 \tfrac{19}{20}(22/5-1-\epsilon)>3,\quad
 \tfrac{19}{20}(8/5-1-\epsilon)>1/2 .
$$
The floor losses are constants computed from $M$. The last coordinate gives independence. This proves the corollary.

For cube-class independence insist also that $M+1$ be divisible exactly once by a fixed prime greater than three and $M+2$ exactly once by a different such prime. These conditions hold on infinitely many progressions by the Chinese remainder theorem. The primes do not divide the other relevant factors. Thus the field has degree nine. The same [example above contact](../general/triangle.md#1-what-persists-at-rank-six) with these $A,B'$ has offset $u$, contact $-3/8$ and an integral point at level $1/4$. Its normalized formula is unchanged. No nonconstant polynomial on this level is bounded on an open patch at infinity. Corollary 3 nevertheless bounds lattice visits, by taking $R$ of size $T^{2/5}$ and pairing the rows with $(hX,-h)$. Alternatively Theorem 1 applies directly. This is a family of the hard shifted type. The size condition has not been removed for the particular radicands $2,3$.

In fact Theorem 1 works for every shift of this triangle whose coordinate ratios $u_i/p_i$ have difference span of dimension at most two. This includes the shift arising from one nonzero vertex translation in [the stationary normal form with zero mixed terms](../general/triangle.md#2-the-stationary-classes-and-a-diagonal-plane-cubic). Equation (4) there expresses every difference by rational multiples of that parameter.

## 5. A distance-four application with no affine norm

Take $s\ge3$, $b=s+1$, and now index $c$ by $0,\ldots,s$ with $c_j=j+1$. Use
$$
       \pi_j=1+c_j/M,\qquad
       g=\pi_0^{-1/3},\quad
       \theta_{p_i}=\pi_i^{-1/3},\quad
       \theta_{q_i}=g\theta_{p_i}^2 .
$$
Use exactly [equations (1)–(3) of the six-block construction](triple.md#1-a-neutral-end-with-three-representations). The formulas allow positive rational block parameters and only require independence of their generating cube classes. To arrange this, choose different primes larger than $s+2$ and prescribe $M+c_j$ divisible exactly once by its assigned prime. As before the class independence follows by taking those valuations. This gives arbitrarily large $M$ in a progression. The same construction for any single such $M$ can also be written in a prime basis of cube classes by rational coordinate rescaling. Common prime factors across radicands do not affect the normalized argument.

The $N=4s+1$ entries $1,\theta_{p_i},\theta_{p_i}^2,\theta_{q_i},\theta_{q_i}^2$ have distinct exponent vectors modulo three. Their offset ratios belong to the span of $1,g,g^2$ by (3) of that construction. Consequently $d\le4$ in Theorem 1, irrespective of the size of the coefficients or the independent translations solving (1) there. For $M\ge M_0$ the cutoff applies to every fixed width, grid and rational translation. All the [affine norm obstructions](triple.md#2-how-many-conjugate-marks-can-one-hyperplane-contain) still hold, as does the cubic classification at $s=3$.

**Optimization.** In both families the rational objective on the nonnegative orthant has a unique zero ray of its leading term and is bounded below. For a given fixed value bound the positive definite transverse expansion gives (1) outside a bounded box, with effective width. One may compute both constants by real elimination, enlarging them until the stated implication holds. A rational subpolyhedron only reduces the visits. For a full-rank rational affine lattice test feasibility by ordinary integer linear arithmetic, choose any feasible value as incumbent if nonempty, clear the fixed grid denominators and use (7). Enumeration with the original tests gives exact minimization and strict or weak threshold decisions. No effective general height inequality or logarithm independence result enters this argument.

## 6. Scope of the construction

The determinant at zero pays for the full shift as a list of rational rows. A high coefficient height in those rows delays the first permissible degree $n$ but does not move the threshold on $M$. In contrast, increasing the coefficients of the defining *functions* affects the exponential constant $K$ and thus the condition on $M$. Replacing fixed radicals by rationally rescaled radicals near one would require a simultaneous control on this cost. Density of rational rescalings gives no such estimate. The example $M=1$ for $(c_1,c_2)=(1,2)$ remains outside the proof.
