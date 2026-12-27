# Canonical cubic multipliers and one certificate per late point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [Compact descriptions](late-codes.md) · [Separation](late-list.md) · [Checks](check_canonical_late.py)

## Unambiguous queries for the whole late list

Use the [neutral pure cubic block problem](active-rank.md#the-sharp-bound) with $r\ge2$ and positive rational weights. The ternary columns are nonzero and projectively distinct. Keep $B$ in unary, bounding the explicit objective length as in the [list theorem](late-list.md#the-list-theorem). Write
$$
 \mathcal L_B=\{X\in\mathbb Q_{\ge0}^{2r+1}: f(X)\le 2^B,\quad
  \operatorname{den}(X_i)\le 2^B\text{ for all }i,\quad x\ge 2^{C_0 B}\}.
$$
The denominators are individual. One may filter this list by a rational polyhedron, a full-rank rational affine lattice and either form of threshold, adding their explicit lengths to the time parameter. Use a sufficiently large effective integer $C_0$ as in that theorem.

**Theorem 1.** There is a fixed oracle $A\in\mathsf{coRP}^{\mathrm{BitSLP}}$ with the following properties.

1. Each point of the filtered list has exactly one accepting polynomial-length certificate for a deterministic polynomial-time verifier with oracle $A$. There are polynomially many predetermined bands of certificates, each with **at most one** accepting string.
2. Existence in any one band is in $\mathsf{UP}^A$ and existence on the list is in $\mathsf{FewP}^A$. The entire list of [compact descriptions](late-codes.md#uniform-complexity-with-arbitrary-lattices) and exact values is recoverable in polynomial time with **nonadaptive** queries to a language in $\mathsf{UP}^A$.
3. For the original rational lattice and polyhedron problem of length $L$, both threshold tests are a disjunction of an ordinary $\mathsf{NP}$ query and the late existence test. Exact minimum with empty status and a description of the lexicographically first optimizer take an ordinary $\mathsf{FP}^{\mathsf{NP}}$ computation and one independent batch of the unambiguous queries.

Here $\mathsf{UP}$ and $\mathsf{FewP}$ count accepting computation paths with **exact** oracle answers. The oracle can be taken to consist of $\mathrm{BitSLP}$ and just a test of equality of the copies of $x$ in different blocks. Its randomized implementation has perfect completeness. In particular this does not assert unambiguity of a machine that guesses the random bits. The uniqueness claims concern only the late part. The [ordinary hardness](late-complexity.md#hardness-surviving-every-perturbation) is already present on the short part.

The arithmetic behind the theorem has an oracle-free part. Given a binary scale $m$, the cubic multipliers and their integral adjugates can be constructed as **division-free integer circuits in deterministic polynomial time**, with all prefixes of $m$ consistent. Given two nearby scales, even their exact multiplier ratio can be written out in polynomial time. This removes the choice of a circuit from the certificate. It also lets the verifier test for a prior description at a neighboring scale without expanding the point.

## The multiplier from the binary digits

Let $g\ge2$ be a noncube integer, $\eta=\sqrt[3]g$, $R=\mathbb Z[\eta]$, with the coefficient basis $1,\eta,\eta^2$. Write $\sigma_0,\sigma_1$ for the real embedding and the embedding sending $\eta$ to $\omega\eta$ for $\omega=e^{2\pi i/3}$. Put $K=2^{8+\operatorname{bitlength}(g)}$.

**Lemma 2.** Given $g$ and $m\ge0$ in binary, one can construct in deterministic polynomial bit time integer circuits for the coefficients of $\lambda_m\in R$ and $q_m/\lambda_m\in R$, and write out $q_m=|N(\lambda_m)|$. They satisfy
$$
 \begin{gathered}
 K^{-2}\le 2^m|\sigma_0\lambda_m|\le K,\qquad
 K^{-2}\le 2^{-m/2}|\sigma_1\lambda_m|\le K,\qquad
 1\le q_m\le K^3,\\
 \lambda_0=1,\qquad
 \lambda_{2p+\delta}=h_{p,\delta}\lambda_p^2
 \quad(\delta\in\{0,1\},\ 2p+\delta>0),
 \end{gathered}                                                     \tag{1}
$$
where the three rational coefficients of each $h_{p,\delta}$ have $O(\log K)$ bits. The construction of a step uses only the prefix up through that step.

**Proof.** Keep the column Hermite basis of the principal ideal $J=\lambda_p R$, starting with $R$. Its determinant is $q=q_p$, so its entries are bounded by $K^3$. The next multiplier $h$ will lie in
$$
 J^{-2}=\{h:h J^2\subset R\}=\lambda_p^{-2}R .
$$
This identity follows from principality even in a nonmaximal order. In particular the coefficient covolume is $1/q^2$. Since $qR\subset J$, write $h=z/q^2$ with $z\in R$. The membership condition says that $z$ times each of the nine products of basis elements lies in $q^2R$. These are linear congruences in three integers, all with $O(\log K)$ bits.

Write $a=2^p|\sigma_0\lambda_p|$, $b=2^{-p/2}|\sigma_1\lambda_p|$, so $ab^2=q$. Take a positive dyadic $\widehat a$ with relative error at most $1/4$, as specified below. The image of $J^{-2}$ under
$$
 h\ \longmapsto\
 \left(2^\delta\widehat a^2\,\sigma_0 h,\
                    (q/\widehat a)\,\sigma_1 h\right)
                  \in\mathbb R\oplus\mathbb C                       \tag{2}
$$
has covolume $2^\delta(3\sqrt3/2)g$. Indeed the two real axes of the complex factor contribute $(q/\widehat a)^2$ and the embedding determinant in the coefficient basis is $(3\sqrt3/2)g$. Minkowski gives a nonzero point of sup norm at most $K/16$ in the three real coordinates. The inverse scalings are at most $2K^4$ and $2K$ by (1). Fourier inversion gives a bound on each coefficient of $h$ by the maximum magnitude of its embeddings, since $\eta\ge1$. Thus the point has $\|z\|_\infty\le K^{20}$.

Express (2) as a matrix on $z$ and use a fixed dyadic approximation with entry errors below $1/(10K^{20})$. In the stated box this changes each output by less than one. Choose the lexicographically least nonzero $z$ in that box satisfying the congruences and the **approximated** sup bound $K/8$. It exists by the preceding paragraph. This is polynomial time by [fixed-dimensional integer programming](https://doi.org/10.1287/moor.8.4.538) and binary search, using a bounded number of auxiliary integers for the congruences and splitting the nonzero condition into six cases. The signs of exact algebraic comparisons at box boundaries play no role.

For this choice the true sup bound is $K/8+1$. The new real size $2^\delta a^2|\sigma_0 h|$ is at most $(4/3)^2(K/8+1)$ and the complex size $2^{-\delta/2} b^2|\sigma_1 h|$ at most $(5/4)\sqrt2(K/8+1)$. Both are below $K$. The new nonzero element is integral, so its norm gives the lower bounds in (1). Its ideal $J'=hJ^2$ is obtained by taking the Hermite basis of the nine integral products multiplied by $h$. All calculations here use polynomially many bits.

For the approximation at the $j$th step, recompute $a$ from the preceding $j-1$ short multipliers by the recurrence
$$
                       a_{\rm new}=2^\delta a^2|\sigma_0 h|.
$$
Use dyadics with rounding errors at most $K^{-128(j+1)}$ at each update and approximate the individual $|\sigma_0 h|$ to that absolute error by bisection on $\eta$. Since $\|h\|_\infty\le K^{20}$, the errors per update are bounded by $K^{30}$ times the old error plus $K^{30}K^{-128(j+1)}$ as long as the old error is below one. This follows by differencing the squares on $[0,K+1]$, using $|\sigma_0h|\le 3K^{22}$. Induction gives final error below $K^{-3}$. Fixed rounding and bisection rules make the approximation independent of subsequent digits. The precision and total cost remain polynomial in the input length.

To avoid divisions in the circuits, use coordinates in the current Hermite basis. For the bases $u_i$ of $J$ and $v_l$ of $J'$, write
$$
                   h u_i u_j=\sum_l t_{ijl}v_l.
$$
The $t_{ijl}$ are integers of $O(\log K)$ bits by the construction and minors. From coordinates $c_i$ of $\lambda_p$ the next coordinates are $\sum_{i,j} t_{ijl}c_i c_j$. The initial coordinates are those of $1$. Convert the final result to the coefficient basis. The adjugate of multiplication now gives $q_m/\lambda_m$ after multiplying by the sign of the norm, which is the sign of the norm of the last short $h$ for $m>0$. The absolute norm is the final ideal determinant. This uses only a bounded number of gates per digit with short constants. $\square$

**Corollary 3.** If $|m-m'|\le2$, then $\nu=\lambda_{m'}/\lambda_m$ has a deterministic polynomial-time exact evaluation in ordinary binary rational coordinates.

Indeed each embedding is bounded by $4K^3$. The coefficients of $q_m\nu$ are integers of magnitude at most $4K^6$ by Fourier inversion. Evaluate the circuits for $\lambda_{m'}$ and $q_m/\lambda_m$ modulo $K^8$ and center the product coefficients. This works even for moduli sharing factors with $q_m$.

## Verification with only one kind of equality test

First reject malformed data. The block hypotheses can also be checked in polynomial time. Test nonzero projectively distinct columns by rational perfect cube tests on each radicand, product and ratio for distinct blocks. Substitute the [explicit minimizing shift](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) to check both neutral identities. Each identity is a sum of polynomially many products of bounded length in rational numbers and cube roots. Group by rational cube class using the same perfect cube test and sum the rational coefficients in each class. This suffices by the [independence of radical lines](active-rank.md#the-support-with-three-term-relations-allowed).

Let $m_0$ be a sufficiently large fixed polynomial in total length, larger than $C_0 B+1$. Use reduced binary coordinates for
$$
                       2^{C_0B}\le x<2^{m_0},
$$
with polynomial lengths by the [bounded displacement](late-list.md#subtraction-before-the-arithmetic-estimate). These can be checked directly. For $x\ge 2^{m_0}$ the certificate gives just

* all reduced denominators $H_j\in[1,2^B]$, with $M=\prod_j H_j$,
* an integer $m$ from $m_0$ through the integer [last exponent bound](late-list.md#the-number-of-bands),
* a triple of small signed integers $e_i$ for each block.

Use fixed lengths with canonical padding throughout, rejecting alternate signs of zero. The exponent has polynomial bit length. To specify the remaining caps use the notation of [the cubic description](late-codes.md#one-cubic-field-at-a-time) in each block, omitting $i$. For $\alpha=\theta^{-1}$, $\alpha^3=A'/b$ in lowest terms, use $g=A'b^2$, $D=M b^2$ and the real coefficient triple $S=(0,D a_y/b,D a_z/b^2)$. Construct $\lambda_m$ by Lemma 2 and put $\mu_m=1/\lambda_m$. Fix deterministic rational programs for $U_m=\lambda_m S+\Delta_m$ with each $|\Delta_{m,j}|\le1/8$ by the [approximation procedure](late-codes.md#small-pieces-of-very-large-numbers). Use the same rule whenever revisiting this scale with these input data. Decode by
$$
 W_m=\lfloor U_m\rfloor+e,\qquad \beta=\mu_m W_m,\qquad
        (x_i,y_i,z_i)=D^{-1}(\beta_0,b\beta_1,b^2\beta_2).          \tag{3}
$$
In particular $\beta=D(x_i+\alpha y_i+\alpha^2 z_i)$ as a field element. For a genuine point and $2^{m-1}\le x\le3\cdot2^m$ the [tube estimate](late-list.md#subtraction-before-the-arithmetic-estimate) and (1) give
$$
       \|\lambda_m(\beta-S)\|_\infty\le2^{O((2r+1)B)}
$$
by the real and complex embeddings. Thus fix the cap on every correction large enough for this whole range, with $O((2r+1)B)$ bits. This choice precedes that of $m_0$.

Check the claimed reduced denominators and all lattice conditions by [residues](late-codes.md#exact-equations-and-the-random-check). Integrality of $q_m\mu_m$ already holds by construction. Require all copies $x_i$ to agree. This last predicate on the certificate is in $\mathsf{coRP}^{\mathrm{BitSLP}}$ by the prime test in the same proof. Indeed the cross products have at most exponentially many bits, with a fixed polynomial in the exponent even for a false certificate. Their residues use the division-free circuits and the residues of individual floors. Take $A$ to be the tagged union of this predicate and $\mathrm{BitSLP}$, enforcing format and length bounds first. All subsequent tests are deterministic with $\mathrm{BitSLP}$.

The identity
$$
               \beta-S=\mu_m(e-\{U_m\}+\Delta_m)                   \tag{4}
$$
gives polynomial-time approximations, with this bit oracle, to $t=x/2^m$ and all entries of $v=2^{m/2}(X-xd-a)$ to any polynomial number of fractional bits. For $t$ take the constant coefficient on the right after scaling by $2^{-m}/D$. For $v$ take the complex embedding of (4), scaled by $2^{m/2}/D$. This gives
$$
                       \omega\alpha v_y+\omega^2\alpha^2 v_z ,
$$
which determines the two real entries by a nonsingular linear map of inverse norm at most $2^{O(B)}$. Both scaled multipliers, $2^{-m}\mu_m$ in coefficient form and $2^{m/2}\sigma_1\mu_m$, are bounded by $2^{O(B)}$ by (1). For odd $m$, the factor $\sqrt2$ uses the same square root procedure as $\sqrt3$. Use the [fractional digit and subtraction rules](late-codes.md#signs-of-affine-forms) for the other factors. In particular subtract $\lambda_m S$ from $U_m$ at circuit precision before reading off the small difference. All quantities after scaling have polynomially many integer bits.

Use a fixed deterministic approximation $\widehat t_m$ from the first block with error at most $1/16$, requiring
$$
                       3/4\le\widehat t_m\le9/4.                   \tag{5}
$$
This accepts the whole range $1\le t<2$ and implies $1/2<t<3$. Enforce $x\ge 2^{m_0}$ too. Only $m=m_0$ needs this extra check, where $x$ is recovered by approximating $t$ to $m_0+O(\log M+1)$ bits and rounding on the grid. Use the [scaled sign test](late-codes.md#signs-of-affine-forms) for all affine inequalities, increasing $m_0$ as in that proof.

Even the objective value can be computed without any further random test. By [the exact neutral expansion](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection),
$$
                f(X)=t\,q(v)+f(a+2^{-m/2} v),                     \tag{6}
$$
where $q$ is the transverse quadratic there. The right side involves polynomially many terms of bounded degree in quantities of polynomially many integer bits. The common denominator of the left side divides $M^3$ times the product of the input coefficient denominators. Approximate within a quarter of this grid spacing using polynomially many fractional bits, then round. This works even for a candidate with value outside the specified sublevel. Test the list bound and any further threshold with this exact rational value.

## Removing the overlap

Every true point on the long branch has a valid certificate so far at $m=\lfloor\log_2 x\rfloor$. At a given $m$ all its data are forced by the point, since $M$ is fixed by reduced denominators and $W_m=\lambda_m\beta$. By (5), if two scales describe the same point their indices differ by at most two. An exact comparison of $x$ with an arbitrary giant power of two is unnecessary.

For each $m'=m-1,m-2$ still in range, compute the corrections for the **same** point at $m'$. In each block (4) gives
$$
 e'=\nu(e-\{U_m\}+\Delta_m)+\{U_{m'}\}-\Delta_{m'},\qquad
                       \nu=\lambda_{m'}/\lambda_m.                 \tag{7}
$$
The right side is integral because $\beta\in R$ by the checked denominators. Corollary 3 and the same fractional digit calculations give every entry within $1/4$, so rounding recovers the exact triple. If all corrections fit the caps and (5) passes at that scale with the recomputed first-block data, reject the original certificate. All the other conditions depend only on the point. This leaves precisely the least valid scale, even at a boundary of (5) where rounding a different approximation to $t$ could have changed the decision.

## Counting paths and returning values

Partition $[C_0B,m_0)$ in the direct range by integer $\lfloor\log_2 x\rfloor$. For long certificates partition the integer indices starting at $P=m_0$ into consecutive intervals
$$
               [P,\lfloor4P/3\rfloor],\qquad
                      P_{\rm next}=\lfloor4P/3\rfloor+1
$$
through the last exponent, truncating the last interval. These take polynomially many steps by the bit length of the last exponent. In a long band every accepted point has
$$
           2^{P-1}\le x\le3\cdot2^{4P/3}\le(2^{P-1})^{3/2}
$$
for $m_0\ge32$. The [separation theorem](late-list.md#the-list-theorem) gives at most one point per band, also for the direct bands. The point has exactly one certificate across all bands by (7). Guessing just the canonical string proves the path counts of Theorem 1.

Ask in parallel for existence in each band and for existence there with a given bit of the string or the exact value equal to one. These additional conditions use the same deterministic verifier with $A$, including (6) and a fixed encoding of the reduced value. They preserve unambiguity, and uniqueness makes the answers consistent. The bands order the points by $x$. Indeed the direct and long ranges are disjoint, and two long codes in increasing bands with distinct points cannot reverse the order. A reversal would put both inside $[2^{m-1},3\cdot2^m]$ for the earlier exponent $m$, contrary to separation.

Finally take $B=C_1 L$ as in [the incumbent and grid bound](late-complexity.md#no-restriction-on-the-rank). Filter by the actual polyhedron and lattice. Search the disjoint short range $x<2^{C_0B}$ by ordinary $\mathsf{NP}$ queries with the same incumbent or threshold. Compare its answer with the returned late values, breaking ties with $x$ first. This proves part 3. Neither the size of one expanded late point nor deterministic elimination of the equality oracle is settled here.
