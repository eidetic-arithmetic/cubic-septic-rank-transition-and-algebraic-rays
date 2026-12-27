# Polynomial descriptions of every neutral visit

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [One list across all grids](late-list.md) · [Expanded output and advice](late-complexity.md) · [Checks](check_late_codes.py)

## Uniform complexity with arbitrary lattices

Use the [neutral block problem](active-rank.md#the-sharp-bound) with $r\ge2$ positive rationally weighted pure cubic blocks, nonzero projectively distinct ternary columns, a rational subpolyhedron of the nonnegative orthant and a full-rank rational affine lattice. Write $L$ for total explicit binary length, including a supplied threshold if any. The common coordinate $x$ comes first. There is no restriction on rank, degree of the shifts, cross terms or lattice period.

**Theorem 1.** Every point in a supplied sublevel and every optimizer has a polynomial-length description. Each coordinate of the description is given by ordinary rational straight-line programs and **one layer of integer parts**, with three integer parts per block. The following bounds are uniform.

1. Both threshold conventions lie in $\mathsf{MA}^{\mathrm{BitSLP}}$ with perfect completeness, and also in $\Sigma_2^{\mathsf P,\mathrm{BitSLP}}$. In particular both are in $\mathsf{PH}^{\mathsf{CH}_3}$.
2. The exact minimum with empty status and a description of the lexicographically first optimizer are computable in $\mathsf{FP}^{\mathsf{MA}^{\mathrm{BitSLP}}}$ and in $\mathsf{FP}^{\Sigma_2^{\mathsf P,\mathrm{BitSLP}}}$. In particular parity of a promised integer minimum lies in $\mathsf{PH}^{\mathsf{CH}_3}$.
3. An indexed bit of that optimizer, with the index in binary, is in the counting hierarchy. The optimizer can be printed in polynomial working space.

Here $\mathrm{BitSLP}$ reads a specified bit of a division-free integer arithmetic circuit. For its upper bound we use Allender, Balaji, Datta and Pratap, [Corollary 17, revision 3](https://eccc.weizmann.ac.il/report/2022/053/revision/3/download/#page=17). Write $\mathsf{CH}_3$ for the third level obtained by iterating $\mathsf{PP}$. The polynomial hierarchy relative to that level is closed under a further fixed number of polynomial quantifiers and polynomial-time oracle computations, by guessing and checking query transcripts. The first two conclusions use this closure with the deterministic quantifier bound in part 1.

The same description and verification work **point by point** on $\mathcal P_B$ of the [list theorem](late-list.md#the-list-theorem), with $B$ in place of $L$ and polynomially bounded in the size parameter. For the individual denominator convention guess the reduced denominators, use their product as a common grid denominator and check the individual tests by residues. Only the **late subset** $\mathcal P_B\cap\{x\ge 2^{C_0 B}\}$ is returned as a polynomial list of descriptions in the oracle bounds of part 2. The number of earlier points can be exponential. These bounds include the exceptional translates and the exceptional edge scales of the [saturated construction](late-stars.md#the-count). There is no advice.

## One cubic field at a time

Write $X=(x,y_1,z_1,\ldots,y_r,z_r)$ and
$d=(1,\theta_1,\theta_1^2,\ldots,\theta_r,\theta_r^2)$ with $\theta_i=m_i^{-1/3}$. Take $B=O(L)$ large enough for the [incumbent and grid bounds](late-complexity.md#no-restriction-on-the-rank), and let $M$ be a common positive grid denominator. The [tube and shift formulas](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) and the [last-band bound](late-list.md#the-number-of-bands) give
$$
 X=xd+a+w,\quad a_x=w_x=0,\quad
 \|a\|_\infty\le 2^{O(B)},\quad
 \|w\|_\infty\le 2^{O(B)}x^{-1/2}\quad(x\ge1),\quad
 \log_2\max(2,x)\le 2^{\mathrm{poly}(L)}.                       \tag{1}
$$
The shift uses only sums of polynomially many bounded-length products of small rationals and individual real cube roots. Points with $x<1$ already have $O(B)$ coordinate bits. We use a dyadic exponent $m\ge0$ such that $2^m\le x<2^{m+1}$. Its **binary length** is polynomial. In the individual denominator variant one may enlarge the working bit budget for $M$ to $(2r+1)B$ in the constructions below, retaining $B$ for the list thresholds.

Fix one block, suppress its index, put $\alpha=1/\theta$, and write $\alpha^3=A/b$ in lowest terms. Use
$$
 \eta=b\alpha,\qquad R=\mathbb Z[\eta],\qquad \eta^3=A b^2,\qquad
 D=M b^2.
$$
The polynomial for $\eta$ is irreducible. Use the basis $1,\eta,\eta^2$ throughout. Denote the real embedding by $\sigma_0$ and the embedding taking $\eta$ to $\omega\eta$ by $\sigma_1$, for $\omega=e^{2\pi i/3}$. We also use this notation for the corresponding linear functionals on real triples of coefficients. The third embedding is conjugate to the second. Set
$$
 \beta=D(x+\alpha y+\alpha^2 z)\in R,\qquad
 S=D(\alpha a_y+\alpha^2 a_z).                                   \tag{2}
$$
Here $S$ is a **real coefficient triple** $(0,D a_y/b,D a_z/b^2)$, with multiplication using $\eta^3=A b^2$. Its entries need not belong to the cubic field. Since $1+\omega+\omega^2=0$,
$$
 |\sigma_0(\beta-S)|\le2^{m+O(B)},\qquad
 |\sigma_1(\beta-S)|\le2^{-m/2+O(B)}.                             \tag{3}
$$

**Lemma 2.** For each $m$ there is a nonzero $\lambda\in R$ such that
$$
 |\sigma_0\lambda|=2^{-m+O(B)},\quad
 |\sigma_1\lambda|=2^{m/2+O(B)},\quad
 1\le |N(\lambda)|\le 2^{O(B)}.                                 \tag{4}
$$
It has a rational straight-line program of size $O((B+1)(1+\log(2+m)))$ with shared intermediate results, counting binary constants by length.

Indeed the covolume of $\sigma_0\oplus\sigma_1$ on $R$ in $\mathbb R^3$ is $2^{O(B)}$, by the determinant of the three basis columns. Minkowski's convex body theorem on a real interval times a complex disk with radii $2^{cB-m}$ and $2^{cB+m/2}$ gives the upper estimates for a sufficiently large absolute $c$. The nonzero integral norm gives both lower estimates. Apply this existence statement separately to each nonempty binary prefix $m_j$ of $m$, and start at $m_0=0,\lambda_0=1$. Because $m_j-2m_{j-1}$ is zero or one, all conjugates of
$$
                    h_j=\lambda_j/\lambda_{j-1}^2
$$
have magnitude at most $2^{O(B)}$. Multiplication by $N(\lambda_{j-1})^2$ makes $h_j$ integral in $R$ by the adjugate identity for multiplication. The inverse embedding matrix has entries bounded by $2^{O(B)}$ by Fourier inversion. Thus the three rational coefficients of each $h_j$ have $O(B)$ bits. Iterating $\lambda_j=h_j\lambda_{j-1}^2$ in the given basis proves the program bound. $\square$

Choose $\mu=\lambda^{-1}$ and $q=|N(\lambda)|$, so $q\mu\in R$. By (3)–(4) the three integral entries of $\lambda\beta$ are within $2^{O(B)}$ of the respective entries of $\lambda S$. Approximate those latter entries within $1/8$ by a rational program triple $U$, specified below. There is an integer triple $e$ of $O(B)$ bits per entry with
$$
       W=\lfloor U\rfloor+e,\qquad \beta=\mu W ,                   \tag{5}
$$
where floors are componentwise, including for negative numbers. The original coordinates of this block are recovered by applying $\operatorname{diag}(1,b,b^2)/D$ to the coefficients of $\beta$. This proves the description claim. Each block can have its own program and correction. The very large shared $x$ will be checked for equality across blocks.

## Small pieces of very large numbers

All program lengths, bit bounds on $m,q,e$ and the allowed constants in the proof are fixed polynomials or effective absolute constants. Reject malformed data and enforce these caps. A rational program can be evaluated symbolically as a pair of integer circuits, using positive denominators after checking divisions. Every such integer has at most $2^{\mathrm{poly}(L)}$ bits by induction on the gates. These bounds hold even on a false guess.

We record three operations taking polynomial time with $\mathrm{BitSLP}$.

* **Comparisons.** For an integer circuit value $V$ with $|V|<2^K$, bit $K$ of $2^K+V$ tests $V\ge0$. Here $K$ has polynomially many bits and repeated squaring gives $2^K$. This also tests rational signs and permits binary search on polynomial-length bounds.
* **Approximations.** Real cube roots of the input positive rationals, and $\sqrt3$, can be approximated to $2^{-K}$ by polynomial-size rational programs. Start with a dyadic upper approximation within a fixed small relative error by ordinary bisection, then use Newton iteration. For the cube root the relative error $v\ge0$ goes to $v^2(3+2v)/(3(1+v)^2)\le v^2$, so $O(\log(K+B+2))$ steps suffice. The square root has the same quadratic convergence. Products and sums in the given shift formulas and the embeddings use only polynomially many terms with bounded numbers of factors. Even multiplying by a rational program coefficient of size $2^{2^{\mathrm{poly}(L)}}$ requires only an exponential number of additional **precision bits**, with polynomial binary length. Thus we can fix deterministic programs for $U$ and for all the scaled comparisons below. Interval error margins can always be made smaller than any prescribed $2^{-\mathrm{poly}(L)}$ by this method.
* **Floors and residues.** Any one bit of $\lfloor N/D'\rfloor$ for integer circuits $N,D'$, $D'>0$, reduces in polynomial time to $\mathrm{BitSLP}$. It suffices to handle nonnegative numerators, by adding a sufficiently large power of two to the ratio and retaining low bits. For $N,D'<2^K$, use the approximation to $(2N+1)/(2D')$ obtained by reciprocal iteration $v\mapsto v(2-2D'v)$ starting at $2^{-j}$ with $2^{j-1}<2D'\le2^j$. Obtain $j$ by comparisons. The relative reciprocal error squares at each step and starts at most $1/2$. Take $O(\log(K+2))$ steps to make the absolute quotient error less than $2^{-K-3}$. This dyadic program has the correct floor since the exact half-step is at least $1/(2D')$ from any integer. Its power-of-two denominator exponent has polynomial bit length and is tracked by the additions and multiplications. Read the corresponding shifted bit of the integer numerator.

For completeness, to obtain $\lfloor V\rfloor\bmod p$ for a signed rational program $V$ and any positive modulus $p$ of polynomial bit length, put $Q=2^\ell>p$. Read the low $\ell$ bits of both $\lfloor Q V\rfloor$ and $\lfloor Q V/p\rfloor$, obtaining residues $a_0,d_0$ in $[0,Q)$. Then
$$
 t=(a_0-pd_0)\bmod Q,\qquad
                 \lfloor V\rfloor\bmod p=(pd_0+t-a_0)/Q.        \tag{6}
$$
Indeed $\lfloor Q V\rfloor-p\lfloor Q V/p\rfloor$ is in $[0,p)$, so equals $t$. Reduction of $\lfloor QV\rfloor$ modulo $pQ$ gives the second equality. The same bit operation on $\lfloor 2^\ell V\rfloor$ gives the first $\ell$ binary fractional digits of $V$ without knowing its integer part. These operations avoid a sign or separation assumption at an integer boundary.

## Checking a description

On the long branch guess $m$, and for each block a rational program for a nonzero $\lambda$, a small positive integer $q$ and the correction $e$. Compute $\mu=\lambda^{-1}$ by rational operations. We need no proof of how the program was built. Check the upper bounds
$$
                |\sigma_0\mu|\le 2^{m+cB},\qquad
                |\sigma_1\mu|\le 2^{-m/2+cB}                       \tag{7}
$$
for a sufficiently large fixed $c$, allowing a factor two of slack. For instance test the two squared magnitudes scaled by $2^{-2m}$ and $2^m$ by approximations of absolute error $1/8$, with thresholds twice the squared bounds after scaling. Construct $U$ by the fixed approximation procedure with $|\Delta_j|\le1/8$ in $U=\lambda S+\Delta$. Enforce $q\mu\in R$ as described below. This last test also gives a convenient common denominator $qD$ of the three recovered coordinates, with polynomial bit length.

### Exact equations and the random check

For each coefficient of $q\mu$ written as $N/D'$ impose the integer equality
$$
                         N=D'\lfloor N/D'\rfloor .
$$
For checks using integers, take these three floors as the coefficients of $q\mu$. Multiply them by $W$ in $R$ and by the three scaling factors $1,b,b^2$ to get three integer numerators over $qD$. Require all copies of $x$ to agree by cross multiplication. Take the first copy and the remaining slot pairs as the tuple. Require $f(X)=v$ by clearing denominators, guessing also the exact rational value $v$ of polynomial bit length. On an actual sublevel this length suffices by the [value bound](late-complexity.md#fixed-data-and-short-advice-even-for-an-exceptional-translate), since the grid controls the denominator. Compare $v$ directly with the requested threshold or value.

All the integer equalities just imposed can be checked modulo **any** positive modulus of polynomial bit length in polynomial time with $\mathrm{BitSLP}$ by (6). No division modulo the test modulus is needed. The integers on either side have at most $2^{P(L)}$ bits for one fixed polynomial $P$, even on bad data. Testing every prime below $2^{p(L)}$ for a sufficiently larger polynomial $p$ is conclusive by the prime number theorem. Equivalently quantify universally over all positive moduli below that bound.

For randomized verification use a uniform $p(L)$-bit string as an integer, testing the equations if it is prime. Primality takes deterministic polynomial time. A false equality has at most $2^{P(L)+1}$ prime divisors of its nonzero difference. Choose $p$ large enough that this is less than half the number of primes in the range. Thus one trial finds a violated congruence with probability $\Omega(1/p(L))$ whenever some equality fails. Repeat independently a polynomial number of times to get soundness error below $1/3$. True equalities always pass. This is the only randomness.

Grid, denominator and lattice membership can be tested deterministically by the same residues. Indeed the test that a rational affine form in the coordinates be integral needs just its numerator modulo the denominator obtained by clearing all inputs. Use the rows of the inverse lattice basis on $X$ minus the translate. All those denominators have polynomially many bits by rational minors. For a claimed reduced denominator $h$ require integrality of $hX_i$ and coprimality of the resulting integer with $h$, using residues before dividing. These tests allow unrelated moduli in different queries.

### Signs of affine forms

The remaining argument may assume all the integer equalities hold, since their failure already gives the required soundness. We must check real feasibility, including cuts with exact equality. A residue test alone would be insufficient here.

The identity in real triples
$$
                    \beta-S=\mu(e-\{U\}+\Delta)                    \tag{8}
$$
and (7) give $|\sigma_1(\beta-S)|\le 2^{-m/2+O(B)}$. Hence, writing $x$ for the now common first coordinate, in **every** block
$$
             |y-\theta x-a_y|+|z-\theta^2 x-a_z|
                            \le 2^{-m/2+O(B)}.                     \tag{9}
$$
Indeed the complex embedding divided by $D$ is $\omega\alpha(y-\theta x-a_y)+\omega^2\alpha^2(z-\theta^2x-a_z)$, a nonsingular real-linear function of the two differences.

We can also compute $t=x/2^m$ to any polynomial number of fractional bits with $\mathrm{BitSLP}$. Use (8) on the first block and extract the constant coefficient after scaling by $2^{-m}/D$. The constant coefficient of $S$ is zero. The coefficients of $2^{-m}\mu$ have magnitude at most $2^{O(B)}$ by (7) and Fourier inversion, so a polynomial number of digits of $\{U\}$ suffices. For $\Delta$, approximate $\lambda S$ again to the required higher accuracy and subtract it from the exact rational program $U$ **before** extracting digits by comparisons. This costs polynomial time with the oracle even for severe cancellation. Check $3/4\le\widehat t\le9/4$ using error at most $1/16$. Every true choice $1\le t<2$ passes, and every accepted code has $1/2<t<3$.

Clear any supplied affine inequality, including the orthant inequalities, to an integral form $l(X)=b'\cdot X+c'$. Its coefficients and $M$ have polynomially many bits. Use the long branch only for $m\ge m_0$, with $m_0$ a fixed sufficiently large polynomial in $L$. By (9)
$$
          l(X)=t\, (2^m b'\cdot d)+b'\cdot a+c'+E,\qquad
                              |E|<1/(16M).                        \tag{10}
$$
Compute a rational program approximation to $2^m b'\cdot d$ within $1/(64M)$, taking $m$ additional bits for the individual radicals. If its magnitude exceeds $4(1+H)$ where $H=2^{\mathrm{poly}(L)}$ bounds $|b'\cdot a+c'|$, its sign is the answer. Otherwise the multiplier of $t$ is at most $5(1+H)$ in magnitude. Compute $t$ and the bounded term with enough polynomial precision to approximate the entire form within $1/(4M)$, including $E$. Rounding on $M^{-1}\mathbb Z$ resolves even zero. The grid test above is used here. No lower bound for the slope of a cut in the compositum of all radicals is required.

Allow a direct short certificate for $0\le x<2^{m_0}$, of polynomial bit length by (1) and the bounded-displacement estimate for $x<1$. This finishes the verification and threshold proof. The constants are chosen in order, first for (1), then (4)–(7) and the correction size, then $m_0$ for (10) and the separation below. The bounds on the program sizes and precision include all these fixed choices.

## Returning the first optimizer and the whole late list

Use the polynomial-bit value bound and binary search after clearing denominators on the common grid. If there is no point below the incumbent bound the instance is empty. Otherwise fix the minimum, testing equality to that value in subsequent queries. These tests can also restrict the certificate prefix or the exponent $m$ to an interval without changing the verification bound.

Find the first short optimizer if any by ordinary polynomially many threshold or feasibility queries with short coordinate bounds. To handle long codes find the smallest feasible $m\ge m_0$ by binary search on its polynomial-length encoding. Recover a code there by prefix queries. A query throughout means **existence of a code satisfying the exact tests**. The randomized oracle has perfect completeness on this language and bounded soundness on its complement.

To justify this search, increase $m_0$ so $2^{m_0-1}$ exceeds the [linear-bit separation threshold](late-list.md#subtraction-before-the-arithmetic-estimate) and $3\cdot 2^m\le(2^{m-1})^{3/2}$ there. Every returned long code at exponent $m$ represents a point in $[2^{m-1},3\cdot2^m]$ in the common coordinate. There is at most one sublevel point in that window. Any smaller long optimizer has a code at some $m'\ge m$, by minimality among feasible exponents, so also belongs to that window and coincides. If there is a short optimizer and a long one, the former precedes the latter or coincides with it by the same window argument. Thus return the short answer first if available. The separation proof works even if another fixed coordinate order is used for lexicographic comparison, since beyond a sufficiently large threshold a gap $x'>x^{3/2}$ orders every positive direction coordinate strictly. For a bounded point the same follows from the global bounded-displacement estimate when compared with a sufficiently later point.

To return the late subset only, start at the separation threshold $2^{C_0B}$ of [Theorem 1 there](late-list.md#the-list-theorem). Take $m_0>C_0B+1$. In the interval $2^{C_0B}\le x<2^{m_0}$, use direct short descriptions and partition the logarithmic range into the polynomially many separation bands of that theorem. Use prefix queries on short certificates in each band, handling shared endpoints just once. Find the remaining long codes by repeating the minimum-exponent search, skipping a fixed number of exponent indices after each success. Explicitly, after a success at $m$ resume at $m+5$. Every successful exponent in $[m,m+4]$ represents the same point by separation on $[2^{m-1},48\cdot2^m]$, after increasing $m_0$. The same point cannot occur again at $m+5$ or higher. Overlap with the directly represented interval is confined to $[2^{m_0-1},2^{m_0})$, so one additional short feasibility query in this interval detects a duplicate when the first successful long exponent is $m_0$. The interval and that first point together fit in one separation window. Every true later point has a code, and the number of successes is polynomial by the list bound. This produces the complete late list in compact form.

Finally an indexed bit can be recovered from the code in the counting hierarchy. The integer coefficients of $q\mu$ and $W$ have bit access in $\mathsf P^{\mathrm{BitSLP}}$ by the floor calculation. The remaining products, sums and division by the small denominators use a fixed number of layers of [uniform constant-depth threshold arithmetic](https://doi.org/10.1016/S0022-0000(02)00025-9) on exponentially many bits. To spell out the scaling, gate indices have polynomial length, local wiring is computable in polynomial time, and a majority of exponentially many predecessors is a $\mathsf{PP}$ query relative to the preceding layer. Zero padding and an adjusted threshold accommodate non-power-of-two fan-ins. For reduced rational output compute the gcd with the small denominator by the residues already available. An oversized bit index is handled by the exponential bit cap. This proves the indexed assertion and permits polynomial-space printing by a counter, since the counting hierarchy lies in $\mathsf{PSPACE}$.

The result leaves open whether the **expanded** coordinates are always polynomial in length, and whether one can dispense with the distant bit queries in threshold verification. The [ordinary hardness even on short instances](late-complexity.md#hardness-surviving-every-perturbation) still applies.
