# Two rational volumes at a translated matrix ray

**Jason Gray and Nick Etz · Eidetic Arithmetic**

27 December 2026 · Research draft with OpenAI Codex assistance in proof and exposition

[Equal division](../dec26/late-stars.md#the-count) · [Whole-tube equations](minor-equations.md) · [Real-place product estimate](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) · [Finite checks](check_two_volumes.py)

A large rational matrix near a rank-one ray must pay for **both** rational spaces spanned by its rows and columns. A single maximal minor pays both bills. Moreover one can shrink the direction by an additional factor in one of the two spaces and measure the remaining volume. This detects dependence of the rows of the offset, even when a different arbitrary real offset is supplied at every visit. In particular there is no field-degree condition on its entries or on a dependence among them.

## The rank and the offset

Fix the positive integers $p,q,h$ with $h\le\min(p,q)$, a degree bound and a positive rational $\beta$. Take matrices $U,V$ with $h$ columns of full column rank and with $p,q$ rows respectively. Their entries are real algebraic numbers in a common field of the given degree bound, of absolute logarithmic heights at most $\log H$, $H\ge2$. Suppose $a,c\ge0$ satisfy
$$
 \operatorname{rank}(U^{\mathsf t}|_B)\ge a\dim B,\qquad
 \operatorname{rank}(V^{\mathsf t}|_D)\ge c\dim D                 \tag{1}
$$
for every rational subspace $B\subset\mathbb R^p$, $D\subset\mathbb R^q$. Ranks are real ranks. One can use the minimum ratios on nonzero spaces, which belong to fixed finite lists.

Consider
$$
 X=T U V^{\mathsf t}+Z+W,\qquad T\ge1,\quad
 M X\in\mathbb Z^{p\times q},\quad M\in\mathbb Z,\quad 1\le M\le H,
 \qquad \|Z\|\le H,\quad \|W\|\le H T^{-\beta}.                   \tag{2}
$$
Use Euclidean norms and their operator norms. Write $r=\operatorname{rank}X$, and let $\sigma_i$ be the singular values of $Z$ in decreasing order. Take $a,c$ rational and fixed.

**Theorem 1.** Either $T\le H^C$ or $h\le r\le\min(p,q)$ and, with
$$
                 A=a(p-r),\qquad B=c(q-r),
$$
we have
$$
           A+B\le h,\qquad
           \beta(r-\operatorname{rank} Z)_+
                  \le (1+\beta)(h-A-B)+\beta\min(A,B).           \tag{3}
$$
More precisely for either $u=0$ or $u=\beta$, and every fixed rational $\eta>0$,
$$
  \prod_{j=1}^r(\sigma_j+T^{-u})
     \ \ge\ H^{-C_\eta} T^{A+B-h-u(h-\max(A,B))-\eta}.            \tag{4}
$$
All constants are effective, depending only on the fixed bounds, with $C_\eta$ allowed to depend on $\eta$. One may use any fixed rational $0\le u\le\beta$ in (4).

Here is a useful special case. Assume $a\ge1/p$ and $c=h/q$. If
$$
                    q>hp(p-1),                                   \tag{5}
$$
then $r=p$ for $T>H^C$. Moreover
$$
   \prod_{j=1}^p(\sigma_j+T^{-\beta})
                \ge H^{-C_\eta}T^{-(1+\beta)hp/q-\eta}.           \tag{6}
$$
In particular if also $q>(1+\beta)hp/\beta$, **any row dependence of the offset forces $T\le H^C$**. This applies equally if a singular value of the offset is at most $H T^{-\beta}$. For these conclusions $h$ controls the number of simultaneous directions. With a single direction one can take $a=1/p,c=1/q$ as soon as the entries on each side separately are rationally independent.

### One lower bound for every integer vector

For a matrix $U$ as in (1) and $S\ge1$, every nonzero $z\in\mathbb Z^p$ satisfies
$$
          \|z\|+S\|U^{\mathsf t} z\|\ge H^{-C_\eta}S^{a-\eta}.     \tag{7}
$$
We recall the height details since dependence on $Z$ here would defeat the purpose.

At the outset work in $\mathbb R^p$. At any step in a rational space of dimension $d>0$ and primitive Plücker height at most $H^{O(1)}$, use $d$ coordinate projections giving an isomorphism. Its inverse has rational height $H^{O(1)}$ by pivot minors. The projected integer point has integer coordinates. Take $l\ge ad$ independent restrictions of the rows of $U^{\mathsf t}$, spanning the restrictions, and complete them to a basis of forms by coordinate rows. All entries and the inverse determinant have height and absolute value bounded by $H^{O(1)}$. Apply the [real-place theorem via OpenAI's joint count](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places), at infinity alone, with tolerance $\epsilon>0$. On each exceptional space repeat in the smaller dimension. The exceptional Plücker heights in the new coordinates stay at most $H^{O_\epsilon(1)}$ by that theorem, so the inverse maps have the same control after at most $p$ steps. In dimension one the estimate is immediate from the nonzero coefficient. For $a=0$ use $\|z\|\ge1$ directly.

At the stopping step the product of the forms has absolute value at least $H^{-O_\epsilon(1)}\|z\|^{-\epsilon}$, also for imprimitive points by scaling. If the left side of (7) is $L$, the product is at most $L^d S^{-l}$ and $\|z\|\le L$. Hence $L^{d+\epsilon}\ge H^{-O_\epsilon(1)}S^l$, proving (7) with a small enough fixed tolerance. This is the full-rank use of transference. An estimate only for the existence of one short row would not suffice.

### The two volume factors

Let $\mathcal C,\mathcal R$ be the column and row spaces of $X$. For any rational subspace $E$ put $\mathcal L_E=E\cap\mathbb Z^n$ in its ambient dimension and let $\mathcal H(E)$ be the Euclidean covolume of $\mathcal L_E$. It equals $\mathcal H(E^\perp)$ by the Hodge star on primitive exterior coordinates. Use the Frobenius norm on exterior matrices, the Euclidean norm on their full list of minors. For every invertible real symmetric map $D$ on $\mathbb R^q$ we have
$$
        M^r\|\textstyle\bigwedge^r(XD)\|_F
          = g\,\mathcal H(\mathcal C)
               |\det D|\,\operatorname{covol}(D^{-1}\mathcal L_{\mathcal R^\perp})
                         \qquad(g\in\mathbb Z_{\ge1}).             \tag{8}
$$
Indeed the array of maximal nonzero minors of $MX$ is rank one and is an integer times the outer product of the two primitive Plücker vectors. The integer is the positive gcd of those minors up to sign, by primitivity. Applying $D$ on the right changes the norm of the row vector of minors to $\operatorname{covol}(D\mathcal L_{\mathcal R})$. Exterior duality gives the last two factors in (8). Empty normal lattices have covolume one.

Every $z\in\mathcal L_{\mathcal C^\perp}$ satisfies
$$
                     T\|U^{\mathsf t}z\|\le H^{O(1)}\|z\|
$$
by (2) and the lower bound $H^{-O(1)}$ on the smallest singular value of $V$ from a nonzero minor. Thus (7) and the ball bound for the first minimum give
$$
             \mathcal H(\mathcal C)\ge H^{-O_\eta(1)} T^{A-O(\eta)}.
                                                                    \tag{9}
$$
The same holds for $\mathcal R$ with exponent $B$. The first $h$ singular values of $X$ are between $T H^{-O(1)}$ and $T H^{O(1)}$ for large enough $T$ by (2), and the remaining ones are at most $2H$. Hence (8) at $D=I$ gives $A+B\le h$ for all sufficiently large $T$, absorbing a sufficiently small tolerance since the possible exponents form a fixed finite set.

### Shrink just the row direction

Take $D$ to act by $T^{-(1+u)}$ on the column span of $V$ in $\mathbb R^q$, and by one on its orthogonal complement. For each nonzero $z\in\mathcal L_{\mathcal R^\perp}$,
$$
 \|D^{-1}z\|\gg H^{-O(1)}(\|z\|+T^{1+u}\|V^{\mathsf t} z\|)
        \gg H^{-O_\eta(1)}T^{(1+u)(c-\eta)}
$$
by (7). Thus (8) and (9) bound the exterior norm below by $H^{-O_\eta(1)}T^{A+(1+u)(B-h)-O(\eta)}$. On the other hand $XD$ differs from $ZD$ by at most $H^{O(1)}T^{-u}$, since $u\le\beta$. Its first $r$ singular values are bounded above by the corresponding $\sigma_j+H^{O(1)}T^{-u}$, by singular-value perturbation and $\|D\|\le1$. Their product equals the exterior norm because $XD$ has rank $r$. Exchange the two sides by transposing and reduce the tolerance. This proves (4). Using $u=\beta$ and the number of zero singular values gives (3).

Under (5) a rank $r\le p-1$ would have $A+B\ge1/p+h(1-(p-1)/q)>h$. Taking $r=p$ in (4) now gives (6), and the stated consequences follow. $\square$

## A dependence with arbitrary real coefficients in the cubic array

Use any of the rectangular neutral examples where the sublevel displacement in the original coordinates has the form
$$
        Y_{ik}=x E_i F_k + Z^+_{ik}+O(H x^{-1/2}),\qquad
        Z_{ik}=x E_i^2 F_k^2 + Z^-_{ik}+O(H x^{-1/2}),             \tag{10}
$$
with $E_i^3=1/\pi_i,\ F_k^3=1/\rho_k$ for distinct primes, and displacements of size at most $H$. In particular this includes [the equal-division array](../dec26/late-stars.md#relations-with-short-coefficients). Use the nonnegative orthant and a rational grid with common denominator at most $H$. Include the primes in $H$. In (10), $Z^+,Z^-$ denote displacements, and $Z_{ik}$ on the left denotes the second measured array.

**Corollary 2.** Select any fixed $p$ distinct signed rows, from one array or from both, allowing both rows at the same vertex. Write $h$ for the number of signs used, one or two. If on any set of at least
$$
                       q_0=1+\max\{hp(p-1),3hp\}                   \tag{11}
$$
positions the selected displacement rows are linearly dependent over the reals, then all such visits satisfy $x\le H^{C_p}$. The dependence need only hold to within $H x^{-1/2}$ in least singular value. The coefficients of the dependence can depend on the visit and can have arbitrary height and degree. The assertion also holds after a full row rank rational projection onto $q_0$ positions from a bounded number of positions, with entries of height at most $H$ and the constant allowed to depend on this bound on the number of positions.

In particular one gets $O_p(L)$ bits per coordinate of every orthant sublevel point, or of every optimizer under rational polyhedral and full-rank rational lattice restrictions inside that orthant, whenever the displayed dependence is exact for that fixed number of rows and positions and the data have explicit length $L$. Use the [real bound](../dec26/dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) and [incumbent](../dec26/dependent-complexity.md#from-a-local-height-to-the-optimizer) in these applications. The test uses the actual displacements. For the normalized profiles $A_i,B_i$ in the equal-division notation they are $E_i F_k A_{ik}$ and $E_i^2 F_k^2 B_{ik}$. A common column factor may be discarded for one sign. In a mixed test the different powers of $F_k$ matter.

**Proof.** Restrict first to exactly $q_0$ positions. Put the row coefficient $E_i$ or $E_i^2$ into the corresponding one of $h$ columns of $U$, setting any other entry on that row to zero. No nonzero rational vector kills $U^{\mathsf t}$, by independence of the radical labels within each sign. Thus $a=1/p$ works.

On the other side $V$ has columns $F$ or $F^2$, or both. For both signs the entries
$$
                         F_k F_l^2,\qquad k\ne l
$$
are linearly independent over $\mathbb Q$ by the distinct radical labels. The images under $V^{\mathsf t}$ of two independent rational vectors are therefore independent, by expanding their determinant. Every nonzero rational vector has nonzero image also for a single sign. This proves (1) with $c=h/q_0$. These facts survive the stated projection because the transpose embeds the smaller rational coordinate space into the original one. Clear its denominators in the grid and enlarge $H$ by fixed powers. Restriction to a subset of positions can only decrease the norm of an existing row combination. The field needed for (1) has bounded degree regardless of the field of the displacements. Theorem 1 proves the result. $\square$

### A stronger necessary condition on any late point

At $x>H^{C_p}$ the ordinary signed rows of the measured integer matrix must already be independent. At any larger **fixed** number $q$ of positions and any fixed $\eta>0$, the displacement rows must in addition have least singular value at least
$$
                 H^{-C_{p,q,\eta}} x^{-3hp/(2q)-\eta}              \tag{12}
$$
when $3hp/(2q)+\eta<1/2$ and $x$ exceeds a suitable power of $H$. This follows directly from (6) and the boundedness of the other singular values. For each prescribed small loss one can therefore test real near-dependence on a bounded set of positions even for growing arrays.

The [earlier product test](../dec26/cartesian-products.md#the-array-theorem) asks for a diagonal formula for one off-diagonal product on a common profile space. Here the obstruction can be a dependence on only one side, with the other displacement completely unrestricted. A jointly generic saturated array need not have such a dependence. The next question is whether a forced dependence can occur after a projection allowed to involve many indices without paying for their entire field.
