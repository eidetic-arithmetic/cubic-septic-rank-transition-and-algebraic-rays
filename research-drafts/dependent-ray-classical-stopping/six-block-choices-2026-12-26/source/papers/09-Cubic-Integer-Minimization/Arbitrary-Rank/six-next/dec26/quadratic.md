# Quadratic readings cannot recover a unit on three pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The six-block family](triple.md#1-a-neutral-end-with-three-representations) · [Reduction to the two opposite coefficient lists](pairs.md#5-the-remaining-two-columns-of-coefficients)

## 1. The norm theorem

**Theorem 1.** In the [construction with three or more pairs](triple.md#1-a-neutral-end-with-three-representations), assume also that the ordered coefficient pairs $(u_i,v_i)$ are pairwise distinct. This is automatic for three pairs since $u,v$ span the plane of sum zero. For every nonconstant polynomial of degree at most two over any number field, the product of its coefficient conjugates is unbounded on every tube of fixed positive width times $x^{-1/2}$ about the stationary line. The conclusion persists on any open patch of the limiting ellipsoid on a level above contact.

This excludes a bounded norm after adjoining **any** list of quadratic coordinates, including the [minor lift suggested in the Gemini note](../../../../../research/cubic-transfers/Gemini-Beyond-Incrementalism-2026-12-25.tex#L237-L254), whenever the reading on the lift is affine and its pullback is nonconstant. The proof retains the equal block weights of the construction. It is independent of the size of the radicands. It does not claim that every argument with moving denominators is obstructed.

### A sufficient inequality at the marks

Let $F=Q+\ell+c_0$ have degree two, temporarily with complex coefficients. For each conjugate direction and offset $(d',a')$ of the construction consider three events
$$
 \mathcal P:\ Q(d')\ne0,\qquad
 \mathcal S:\ dQ_{d'}=0,\qquad
 \mathcal D:\ dQ_{d'}=0,\quad F(a')=0,\quad dF_{a'}=0 .
$$
Denote their fractions by $P,S,D$. The average growth exponent at generic transverse error $x^{-1/2}Z$ is at least
$$
                  \frac{1+3P-2S-D}{2}.                         \tag{1}
$$
Indeed the exponent is two on $\mathcal P$, at least $1/2$ off both $\mathcal P$ and $\mathcal S$, at least $-1/2$ on $\mathcal S\setminus\mathcal D$, and at least $-1$ on $\mathcal D$. In the second case $dQ_{d'}$ kills the direction and is nonzero on the transverse space. In the third, if the term in $x$ vanishes then $dF_{a'}$ kills the direction as well. In the last case the restriction of $Q$ to the transverse space cannot vanish identically since the direction lies in its radical. The first nonzero coefficients used in these bounds are homogeneous polynomials of $Z$ or constants. They remain nonzero generically on an open ellipsoid patch by radial scaling.

It suffices to prove $2S+D-3P<1$. Indeed take a common normal field for the coefficients and marked data and apply the inverse automorphism to each coefficient-conjugate evaluation to test its orders. This gives exactly the indicated frequencies, as in [the affine argument](triple.md#3-the-norm-consequence). Choose $Z$ in the complement of all the finitely many leading-coefficient zero sets and lift it to an arc on the level if needed. The positive total exponent forces unboundedness. The same argument for affine factors gives a positive exponent individually by [the two-order inequality](triple.md#2-how-many-conjugate-marks-can-one-hyperplane-contain).

If $Q$ has rank at most two, factor it as $L_1L_2$ with homogeneous linear forms, allowing repetition. If $\mathcal D$ is nonempty then $F$ itself factors after translation by the corresponding $a'$, so the affine result applies (the factors are algebraic for algebraic $F$). Otherwise let $P_1,P_2$ be the nonzero fractions of $L_1,L_2$. Each is at least $8/27$ by [the slice proof](triple.md#2-how-many-conjugate-marks-can-one-hyperplane-contain). Since $S=1-P_1-P_2+P$ we have $1+3P-2S=2P_1+2P_2+P-1>0$.

## 2. The three slices

Assume rank $r\ge3$. Factor $Q=Q_0\circ L$ through the quotient by the radical, with $L$ surjective onto the $r$-space $W$ and $Q_0$ nondegenerate. Use the normalized coordinates of [the affine proof](triple.md#2-how-many-conjugate-marks-can-one-hyperplane-contain). Replacing the independent phase of $p_i$ there by $t_i/w$, the marks are
$$
                (1,v\otimes l_w),\qquad
 v=((t_i,t_i^{-1}))_{i=1}^s\in V=\mathbb C^{2s},\qquad
 l_w=(w^{-1},w),
$$
with $w,t_i$ independently uniform on $\mu_3$. Within each pair the positive $t_i$ slots are $y_{p_i},z_{q_i}$, and the negative slots are $y_{q_i},z_{p_i}$. Thus
$$
       Ld'=c+B_w v,\qquad c=L(1,0),\qquad \sum_w B_w=0 .
$$
Any two of the $l_w$ form a basis. Write $W_w=\langle c,\operatorname{im}B_w\rangle$ and $q_w=\dim W_w$. Any two $W_w$ span $W$. If $\mathcal S$ occurs on a slice, then $c\in\operatorname{im} B_w$ and $B_w$ has rank $q_w$.

The offset on this slice is
$$
         a'=(0,(D_{1w}v)\otimes(1,0)+(D_{2w}v)\otimes(0,1)),
$$
where $D_{1w}$ is diagonal with entries $w^{-1}(Y_i^*(gw)-b_{p_i})$, $w^{-1}(Y_i^*(gw)-b_{q_i})$ on the two coordinates of index $i$. For $D_{2w}$ these entries are $w(Z_i^*(gw)-b_{q_i})$, $w(Z_i^*(gw)-b_{p_i})$, in this order. See [formula (3)](triple.md#1-a-neutral-end-with-three-representations). In each individual slot the two-component offset multiplier is independent of $l_w$ since $Y_i^*(gw)-Z_i^*(gw)$ is irrational. Consequently the two maps $v\mapsto v\otimes l_w$ and $v\mapsto a'_{\mathrm{transverse}}$ together span the entire transverse space. On a slice with $S>0$ locally, $L$ maps that space onto $W$. The linear map $v\mapsto L a'$ therefore has rank at least $r-q_w$. The event $\mathcal D$ imposes one fixed value of $L a'$, since $dQ_0$ is invertible as a map to the dual.

In the rest of the proof write $s_w,p_w,d_w$ for **27 times** the conditional probabilities of $\mathcal S,\mathcal P,\mathcal D$ at $w$. The desired bound is
$$
                 \sum_w (2s_w+d_w-3p_w)<81 .                    \tag{2}
$$

## 3. Estimates on a product of triangles

Each independent variable $v_i=(t_i,t_i^{-1})$ ranges over the three vertices of a centered triangle in a two-dimensional space. The following bounds hold for any number of factors.

1. A system of affine linear conditions of rank $a$ has mass at most $(2/3)^a$. To see this, choose one block with nonzero image, project the remaining equation to the quotient by its image, and then solve in that block with the others fixed. A rank-one block costs at most $2/3$ and a rank-two block at most $1/3$. This proves the assertion by induction.
2. For **homogeneous** linear conditions the bounds at ranks one, two and at least three improve to $15/27,9/27,6/27$. A rank-two block suffices for the last two estimates by the preceding induction. Otherwise choose $a$ independent rank-one blocks. In their coordinate basis and conditional on all others the probability is $\prod_j p_j$, where $p_j$ is the mass of the demanded scalar in pivot $j$. A pivot has three simple atoms or atoms of masses $2/3,1/3$, with the double atom nonzero by centering. The demanded scalar is either identically zero or has largest mass at most $2/3$. Thus $\mathbb E p_j^a\le (2/3)^{a+1}+(1/3)^{a+1}$, also in the identically zero case. Hölder gives the bound $(2/3)^{a+1}+(1/3)^{a+1}$ for the system. At $a=3$ this is $17/81<6/27$.
3. A nonzero affine scalar has support at least $9/27$. If less than $12/27$ it is a constant times the indicator of one outcome in one factor. Indeed two nonconstant summands give maximum atom $5/9$ by matching multiplicities, and a single factor has only three outcomes.
4. A nonzero function on the product that is a sum of terms each involving at most two factors has support at least $1/9$. If it varies, take a nonzero difference between two settings of one factor. That difference involves at most one factor per term and so has support at least $1/3$, by conditioning on a factor on which it varies. This proves the claim by another factor of $1/3$. In particular $p_w=0$ or $p_w\ge3$.

We need one qualification when $p_w=0$. Suppose $s_w>0$ and the restriction of $Q_0$ to $W_w$ is nondegenerate. If $Q_0(c+B_w v)$ vanishes at every tuple, the images of distinct triangle factors are pairwise orthogonal by mixed differences. They span $W_w$, so they form an orthogonal direct sum of nondegenerate spaces, discarding zero images. Split $c$ in that sum. Each summand of the quadratic is constant on its triangle, necessarily zero because some tuple maps to zero. A nonzero one-dimensional image is impossible. Each remaining image has dimension two and maps only one of its three settings to zero. Thus $q_w$ is even and for $q_w\ge3$ we have $s_w\le3$.

## 4. The ordinary slices and their equality case

Call a slice isotropic if $Q_0$ vanishes on $W_w$. On every other slice
$$
                           s_w-p_w\le9.                          \tag{3}
$$
For $q_w\ge3$ we have $s_w\le8$. For $q_w\le2$ the restriction of the quadratic factors over $\mathbb C$. The two affine factors are nonzero functions since the marked vectors span $W_w$. Their individual supports each cost at least nine in the present scale. The event $\mathcal S$ requires both to vanish, giving (3) by inclusion and exclusion. When $c=0$ each costs at least twelve by the homogeneous estimate, giving $s_w-p_w\le3$ in this last case.

Suppose $c\ne0$ and all three slices satisfy (3). Equality in (2) would require $s_w-p_w=9$ at all three. We give the argument here also allowing isotropic slices that satisfy (3). Each $q_w\le2$ by the affine rank estimate. Since any two $W_w$ span $W$ and contain $c$, we must have $r=3$ and all $q_w=2$. Hence none is isotropic. Each affine factor is an indicator times a constant by §3. They must be independent since otherwise $s_w$ would have to equal 18, exceeding the rank-two bound. The set $\mathcal S$ on each slice is therefore either the one remaining setting of a variable with two different indicators, or the two-by-two choices left by indicators in two different variables, with all unused variables free.

Project $B_w$ to $W/\langle c\rangle$. These are three rank-one maps onto distinct lines adding to zero. Their scalar linear forms are proportional to the same form $l$ on $V$, by resolving the third line into the first two. In the case of two different variables this form involves both, since the two indicator coefficients of the center $c$ are the nonzero averages of the two readings. In the one-variable case it involves exactly that variable. Thus the active variables are the same on every slice. As $l$ vanishes on the allowed tuples, it determines their allowed sets uniquely. For one variable a nonzero homogeneous form vanishes at at most one vertex. For two variables the restriction to each is constant on its allowed pair of vertices, and a nonconstant form has at most one such pair. Hence some fixed $v$ has $c+B_wv=0$ on all three slices. Summation contradicts $3c\ne0$.

## 5. Exceptional slices when the center is nonzero

We record a bound used for adjacent slices. On a nonisotropic slice with $q_w\ge3$,
$$
                  2s_w+d_w-3p_w\le18 .                          \tag{4}
$$
Indeed $s_w\le8$, so only $p_w=0$, $s_w>6$ needs attention. If the restriction has rank one or two, its two nonzero affine factors have disjoint supports. Their combined support is at most $27-s_w<21$, forcing both to be indicators by §3. Disjointness requires two different settings of one variable. For $\mathcal S$ this leaves just its third setting. The linear map on the other factors has rank at least one since $B_w$ has rank at least three. Thus $s_w\le6$. If the restriction has rank at least three, apply the orthogonal-sum argument of §3 to its nondegenerate quotient. The event $\mathcal S$ is contained in the zero-vector event there, giving $s_w\le3$.

Now suppose $c\ne0$ and an isotropic slice has $s_w>9$. Then $q_w=1$ or 2. In the latter case $r\ge4$ and both remaining spaces have dimension at least $r-1$ by their common intersection with this one at $c$. They are nonisotropic. Our chosen slice costs at most $3\cdot12$ in (2), and the two others cost at most $2\cdot18$, giving strictness.

For $q_w=1$ both remaining spaces are the full $W$, since the chosen line is $\langle c\rangle$. On the chosen slice $s_w\le18$ and $d_w\le12$ by the offset rank estimate of §2. On either other slice the contribution in (2) is at most 15. Indeed $s_w\le8$ and either $p_w\ge3$ or the nondegenerate qualification in §3 applies. The total is at most $48+30<81$.

## 6. Exceptional slices when the center is zero

Here “center” refers to $c=L(1,0)$. Suppose $c=0$. For an isotropic slice with $q_w=0$ we have $s_w=27$ and $d_w\le8$ by §2. The other two spaces are full, so $s_w\le6$ on those by homogeneity. Their separate contributions are at most nine by §3, whether $p_w=0$ or $p_w\ge3$. Thus the total is at most $54+8+18=80$.

If an isotropic slice has $q_w=1$, its cost is at most $3\cdot15$. Both other spaces have dimension at least $r-1$. For dimension two they are nonisotropic and cost at most nine by the homogeneous version of (3). For higher dimension they have $s_w\le6$. Equality at cost 18 would require $s_w=6$, $p_w=0$. Dimension at least four already gives $s_w\le27(2/3)^4<6$. In dimension three the restriction cannot vanish identically on the space since $r\le4$. If nondegenerate use §3, and otherwise the two homogeneous factors have combined support at least 24 when disjoint, giving $s_w\le3$. We get strictness again.

It remains to consider three slices all with $q_w\ge2$. Each satisfies (3) by homogeneity. Equality in (2) requires all three to be isotropic planes of dimension two, with $s_w=d_w=9$. Since each pair spans $W$ we then have $r=4$ and any two planes complementary. The three maps $B_w$ have the same kernel $H\subset V$. Indeed a vector in the kernel of any one is sent by the other two to opposite elements in disjoint planes. The marked tuples in $H$ affinely span $H$, since any extra affine condition would give a rank-three system with mass at most $8/27$.

For each slice, equality $d_w=s_w$ implies $L a'$ is constant on these tuples. Hence its linear part on $V$ kills $H$. As the maps $u\mapsto L(u\otimes(1,0))$ and $u\mapsto L(u\otimes(0,1))$ have kernel $H$ and complementary images (by changing basis in the span of the $l_w$), the two diagonal maps $D_{1w},D_{2w}$ preserve $H$. Already $D_{1w}$ has disjoint spectra on different indices by (3) of the [stationary construction](triple.md#1-a-neutral-end-with-three-representations). Indeed $1,gw,(gw)^2$ are rationally independent and the coefficient pairs are distinct. Spectral projections by polynomials in that diagonal matrix split $H$ into its separate triangle factors. But a homogeneous condition of codimension two split this way either removes one factor entirely or imposes a homogeneous scalar equation on each of two factors. The resulting mass is at most $1/9$, contradicting $s_w=9$.

This proves (2) and the theorem. The second-order comparison only uses the real shape of the tube and its conjugates. Integrality may still supply restrictions with a denominator chosen from the point.
