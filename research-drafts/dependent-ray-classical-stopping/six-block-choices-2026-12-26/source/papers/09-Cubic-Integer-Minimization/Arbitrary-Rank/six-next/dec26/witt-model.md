# A four-equation model for the exceptional curve of genus one

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The exceptional curve](one-curve.md#the-simultaneous-conclusion) · [Integral estimate](witt-affine.md#the-integral-estimate) · [The genus-zero estimate](witt-binary.md#the-odd-orbit-on-a-curve-of-genus-zero) · [Checks](check_witt_affine.py)

## The full projective system

**Theorem.** Keep the neutral full projective radical system with arbitrary positive rational weights, $n=3^s\ge81$, the grid and the height convention of [the paired height alternative](dense-curves.md#the-height-alternative). There is an absolute computable $c$ such that every point of the given sublevel satisfies
$$
                         \|X\|_\infty\le H^{n^c}.
$$

By [the real estimate](dense-curves.md#two-conjugate-coordinates-at-a-time) we need only bound the shared coordinate $x$. Above the cutoff in [the common-curve theorem](one-curve.md#the-simultaneous-conclusion), the normalization has genus zero or one. The [binary estimate and descent](witt-binary.md#the-odd-orbit-on-a-curve-of-genus-zero) settle genus zero. We prove the remaining assertion here.

Throughout this proof write $C$ for the normalization in genus one and $D=\sum_i P_i$ for the reduced pole divisor. The marks form a single orbit of degree $n$. Use the [smallness convention](dense-curves.md#two-conjugate-coordinates-at-a-time). In particular, a small integer has logarithm of absolute value at most $n^{O(1)}\log H$ when nonzero. All exponents below are absolute and computable.

We construct a smooth model
$$
                 [T:B:C_1:C_2]=[1:b:c_1:c_2]\in\mathbb P^3
$$
with three small rational polynomial functions of the original coordinates, integral on the grid, and four integral equations $F_j$ of degree $d=2n^2+1$. Their coefficients and the integer $R$ excluding bad primes in [the integral estimate](witt-affine.md#the-integral-estimate) are small. It is important that the number of variables and equations stays bounded as $n$ increases.

## A pencil and two more readings

Write $R_m=H^0(C,\mathcal O_C(mD))$. The space $R_1$ has a small rational basis represented by polynomials of degree at most two in the original coordinates. Indeed [the tree construction](pole-interpolation.md#functions-of-every-required-pole-order) gives $n-1$ functions with at most simple poles independent modulo constants. Together with one they exhaust $R_1$ by Riemann–Roch. For the rational basis, impose the pole conditions on all rational quadratics and take independent restrictions, using [the pair presentation](one-curve.md#one-more-coordinate-in-the-norm) and the local series calculations in the tree construction. These are rational linear systems of polynomial size and coefficient bits. The same construction gives a small basis of $R_2$. Multiply the first basis by a common small integer so that all its functions are integral on the grid.

Take any nonconstant basis function $b$. A nonconstant rational member of $R_1$ has a simple pole at every mark by transitivity, so $[1:b]$ is a base point free pencil of degree $n$. The full $R_1$ separates points and tangent directions, since subtracting any divisor of degree two from $D$ leaves positive degree. We use this to choose small integral linear combinations of our basis.

Choose $c_1$ separating all points of one unramified finite fiber of $b$ and with distinct values of $c_1/b$ at the $n$ marks. These are $O(n^2)$ proper linear exclusions. An unramified fiber can be chosen with integral parameter between zero and $2n$ by Riemann–Hurwitz. The plane projection $[1:b:c_1]$ has degree-$n$ image and is birational. Indeed its image meets a line in at least $n$ distinct points, and the image degree times the degree of the map is $n$. The homogeneous equation of the plane image can be made monic of degree $n$ in $C_1$, since the center $[0:0:1]$ is absent. Its discriminant in $C_1$ is nonzero, of degree $n(n-1)$ in $T,B$, and does not vanish at infinity by the distinct ratios. Off these finitely many bad fibers the plane model is smooth and the map separates points and tangent directions.

Choose $c_2$ separating the distinct points in each bad fiber, with nonzero differential at each ramification point of $b$. These are $O(n^4)$ proper linear exclusions by the same separation property. We can also require linear independence of the four sections. In each choice the integer coefficients can be taken between zero and the number of excluded hyperplanes, since a product of that many nonzero linear forms cannot vanish on the whole grid. This gives an embedding, by separation of points and tangent directions. It has degree $n$, and $T=0$ cuts $D$ transversely with each of the other coordinates nonzero there. The choices and the checks are effective by polynomial arithmetic on the pair model.

## A free graded algebra and a degree bound

Let $A=\mathbb Q[T,B]$, $S=A[C_1,C_2]$ and $\mathcal R=\bigoplus_{m\ge0} R_m$. The map $S\to\mathcal R$ from the embedding has kernel $I$. As a graded $A$-module,
$$
              \mathcal R\simeq A\oplus A(-1)^{n-2}\oplus A(-2).
                                                                    \tag{1}
$$
In fact the Koszul sequence for $T,B$ on $C$ gives $R_m=T R_{m-1}+B R_{m-1}$ for $m\ge3$ by $H^1(C,\mathcal O_C((m-2)D))=0$. The dimensions of the quotients by these two sections are $1,n-2,1$ in degrees zero, one and two, by the same sequence and Riemann–Roch. Lift bases of these quotients. The resulting generators are free by the Hilbert function $\dim R_m=mn$ for $m>0$. The choices use only the small bases already obtained. The products in this free basis are small by computing the identities through degree four on the pair chart. Thus the algebra and the map from $S$ have small rational structure constants.

For
$$
                         L=2n^2
$$
the map $S_m\to R_m$ is onto for $m\ge L$. To prove this, map the free $A$-module with generators the monomials $C_1^i C_2^j$, $i+j\le n-1$, to (1). On the projective line of the pencil the map is onto on every fiber. The fiber is a length-$n$ scheme in the affine plane of the two remaining coordinates after trivializing by $T$ or $B$. Its coordinate algebra is generated by those two coordinates by the embedding. The spans of monomials up to a given degree strictly increase until they span the algebra, so degree $n-1$ suffices. The maximal minors therefore have no common projective zero. They have degrees at most $q=n(n-1)$, and by adjugates each minor times $\mathcal R$ is in the image. Degree-$q$ multiples of the minors contain two coprime binary forms of degree $q$, by choosing a second form avoiding the finitely many roots of a first. Those two generate all binary forms in degrees at least $2q-1$. Since the largest basis shift in (1) is two, the assertion follows.

We will also use the recurrence
$$
                   I_m=S_1 I_{m-1}\qquad(m\ge L+2).              \tag{2}
$$
Write a relation as a sum of the four variables times forms of degree $m-1$. Modulo $S_1 I_{m-1}$, the coefficients of $C_1,C_2$ can be written as $T,B$ combinations, by (1) and surjectivity in degree $m-2$. We are reduced to $T U+B V$. In the free $A$-module, the two coefficients of this relation are $B w,-T w$ for some $w\in R_{m-2}$. Lift $w$ to $S_{m-2}$ to get (2). Consequently $I_d$ generates the projective ideal sheaf for $d=L+1$.

## Four forms and one rank test

Four general forms of $I_d$ generate the ideal sheaf of $C$. Outside $C$, simultaneous vanishing at a fixed point has codimension four in the parameter space of quadruples, exceeding the dimension three of the points. On $C$, failure to span the two-dimensional conormal fiber at a fixed point has codimension three, exceeding the dimension one of $C$. This proves the claim by incidence and Nakayama's lemma.

For any such quadruple, multiplication from degree $3d$ gives
$$
                   \sum_{j=1}^4 F_j S_{3d}=I_{4d}.               \tag{3}
$$
Here are details ensuring an explicit degree in this assertion. In the sheaf Koszul complex of the four forms write $Z_i,B_i,\mathcal H_i$ for cycles, boundaries and homology. Along $C$ two generators give a regular sequence locally, and the others can be eliminated by row operations. Thus $\mathcal H_i=0$ for $i>2$, $\mathcal H_2$ is supported on $C$, and
$$
        \mathcal H_1=\ker(\mathcal O_C(-d)^4\to I_C/I_C^2)
$$
is a rank-two bundle on $C$, where $I_C$ is the ideal sheaf. The conormal determinant equals $\mathcal O_C(-4)$ by adjunction and the trivial canonical bundle. Hence $\det\mathcal H_1=\mathcal O_C(4-4d)$. By duality
$$
    H^1(\mathcal H_1(4d))^*
       =H^0(\mathcal H_1^*(-4d))
       =H^0(\mathcal H_1(-4))=0
$$
using the injection into four negative line bundles. Moreover $Z_3=B_3\simeq\mathcal O(-4d)$, so $H^3(Z_3(4d))=0$. The exact sequences for cycles and boundaries, using vanishing of intermediate cohomology of line bundles on $\mathbb P^3$, give successively
$$
   H^2(B_2(4d))=H^2(Z_2(4d))=H^1(B_1(4d))=H^1(Z_1(4d))=0 .
$$
This proves (3) by the sequence terminating in $I_C(4d)$.

Use (3) as a rank test. The matrix of $S_m\to R_m$ at all degrees used here has small coefficients. Indeed iterating the fixed multiplication table for $O(n^2)$ factors uses a common denominator to that power and at most $(n^{O(1)})^{O(n^2)}$ summands per coefficient. All matrix sizes are polynomial, since $S$ has four variables. Minors therefore give a small integral basis over $\mathbb Q$ for $I_d$. Some rank-$\dim I_{4d}$ minor for (3) is a nonzero polynomial in the coefficients of four combinations of this basis, of degree at most $\dim I_{4d}$. Choose integer parameters bounded by that degree with the minor nonzero. This gives four small integral $F_j$. By (2), equality holds as in (3) at every degree $m\ge4d$ with multipliers of degree $m-d$.

## Good reduction with a small exclusion integer

Clear the finitely many denominators of the table (1), of the map from $S$ and of the basis choices. Work over the localization of $\mathbb Z$ obtained by inverting their product and two nonzero maximal minors, for $S_L\to R_L$ and (3). All these integers are small. The algebra (1) is free over the localized pencil ring by construction, with the identities of the table valid over this localization. Surjectivity at degree $L$ propagates to higher degrees by (1). The free-module proof of (2) holds over this ring and after base change. Equality (3) also persists, since the chosen minor gives a direct summand of the full kernel rank and the map to $R_{4d}$ splits. Thus the projective scheme defined by the four forms equals $\operatorname{Proj}\mathcal R$ over the localization and after every base change there.

This is a finite flat scheme of degree $n$ over the projective line of the pencil, by (1) on its two charts. In particular it is flat over the localization. Over each geometric residue field its direct image of the structure sheaf is
$$
             \mathcal O\oplus\mathcal O(-1)^{n-2}\oplus\mathcal O(-2).
$$
Consequently it has $h^0(\mathcal O)=h^1(\mathcal O)=1$. Twisting the displayed bundle by $m$ recovers the sections of $\mathcal O(m)$ from the degree-$m$ part of (1) for $m\ge0$. This verifies the required restriction map and kernel at $m\ge4d$.

It remains to preserve smoothness and the properties at infinity. In characteristic zero the four forms have no common projective zero with all two-row minors of their Jacobian in the three columns $B,C_1,C_2$. This holds on the affine chart by smoothness and at infinity by transversality. Also for each $Z\in\{B,C_1,C_2\}$ they have no common zero with $T,Z$. For each of these tests use the forms in the test and their multiples to degree $2d$. The resulting system has no base points, so four general members have no common projective zero by incidence. They form a homogeneous regular sequence in four variables. Its Hilbert series gives vanishing of the quotient in degrees greater than $4(2d-1)$. Hence multiplication by the entire test system spans degree $8d$, certified by one nonzero maximal minor of polynomial size and small entries. Invert these finitely many additional minors. The same tests hold at every remaining prime. The curve fibers are pure of dimension one by finite flatness, so the rank test gives smoothness and transverse infinity there. They are connected of genus one by the cohomology above.

Take $R$ to be the absolute value of the product of all the integers inverted, clearing rational denominators in the minors. This is a positive small integer. This proves all the hypotheses of [the integral estimate](witt-affine.md#the-integral-estimate) with $d=2n^2+1$.

## Returning to the original coordinate

At an actual high visit the readings $b,c_1,c_2$ are integral and satisfy the four equations. The estimate gives
$$
             \log\max(1,|b|,|c_1|,|c_2|)\le n^{O(1)}\log H
$$
since $k=4(16d+8)$ and $B_4$ is polynomial. To recover $x$, recall $x=\sum_i Y_i\in R_2$. The monomials of degree at most $5n$ in $b,x$ lie in $R_{10n}$ and outnumber its dimension $10n^2$. A nonzero rational relation with small coefficients follows by the pair presentation and minors. Divide by the content in $\mathbb Q[b]$ of this polynomial in $x$, retaining small coefficients by the [factor bound](dense-curves.md#a-common-curve-of-small-degree). The identity still holds on $C$ since $b$ is nonconstant, and the polynomial cannot specialize to the zero polynomial at any rational value of $b$. The univariate root bound now gives the required estimate on $x$ and proves the theorem.

## All ranks from two and the cost of minimization

The bound holds for **every** full projective system of ternary rank $s\ge2$. For $s=2,3$ the number of neighbors is at most twelve. Apply [the two-block estimate](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) and absorb the fixed exponents into $n^c$. This small-rank step uses OpenAI's joint prime count. Rank one is outside this argument.

Allow a full-rank rational affine lattice and rational polyhedral cuts within the nonnegative orthant. On the two neutrality promises, [the incumbent and grid argument](dependent-complexity.md#from-a-local-height-to-the-optimizer) gives a finite attained minimum whenever feasible. If $L$ is the explicit binary input length, the incumbent, the common denominator and all coefficients use $O(L)$ bits. Since $n=O(L)$, the resulting bound is polynomial in $L$ for every optimizer and for every point in a supplied sublevel. Both threshold tests belong to $\mathsf{NP}$. The value and lexicographically first optimizer, including an empty status, are in $\mathsf{FP}^{\mathsf{NP}}$. Parity for a promised integer minimum belongs to $\mathsf P^{\mathsf{NP}}$.
