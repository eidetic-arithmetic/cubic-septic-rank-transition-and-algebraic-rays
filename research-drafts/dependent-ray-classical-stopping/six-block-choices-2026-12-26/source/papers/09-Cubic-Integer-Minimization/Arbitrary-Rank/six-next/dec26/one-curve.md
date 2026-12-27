# All surviving pairs live on one curve of genus at most one

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The height alternative](dense-curves.md#the-height-alternative) · [The earlier complete-frame theorem](../../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/engines/E0-eid-category/cubic-stability-and-thermal-boundaries/Uniform-Last-Heights-in-Complete-Algebraic-Frames.tex#L38-L61)

## The simultaneous conclusion

Keep the full projective block system, $n=3^s\ge81$, the grid and the notation of [the paired height theorem](dense-curves.md#the-height-alternative). In particular $Y_i$ are the conjugate coordinates, $u^i$ is the conjugate center at site $i$, $E$ is the normal closure of degree $2n$, and $H$ bounds the arithmetic data. The older [complete-frame proof](../../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/engines/E0-eid-category/cubic-stability-and-thermal-boundaries/Uniform-Last-Heights-in-Complete-Algebraic-Frames.tex#L55-L61) gives classical effective termination even for arbitrary field-basis directions and field-valued shifts. Its pair equations leave a compositum of quadratic covers and its cutoff is polynomial in the tube budget for fixed field, direction and shift. Here the dependence on **all coefficients** is at issue.

**Theorem.** There is an absolute computable $c$ such that every point of the sublevel with $x>H^{n^c}$ belongs to a **single computable curve** in the original coordinates, defined over $\mathbb Q$, geometrically integral and of degree $2n$. The same curve works for every such point. If the construction fails a required test there are no such points. The following statements all hold on its smooth projective normalization $C$.

1. $C$ has genus zero or one. Some two of the conjugate coordinates give a birational equation of bidegree $(2,2)$. Every $Y_i$ has degree two and pole divisor $2P_i$. The $n$ distinct points $P_i$ form one Galois orbit. These are all points at infinity.
2. For $j\ne i$, $Y_j(P_i)=u_j^i$. The original objective is constant on the curve, equal to a rational value **strictly above contact**.
3. In genus zero every pair has bidegree $(2,2)$. In genus one the subgroup from the paired theorem has order one or three. For a pair of distinct indices the bidegree is $(1,1)$ precisely when $P_i-P_j$ represents a point of order two in the Jacobian.
4. All pair equations, the birational presentation and the expressions for the $Y_i$ on it have degrees and coefficient bits polynomial in $n$ and $\log H$. The expressions require at most one polynomial in three variables per additional coordinate. There is no successive tower of degree-two extensions.

Consequently outside a polynomial bit box the possible objective values have cardinality **at most one**, uniformly in the data. Equivalently, after computing the possible exceptional rational level, all other levels up to the specified threshold have the polynomial bit bound. The curve assertion by itself does not give that bound on integral points of the exceptional level.

## One more coordinate in the norm

Use the [small coefficients and norm estimate](dense-curves.md#two-conjugate-coordinates-at-a-time) there. Increase the absolute exponent $c$ as needed throughout. In particular no nonzero polynomial of the polynomially bounded degrees and coefficient bits used below can vanish at any one $Y_i$, since that coordinate has a conjugate of size at least $x/2$.

Fix a pair of bidegree $(2,2)$ consisting of $0$ and one other index, renamed $1$. Such a pair exists by Galois transitivity. Write its absolutely irreducible equation over $E$ as $F(U,V)=0$, with $U=Y_0,V=Y_1$. For any third index $k$, use the interpolation space
$$
     A(U)+B(U)V+C(U)W+D_1(U)VW,\qquad W=Y_k,
                 \qquad \deg_U\le l=(n-9)/2 .
$$
Impose vanishing at the offset triples $(u_0^j,u_1^j,u_k^j)$ for all $j\notin\{0,1,k\}$. There are $4(l+1)>n-3$ coefficients, so a nonzero polynomial with small coefficients is computed by minors. The conjugate norm of its evaluation has absolute value at most
$$
                H^{n^{O(1)}} x^{2(l+2)-(n-3)}
                     =H^{n^{O(1)}} x^{-2}.
$$
This uses the three possible growing coordinates at their respective sites and one power $x^{-1/2}$ at every other site, each counted twice. Its denominator is small, so the evaluation is zero.

No nonzero polynomial of degree at most one in $V$, of the indicated sizes, vanishes at $(U,V)$. Otherwise its resultant with $F$ gives a forbidden one-coordinate equation. Thus $C+D_1V$ does not vanish there, and
$$
                       Y_k=-\frac{A+B V}{C+D_1 V}.                \tag{1}
$$
This gives every coordinate as a function on the normalization of $F$.

More generally any of the small polynomial identities used below which holds at the actual tuple holds identically on this curve after (1). Clear the denominators in (1) and take the resultant with $F$ in $V$ if the resulting polynomial is not divisible by $F$. This gives the same univariate contradiction. All substitutions here involve a bounded number of stages and at most polynomially many factors. Even products over all the coordinates use only polynomial degrees, and the logarithm of the number of summands from expansion is polynomial. This justifies the same small-height convention. In particular all the pair equations hold on the curve, and none of its coordinate functions can be constant, by the pair equations with $U$ and their irreducibility.

Each coordinate gives a degree-two map. Indeed any $Y_k$ with pair degree $(2,2)$ against $U$ already generates the whole quadratic extension of $E(U)$ together with $U$. With pair degree $(1,1)$ it generates $E(U)$ alone. In both cases the degree over $E(Y_k)$ is two. The genus is at most the arithmetic genus one of the bidegree $(2,2)$ model.

The construction is over $\mathbb Q$ in the original coordinates. To see this, a Galois automorphism permutes the coordinate readings in the same way as the marks. Apply it to the pair equation and the equations for (1), permuting indices accordingly. The new identities hold at the actual tuple and hence identically. None of the transformed denominators vanishes identically since it is nonzero at the tuple. Thus the curve parametrized by its two generating functions and (1) is invariant under this action. Changing back by the embedding matrix gives ordinary Galois descent. Since all input equations and the choices of nonzero interpolation polynomials can be computed before the point is supplied, the curve is common to all high visits.

## Double poles on every axis

For a pair with $U=Y_0$ and a second coordinate $V=Y_j$ of bidegree $(2,2)$ write
$$
                 A_2(V) U^2+A_1(V) U+A_0(V)=0,
                             \qquad v=u_j^0 .
$$
Here $A_2(v)=0$. If this root is simple then $V-v=O(H^{n^{O(1)}}/x)$, by the [simple-root estimate](dense-curves.md#the-restrictions-on-these-curves), which also applies to a pair of bidegree $(1,1)$. If it is double and $A_1(v)=0$ the **same** estimate holds. Indeed dividing by $U^2$ gives
$$
          |V-v|^2\ \le\ H^{n^{O(1)}}\bigl(|V-v|/x+1/x^2\bigr)
$$
since $V$ stays bounded by a small power bound and the nonzero leading coefficient is bounded away from zero in the same sense.

If this improvement held for all $j\ne0$ the original displacement $w=X-xd-a$ would be $O(H^{n^{O(1)}}/x)$, using the coordinate sum for $x$. The [rational gradient argument](dense-curves.md#the-restrictions-on-these-curves) excludes this. Hence for some pair there is a double root with $A_1(v)\ne0$. In its compactified equation, at $(1/U,V)=(0,v)$ the derivative in $1/U$ is nonzero. This is a smooth point and $1/U$ has order exactly two in the local parameter $V-v$. The pair is birational, so it accounts for the entire pole divisor of $U$ on the normalization. Write it as $2P_0$.

Every other paired projection containing $U$ has $(\infty,u_j^0)$ on its compactified image by the paired theorem. The image is closed by properness, and $P_0$ is the only point over infinity of $U$. Consequently $Y_j(P_0)=u_j^0$ for all $j\ne0$. Galois conjugation gives $P_i$ for every index and proves their distinctness. The degree of the image in the original projective coordinates is now $2n$, since the pole divisor of the affine linear system is $2\sum_i P_i$ and the map is birational.

The common linear subfield condition has a geometric description. Two degree-two functions generate the same rational function field exactly when they are related by a fractional linear map. On that map's source curve this requires both $P_i$ and $P_j$ to ramify in the same degree-two pencil. There are only two ramification points in genus zero and four in genus one by Riemann–Hurwitz. The coset sizes are powers of three, proving the asserted bounds. In genus one a line bundle of degree two has a two-dimensional space of sections, so $2P_i\sim2P_j$ is necessary and sufficient. This proves the torsion assertion.

## Only one objective value can escape the box

At $P_i$ the shared coordinate $t$ has a pole of order two. By the values of the other coordinates, in the original frame
$$
                        X=t d_i+a^i+w,\qquad w_0=0,
$$
where all entries of $w$ vanish to order at least one. Indeed the nonshared conjugate-axis entries have their required values, and the remaining difference is fixed by the sum condition. The conjugate stationary expansion $f(X)=t q_i(w)+f(a^i+w)$ is regular there. These are all possible poles, hence $f$ is constant on the curve and rational by descent. Its value can be found by rational polynomial arithmetic on (1) and $F$.

Finally at an actual real point there are bounds
$$
       q(w)\ge H^{-n^{O(1)}}\|w\|^2,\qquad
       |f(a+w)-f(a)|\le H^{n^{O(1)}}\|w\| .
$$
If $f(X)\le f(a)$, comparison in the same expansion would again give the excluded $O(H^{n^{O(1)}}/x)$ width. Thus the constant is strictly above contact. All stated conditions are effective algebraic tests on the input presentation, with the height conclusion whenever one fails.
