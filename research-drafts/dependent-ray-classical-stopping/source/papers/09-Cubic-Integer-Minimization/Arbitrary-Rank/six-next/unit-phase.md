# A cubic unit in the missing direction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026

The three norm coordinates of [the distance-three example, equations (F) and (G)](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/a287a95250421e1b79b304c22e329e15a4915141/research-drafts/algebraic-ray-optimization/obstruction.tex#L4-L31) admit no rational affine clocks in their original blocks. Section 11 of that paper rules out every affine functional with a strictly negative embedding budget. The three coordinates from *different* blocks in the first row of (13) below recover a unit in the fourth cubic field. Its embedding budget is zero. Five symmetric polynomials of degree at most four then force its complex phase into a finite set up to a power error. This supplies an effective last height with classical arithmetic, even for an isolated visit.

## 1. The arithmetic theorem

Let $K$ be a cubic number field with one real embedding. List its embeddings with the real one first and its conjugate pair next. Fix a real irrational $g$ with $g^3\in\mathbb Q$, any $h\in\mathbb Q$, a positive integer $M$, and $B_0>0$ rational. Denote by $u_i$ the three embeddings of $U\in M^{-1}\mathcal O_K$ and by $v_i$ the three embeddings of $V\in M^{-1}\mathcal O_K$ **multiplied after embedding by $g$**. Let $t\in g^2 M^{-1}\mathbb Z$.

**Theorem 1.** There is a computable upper bound for $|t|\ge 1$ whenever the two triples satisfy
\[
\begin{aligned}
 (u_0,u_1,u_2)&=(t+2h,0,0)+O(|t|^{-1/2}),\\
 (v_0,v_1,v_2)&=(t+h-1,-1,-1)+O(|t|^{-1/2}),
\end{aligned} \tag{1}
\]
with each error of modulus at most $B_0|t|^{-1/2}$. No disjointness assumption on $K$ and $\mathbb Q(g)$ is needed. The inputs include the field, the designated embeddings and $g$. The arithmetic step stays in the same fields for either sign of $t$.

The proof uses only computations over algebraic numbers, real elimination, the unit theorem and linear forms in logarithms. The latter step is the rank-one case of [the unit comparison used at rank five](https://github.com/eidetic-arithmetic/cubic-minimization-arbitrary-rank/blob/7cf798faa209b76d5890e51119883c3f58dd066f/rank-five/Deciding-Cubic-Integer-Minimization-in-Recession-Rank-Five.tex#L131-L173). For general background on bounded polynomial readings see [*All budgets on the mixed nonic frame*, §§2–5](../../../../research/relational-possibility/Arithmetic-Geometry-of-Independently-Dilated-Polytopes/Arithmetic-Renormalization/engines/E0-eid-category/cubic-stability-and-thermal-boundaries/All-Budgets-on-the-Mixed-Nonic-Frame.tex#L39-L114). That proof has a different center and uses separation by the trace of a constant. Here the norm of $U$ persists and a varying angle has to be excluded.

## 2. Six bounded readings

Sums indexed by $i,j,k$ without a condition run through the three cyclic orderings of $0,1,2$. Use the elementary symmetric functions $S_u,P_u,N_u$ and $S_v,P_v,N_v$ in orders one, two, three. Put
\[
 D_0=\sum_i u_i v_i,\quad D_1=S_u S_v-D_0,\quad
 L=\sum_{i,j,k}u_i u_j v_k,\qquad
 J=\sum_{i,j,k}u_i v_j v_k.
\]
Use six polynomials of $u,v,t$ as follows.
\[
\begin{aligned}
 n={}&N_u,\\
 r={}&-9h(h+1)S_u+6h\sum_i u_i^2+
 \tfrac32 h(3h-1)P_u-6htS_v\\
 &-\sum_i(u_i^3+v_i^3)-t^3-6N_v+3tD_0\\
 &+\tfrac32(h-1)\left(tD_1-\sum_{i\ne j}(u_i^2u_j+v_i^2v_j)\right),\\
 j_0={}&S_u+3P_u-3N_v-N_u S_u+tL
       -\sum_{i,j,k}u_i v_j v_k(v_j+v_k),\\
 j_1={}&(13-6h)S_v+2D_0+(8-3h)D_1-2t^2+
       \sum_{i\ne j}u_i^2v_j\\
 &+(10+3h)L-t P_v+2tJ-2N_v S_v
      -2\sum_{i,j,k}u_i u_j(u_i+u_j)v_k,\\
 z={}&tP_u-\sum_{i,j,k}u_i(v_j-v_k)^2,\\
 y={}&-t-P_v-J+tN_u-\sum_{i,j,k}u_i u_jv_k^2 .
\end{aligned} \tag{2}
\]

For lattice inputs these values lie respectively in
\[
 \mathbb Q,\quad\mathbb Q,\quad\mathbb Q,\quad
 g\mathbb Q,\quad g^2\mathbb Q,\quad g^2\mathbb Q \tag{3}
\]
with computably bounded denominators. In fact each polynomial is invariant under simultaneous permutation of the two embedding lists. In each of its monomials the number of $v$ factors plus twice the number of $t$ factors has fixed residue modulo three. Extract the appropriate power of $g$, then clear the known rational coefficients, denominators of $g^3$ and powers of $M$. Each sum over an orbit is a Galois-invariant algebraic integer.

Write $w^2=t$ using either square root, and introduce bounded complex variables by the exact equations
\[
 u=(t+2h+A/w,B/w,C/w),\qquad
 v=(t+h-1+D/w,-1+E/w,-1+F/w).
\]
Here $A,D$ are real if $t>0$ and purely imaginary if $t<0$. We have $C=\operatorname{sgn}(t)\bar B$ and $F=\operatorname{sgn}(t)\bar E$. Set
\[
 k=BC,\quad H=BF+CE,\quad R=EF,\quad s=B+C,
 \quad m=E+F,\quad X=B^2+C^2,\quad Y=E^2+F^2.
\]
On substitution all positive powers of $w$ cancel. The six constant terms are
\[
\begin{aligned}
 n_*={}& k,\\
 r_*={}&9h-27h^2-3(A^2-AD+D^2-BE-CF+2R)\\
 &-\tfrac32(h-1)(2As+X-Am-Ds-H+2Dm+Y),\\
 j_{0*}={}&3+3h-s(A-2D)-(1+3h)k+4H+Y+R,\\
 j_{1*}={}&3h-45+4As-2Ds+(8-3h)H+3X
                 +(10+3h)k+3Dm+2Y+11R,\\
 z_*={}&s(A-2D)-Y+2R+k+2H,\\
 y_*={}&-3-R+2k+H.
\end{aligned} \tag{4}
\]
For example the two cubic terms of $z$ containing $u_1$ combine to $u_1[t(u_0+u_2)-(v_0-v_2)^2]$, giving $B(A+C-2D+2F)$ in order zero. The corresponding term with $u_2$ gives $C(A+B-2D+2E)$. These allocate $t u_1u_2$ twice, so subtract $BC$, and the remaining term gives $-(E-F)^2$. The [exact check](check_phase.py#L61-L80) expands all six identities with $h$ indeterminate. Remainders are $O(|t|^{-1/2})$ uniformly on the given box by summing the absolute coefficients of the negative powers there.

The values (2) therefore lie in a computable finite list of tuples (3). For large $|t|$, $n$ is nonzero since $u_0$ is nonzero and $U$ is a field element. The next step works at *each* fixed tuple with $n\ne0$.

## 3. No moving phase

**Lemma 2.** Impose equality of (4) with a tuple from (3), $n\ne 0$, with the reality conditions above. Then $B$ has only finitely many possible values.

Indeed $k=n$ is nonzero rational. The equations for $y$ and
\[
 j_0+z=3+3h-3hk+6H+3R \tag{5}
\]
determine $H,R$. Thus $E=aB$, $F=bC$, with $a,b$ an ordering of the roots of
\[
 kx^2-Hx+R=0 .
\]
Since $C$ and $F$ carry the same sign upon conjugation, $b=\bar a$. Fix this ordering and put $C=k/B$. If infinitely many $B$ occur, the following equations hold identically as rational functions of $B$ once $A,D$ are obtained by division.
\[
\begin{aligned}
 s(A-2D)&=z+Y-2R-k-2H,\\
 3D(2s+m)&= j_1-4z-W,\\
 W&=3h-45+3X+6Y+(6+3h)k-3hH+3R .
\end{aligned} \tag{6}
\]
The first divisor $s$ has only two zeros. The second divisor $2s+m$ is identically zero only at $a=b=-2$. In that case $3X+6Y=27X$ is nonconstant and the second equation already bounds $B$ to a finite set. Otherwise remove the finitely many zeros of both divisors. The identity still to impose is $r_*=r$.

At $B=\infty$ the coefficients of $B$ in $D,A$ are respectively
\[
 d=-\frac{1+2a^2}{2+a},\qquad 2d+a^2 .
\]
Here $a=-2$ has already been handled by reality. The coefficient of $B^2$ in $r_*$, multiplied by $-2(2+a)^2/3$, gives
\[
 (a-1)^2(a^2+a+1)\bigl(2a^2-(h+1)a+8-2h\bigr)=0. \tag{7}
\]
In particular $a$ is rational or quadratic over $\mathbb Q$.

At $s=0$ we have $B^2=-k$, $C=-B$, so the numerator in the first equation of (6) becomes
\[
 z-k(a+b+1)^2. \tag{8}
\]
If $a\ne b$, the second divisor is nonzero there, so $D$ is regular. A pole in $A$ would give a double pole in $r_*$ with leading coefficient from $-3A^2$ alone. If $a=b$, the numerators of both equations at $s=0$ are real. The possible pole coefficients of $A,D$ in the parameter $s$ are real since $a$ is real, $k$ is rational, and $2+a\ne0$. The double pole would have leading coefficient $-3$ times the positive definite form $A^2-AD+D^2$ applied to this pair. In either case (8) vanishes. Since $z\in g^2\mathbb Q$ and the right side belongs to a field of degree at most two, this forces
\[
                 z=0,\qquad a+b=-1. \tag{9}
\]
We used that $g^2$ has degree three and $a,b$ lie in one field of degree at most two.

If $a=b$, then $a=-1/2$. Equation (7) gives $h=6$. The value $y=-3+(1-ab)k$ is rational and belongs to $g^2\mathbb Q$, so $y=0$ and $k=4$. At $s=0$ the data $(X,Y,H,R)=(-8,-2,-4,1)$ give $W=108$. Regularity of $D$ requires $j_1=108$, impossible in $g\mathbb Q$.

If $a\ne b$, the roots of $x^2+x+1$ have $ab=1$, giving $y=-3$, again impossible. The final quadratic of (7) therefore supplies the conjugate pair. By (9) it has $h=-3$, $ab=7$, hence $y=0$ and $k=-1/2$. At a zero of $2s+m$ we have
\[
 B^2=-k\frac{2+b}{2+a},\qquad C^2=-k\frac{2+a}{2+b}.
\]
Consequently $(X,Y,H,R)=(-1/2,1,1/2,-7/2)$ and $W=-54$. This time $s\ne0$. A pole in $D$ would have twice its principal part in $A$ by the first equation of (6). This gives a nonzero double pole in $r_*$ since $2^2-2+1=3$. Thus $j_1=-54$, impossible in $g\mathbb Q$. This proves the lemma, including both signs of the original height.

## 4. Effective stopping

Fix one of the finite tuples and a sign. Restrict the six complex variables to the closed box in (1) after multiplication by $w$, with the stated reality conditions. All data are real algebraic after taking real and imaginary parts. If the exact system (4) has no solution, the maximum absolute residual has an effectively positive minimum. Otherwise elimination lists a finite set of algebraic $B$ values by Lemma 2. For solutions of residual at most $\epsilon$ the distance of $B$ to this set is $O(\epsilon^c)$ for some computable $c>0$. Indeed the maximum distance on the compact approximate solution set is semialgebraic and tends to zero by compactness. Its one-variable Puiseux expansion gives such a power. Equivalently enumerate positive rational exponents, constants and small ranges, verifying by real elimination. Thus every sufficiently late point has
\[
 \left|\frac{u_1}{u_2}-\xi\right|\ll |t|^{-c/2}
 \tag{10}
\]
for some member of an effective finite set of algebraic phases $\xi$, since $C=\operatorname{sgn}(t)\bar B$ and $BC$ stays bounded away from zero.

The norm of $MU$ is the fixed integer $M^3 n$. Compute the finitely many generators modulo units of that norm by ordinary number-field algorithms, or balance their archimedean logarithms modulo a known unit and enumerate the resulting bounded box. After absorbing signs, $U=\lambda\varepsilon^j$ with a finite choice of $\lambda$, $\varepsilon$ a unit positive and greater than one at the real embedding, and $j\in\mathbb Z$. Large $|t|$ gives $|t|\asymp\varepsilon^j$ and $j\to+\infty$. The ratio $\rho=\varepsilon_1/\varepsilon_2$ is not a root of unity. Otherwise a positive power of $\varepsilon$ has coincident conjugates and by primality of the cubic degree is rational, contrary to its real size and unit norm.

For $\lambda_1\rho^j/\lambda_2\ne\xi$, the classical effective lower bound for a nonzero linear form in logarithms gives a lower bound $c_1(1+j)^{-c_2}$ in (10). One can take complex logarithms of $\rho$ and $\xi\lambda_2/\lambda_1$ and adjust by $2\pi i$ times an integer of size $O(1+j)$. See Baker and Wüstholz, *Logarithmic forms and group varieties*, J. reine angew. Math. **442** (1993), 19–62. Exact equality bounds $j$ by the height identity $|j|\,\mathrm h(\rho)=\mathrm h(\xi\lambda_2/\lambda_1)$ with $\mathrm h(\rho)>0$. Thus (10) gives a computable cutoff in both cases. This proves Theorem 1.

## 5. Regrouping a dependent triple

Let $\theta,\phi>0$ have rational cubes and generate a degree-nine field. Write $g=\theta\phi$ and $K=\mathbb Q(\theta/\phi)$. Then $K$ is cubic with one real embedding and $g\notin K$. Indeed $g$ and $\theta/\phi$ together recover $\theta,\phi$ by squaring and dividing the rational cubes, so their compositum has degree nine.

**Theorem 3.** Fix rational $a,b$ and a rational grid of bounded denominator in seven coordinates. Put $q=x$ and take $|q|\ge1$. There is an effective last height for all grid points satisfying
\[
\begin{aligned}
 y_1&=\theta(q+2ag),& z_1&=\theta^2(q+ag),\\
 y_2&=\phi(q+2ag),& z_2&=\phi^2(q+ag),\\
 y_3&=g(q-2bg),& z_3&=g^2(q-bg)
\end{aligned}\qquad +\ O(|q|^{-1/2}) \tag{11}
\]
for a supplied bound on each coordinate error. Arbitrary fixed rational translations are allowed. It suffices to have these readings as rational affine functions on another lattice, provided the original height is effectively bounded in terms of $|q|$.

To prove the assertion put
\[
 c=(a+2b)/3,\quad
 r=(\theta/g^2,\phi/g^2,1),\qquad
 l=(\theta^2/g,\phi^2/g,1). \tag{12}
\]
Both triples are rational bases of $K$, each a permutation of $1,\theta/\phi,\phi/\theta$ up to nonzero rational factors. Write $r_i^*,l_i^*$ for their trace-dual bases and regroup the coordinates as
\[
\begin{aligned}
 X^+&=(y_1,y_2,z_3+(2a+b)g^3),\\
 X^-&=(z_1,z_2,y_3).
\end{aligned} \tag{13}
\]
The correction is rational. For $c\ne0$ take
\[
 U=\frac{\sum r_i^* X^+_i}{c g^3},\qquad
 V=\frac{\sum l_i^* X^-_i}{c g^3},\qquad
 t=\frac{q}{cg},\qquad h=\frac ac.
\]
These lie on the required fixed grids. The vector $X^+$ has main term $g^2(q+2ag) r$. For $X^-$ it is $gq l+g^2(a l_0,a l_1,-2b)$. In either basis the matrix of conjugate trace-dual entries times the transpose of the matrix of conjugate basis entries is the identity. Moreover $l_2^*=1/3$ because $l_0,l_1$ have trace zero. Hence the $u$ main terms are $(t+2h,0,0)$ and the $v$ main terms are $(t+h,0,0)-(1,1,1)$. Errors retain their exponent. Theorem 1 applies.

For $c=0$ replace $c$ in the denominators by one. Now both $U$ and $V$ have nonreal conjugates of size $O(|q|^{-1/2})$ and real embeddings of order $|q|$. Their norms are bounded on fixed grids and nonzero at large height, so the complex conjugates of $U$ also have modulus $\gg |q|^{-1/2}$. The quotient $V/U$ lies on a fixed denominator grid in $K$ by the norm formula for inversion, and is bounded at every embedding. Enumerate the finite list. Its real embedding tends to $1/g$ with error $O(|q|^{-1})$, and $1/g\notin K$. This gives the cutoff. Clearing the denominators of translations and pullbacks proves the remaining assertions.

## 6. Thresholds and minima

Write $N_p(x,y,z)=x^3+p y^3+p^2 z^3-3pxyz$. Let $p_1=\theta^{-3}$, $p_2=\phi^{-3}$, $p_3=p_1p_2$ and $d=(1,\theta,\theta^2,\phi,\phi^2,g,g^2)$.

**Corollary 4.** On a rational polyhedron contained in the nonnegative orthant, for any rational affine lattice of full rank, exact minimization and arbitrary rational threshold tests are computable for
\[
 f=\lambda(N_{p_1}+N_{p_2})+\nu N_{p_3}
       +\tau(x y_3-y_1 y_2)+L+f_0, \tag{14}
\]
where each block uses $(x,y_i,z_i)$, $\lambda,\nu>0$ and $\tau$ are rational, and $L,f_0$ are arbitrary rational linear and constant terms. Fixed rational translates of the polynomial are allowed. Every bounded-below instance has effectively finite sublevels. The same proof works whenever the stationary line is a rational translate of (11) for a positive sum of these blocks, with any rational lower terms. The two equal weights in (14) are a sufficient way of producing that line.

For clarity, a rational translate of the polynomial may shift the domain off the orthant by fixed amounts. Work after translation with the shifted polyhedron, whose recession cone stays in the orthant. The leading cubic $C$ is nonnegative there and has just the positive zero ray $d$ by the arithmetic–geometric mean inequality in each block. Its Hessian is positive definite in the six coordinates transverse to $x$. Away from any open conical neighborhood of $d$ the leading cubic thus dominates all lower terms outside an effective box by compactness of the recession directions, or directly by real elimination. If the domain is bounded, or $d$ is outside its recession cone, this finishes the height argument. Every nonzero rational wall has strictly positive inward slope at $d$ when $d$ belongs to the recession cone, since its coordinates are rationally independent. Hence every point a bounded distance from the sufficiently late ray is then feasible.

Let $Q$ be the homogeneous quadratic term. A positive value $Q(d)$ closes a smaller neighborhood by growth, and a negative value gives unboundedness by rounding along the ray because $\nabla C(d)=0$. For (14), $Q(d)=0$. Write $X=qd+e$, $e_x=0$. The coefficient of $q$ is the positive definite quadratic in $e$ with constant term $L(d)$ and linear term $dQ_d(e)$. In the $i$th pair its quadratic part, before multiplication by the weight, is
\[
 3\theta_i^{-2} e_y^2-3\theta_i^{-3} e_y e_z
                    +3\theta_i^{-4} e_z^2,\qquad
 (\theta_1,\theta_2,\theta_3)=(\theta,\phi,g).
\]
The three linear $y$ coefficients are $\tau(-\phi,-\theta,1)$ and the $z$ coefficients vanish. Solving these three two-dimensional systems gives exactly the offset $e_*$ of (11) with
\[
 a=\frac{\tau}{9\lambda},\qquad b=\frac{\tau}{9\nu},
 \qquad \rho=L(d)-\frac{\tau^2g^2}{9}(2/\lambda+1/\nu).
\]
Here $\rho$ is the minimum of the coefficient of $q$. Thus with $y=e-e_*$ the exact expansion is
\[
 f(qd+e_*+y)=q\{\rho+\tfrac12 C''(d)[y,y]\}+f(e_*+y).
\]
If $\rho<0$, the continuous flow in direction $d$ is dense modulo the full lattice by rational independence, also after any translation and at arbitrarily late times. Approximating the offset line within a sufficiently small constant, then using the actual $x$ coordinate for $q$, gives unboundedness below. Otherwise the transverse term $\gg q\|y\|^2$ absorbs the cubic error $O(1+\|y\|^3)$ in a sufficiently narrow cone. A positive $\rho$ closes the cone. For $\rho=0$ a fixed sublevel implies (11) with effective width by this inequality. Theorem 3 closes it. All real bounds can be found by testing enlarging rational bounds by real elimination.

Test lattice feasibility first by linear integer arithmetic. In the bounded-below nonempty case take any feasible value as incumbent, bound that sublevel, and enumerate its finite lattice box to obtain the exact minimum and a point. The same argument with the supplied threshold decides strict and weak tests. For the final generalization one uses the given stationary line when $Q(d)=0$ and the coefficient has zero minimum. The other cases do not use the shape of the offset.

In particular $p_1=2,p_2=5,\lambda=\nu=\tau=1,L=z_3/3$ gives exactly (F), including its critical center (G), and $h=1$. In the terminology of the [ideal denominator test](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/a287a95250421e1b79b304c22e329e15a4915141/research-drafts/algebraic-ray-optimization/obstruction.tex#L145-L214), one may enumerate all hits for any fixed grid and width and take the maximum ideal denominator, or one for an empty set. This is a uniform-in-height constant computed by the phase argument. It supplies no small complexity bound in the input length.
