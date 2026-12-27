# A polynomial bit bound for binary forms and the curve of genus zero

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The common curve](one-curve.md#the-simultaneous-conclusion) · [Height convention](dense-curves.md#two-conjugate-coordinates-at-a-time) · [Checks](check_witt_binary.py)

## A fixed number of coordinates and two Witt slots

We use Anthropic's [integer prime vanishing theorem](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/AbcOverRationals/RationalAbcTheorem.lean#L32-L33), `Arithmetic.AbcPolynomialMethod.cardConditionArithmetic_2`. Here is its specialization and the precise dependence needed below. For any fixed positive integer $a$, take at most $a$ integer coordinates $x_i$, at most $a$ integral polynomial equations $\rho_j(x)=0$, Witt length two, one stage and one multiplicative input $\pm x_b>0$. Write $h(z)=\log\max(1,|z|)$. Set $k\ge\max(3,a)$ integral. The bound is the following polynomial in $k$.
$$
\begin{aligned}
 b&=1000 k^8, & c&=30a, & E_*&=(2b+2)^{16}, & D_*&=(2b+2)^{36c+30},\\
 r&=2\left\lfloor\sqrt{\lfloor\log_2(12c)\rfloor+1}\right\rfloor+3,
 & S&=4\cdot 2^{12cr^2}\big(1024r^2(2c)^4 E_*^4\big)^{2c},\\
 u&=(D_*+1)S^2, & L&=\big((100u^3)^{200}3^{400}\big)^{530\cdot2262},\\
 B_a(k)&=\big(10^4 k^8\big((L+1)D_*+1\big)\big)^2 .
\end{aligned}                                                     \tag{1}
$$
Indeed the [uniform budget](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean#L38-L42) gives both thresholds equal to $B_a(k)$. Substitute $(a,1,2,k)$ in [towerConstantsSize](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/TowerConstants/DepthCondition.lean#L6-L13) with its [inner function](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/TowerConstants/AbcStatementTowerCondition.lean#L6) and [outer change of arguments](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/AbcOverRationals/TripleLogb.lean#L20-L22). The [width exponent](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/ResidueGeometry/ResidueBoundAssembly/DisjointUnion.lean#L15) at two equals $84\cdot 2+94+2000$ by [the maximum formula](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/MultiPrimeLifting/CastOfNatExpLog.lean#L6). In particular, for $a=3$ the degree of (1) in $k$ is
$$
  2\big(8+8\cdot3270+8(3270+16\cdot1440)\cdot600\cdot530\cdot2262\big).
$$

Suppose $J\ge B_a(k)$, $h(x_i)\le\tau_i J$ with $0\le\tau_i\le1/4$, and the equations have total degrees at most $k$ and each coefficient has $h\le J/B_a(k)$. Take an integer $0\le g\le k$ and $\gamma\ge0$ with
$$
             \gamma+1/k\le g h(x_b)/J.
$$
For any nonzero integer $M_*$ with $h(M_*)\le k J$, there is a prime $p>k$ not dividing $M_*$ with the following property.

Work over $\overline{\mathbb F}_p$, using two Witt slots $X_{i0},X_{i1}$ for each variable $X_i$. Give them degrees $1/p,1$ respectively, called normalized degrees. The $\tau$-degree uses those degrees multiplied by $\tau_i$. Write $(r_{j0},r_{j1})=\rho_j(X)$ evaluated by the Witt ring laws with integer constants. Every polynomial $F$ of normalized degree at most $k$ and $\tau$-degree at most $\gamma$ admitting an identity
$$
       F=X_{b0}^{gp} A + \sum_j(r_{j0}^p A_j+r_{j1} C_j)         \tag{2}
$$
with each multiplier of normalized degree at most $k$ vanishes at the Witt vectors of the integers $x_i$.

For clarity, the [criterion and the one-stage null space](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/SubspaceAuxiliaryPolynomial/RulesDep.lean#L78-L101) give this directly. The subspace `submoduleInProof_15` contains the evaluations of both the $p$th power of slot zero and slot one of each equation, since both have normalized degree one before substitution. The degree convention and evaluation are [here](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/WittCoordinatePolynomials/DepRestrictSupport.lean#L26-L47) and [here](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/WittCoordinatePolynomials/DepRestrictSupport.lean#L62-L95). The [multiplicative map](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/DerivativeIdealElimination/GrpOver.lean#L17-L18) sends the chosen signed variable to $\pm X_{b0}^p$. The pairwise coprimality condition is empty. Thus (2) lies in the prescribed product subspace and the two degree conditions give the intersections in the definition of `null`.

## A binary estimate uniform in the degree

**Theorem.** Let $\Phi(X,Y)$ be an integral squarefree binary form of degree $d\ge9$, nonzero at both coordinate points. For integers $x,y$ write $T=\max(|x|,|y|)$ and suppose $z=\Phi(x,y)\ne0$. Put
$$
 b_0=\lfloor\sqrt{8d+1}\rfloor,\qquad k=(100d)^4.
$$
Then
$$
 \log T\ge B_3(k)(1+\log\|\Phi\|_1)
   \quad\Longrightarrow\quad |z|>T^{d-b_0-1/2}.                  \tag{3}
$$
Here $\|\Phi\|_1$ is the sum of absolute values of the coefficients. In particular the exponent on the right is positive since $8d+1<d^2$ for $d\ge9$. The bit cutoff is polynomial in the degree and input bit size. We use only two generators for the vanishing conditions. One already pays a full power of the form value, and we square the other to handle the carry.

Suppose the conclusion fails. Interchange the variables if needed to have $|y|=T$. Use the criterion above with variables $X,Y,Z$, equation $\Phi(X,Y)-Z=0$, multiplicative input $\pm Y$ with positive value, and
$$
 K=100d^2,\quad g=K-b_0,\quad J=8d\log T,\quad
 (\tau_X,\tau_Y,\tau_Z)=\frac{(1,1,d-b_0-1/2)}{8d},\quad
 \gamma=\frac g{8d}-\frac1k.
$$
For $f(t)=\Phi(t,1)$ take $M_*=yz\operatorname{lc}(f)\operatorname{disc}(f)$. The determinant bound on the resultant of $f,f'$ gives $h(M_*)\le(d+1)\log T+2d\log(d\|\Phi\|_1)\le kJ$. The remaining size conditions follow at once from the hypotheses and the assumed upper bound on $|z|$. Fix a prime given by (2). The reduction $f_0$ has $d$ distinct roots, and $t_*=x/y\bmod p$ is none of them.

### An auxiliary polynomial nonzero at the chosen point

In temporary weights $\operatorname{wt}(t)=1$, $\operatorname{wt}(u)=2p$, write
$$
 f((t,u))=(f_0(t),f_1(t,u)),\quad
 f_1=f_0'(t)^p u+\eta(t),\qquad \deg\eta\le dp.
$$
For the derivation $\partial=\partial_t-t^{p-1}\partial_u$ we have
$$
             \partial f_1=-f_0^{p-1}f'_0,\qquad \partial^p=\partial_u.
                                                                    \tag{4}
$$
The first identity follows by differentiating the second ghost equation $f(t)^p+p\widetilde f_1=f(t^p+pu)$ over the integers, dividing by $p$ and reducing. The second follows since $\partial^p$ is a derivation, kills $t$ and sends $u$ to $-(p-1)!=1$.

Let $I=(f_0^p,f_1^2)$. The quotient by $I$ has dimension $2dp$. Indeed modulo $f_0^p$ the coefficient of $u$ in $f_1$ is a unit, so we can use $f_1$ as the variable. Only its constant and linear coefficients survive, both taken modulo $f_0^p$. Let $l$ be the smallest integer for which
$$
                     \sum_{j=0}^{\lfloor l/(2p)\rfloor}(l-2pj+1)>2dp.
$$
There is room to differentiate. Put $L_*=(d-1)(1+2d)b_0$. Then
$$
 l\le b_0p-L_* .
$$
Indeed $\sum_{j\ge0}\max(0,b_0-2j)\ge(b_0^2+2b_0)/4\ge2d+1/4$ since $(b_0+1)^2>8d+1$. Subtracting $L_*$ in the terms costs at most $(b_0+1)L_*<p/4$ since $p>k$. Take a nonzero polynomial $B\in I$ of weight at most $l$ by the dimension count. Its degree $m$ in $u$ satisfies $1\le m\le b_0/2$, since a polynomial in $t$ alone would be divisible by $f_0^p$, of degree $dp>l$.

Take the determinant $W(t)$ of the coefficient rows of $B,\partial B,\ldots,\partial^m B$ in $1,u,\ldots,u^m$. This determinant is nonzero. Otherwise at the first dependence over $\overline{\mathbb F}_p(t)$ the preceding rows would span a $\partial$-stable space of dimension at most $m$. By (4) it would contain all $\partial_u^j B$, $0\le j\le m$, which are independent since $m<p$. Furthermore
$$
                   \deg W\le\sum_{j=0}^m(l-2pj)\le2dp,
$$
by the weight bound and minimality of $l$ applied at $l-1$.

For all $i\ge0$ one has $f_0^i\partial^i B\in I$, by induction using $f_0\partial I\subseteq I$ from (4), since $f_0\partial(f_1^2)=-2f_0^p f'_0 f_1$. At each root of $f_0$, change coefficient columns to powers of $u+\eta/f'_0{}^p$. This is a determinant-one operation over the local ring. In row $i$ the first and second entries vanish to order at least $p-i$ each, since both are zero modulo $f_0^p$ before removing the factor $f_0^i$. Hence $W$ has order at least $2p-2m$ at each of the $d$ roots, leaving order at most $2dm<p$ at $t_*$. Ordinary differentiation of such a determinant gives the sum obtained by applying $\partial$ to one row at a time. The extra simultaneous action of $-t^{p-1}\partial_u$ on coefficient rows contributes zero by its zero trace. Therefore some determinant formed from rows $\partial^j B$, $j\le m+2dm$, is nonzero at $t_*$. The specialized rows span the polynomials through degree $m$ in $u$.

In particular at the actual two-slot Witt ratio $X/Y=(t_*,u_*)$ one of those rows is nonzero. Thus
$$
       A=f_0^j\partial^j B\in I,\qquad A(t_*,u_*)\ne0,
       \qquad\operatorname{wt}(A)\le l+(d-1)(1+2d)m\le b_0p.    \tag{5}
$$
The last inequality uses $p>k$.

### Gaining a full slot of the form value

Use an expression
$$
                A=f_0^p A_0+f_1^2 A_2         \tag{6}
$$
in which both products have weight at most $(b_0+2)dp$. Indeed express $A$ modulo $f_0^p$ in the variable $f_1$ as before. Lift the coefficients to degree below $dp$ in $t$, taking the constant and linear coefficients zero. There are no powers beyond $m$, and $f_1$ has weight at most $(d+1)p$. Thus the lifted sum defining $f_1^2 A_2$ has weight at most $dp+m(d+1)p$. Subtract and divide by $f_0^p$ for the remaining term.

Invert $Y_0$ and put $(t,u)=X/Y$ and $(v,w)=Z/Y^d$ in the Witt ring. Give $v,w$ weights $d,(d+1)p$. Write $C_p(a,b)=(a^p+b^p-(a+b)^p)/p$ as an integral polynomial reduced modulo $p$. If $r=\Phi(X,Y)-Z$, then
$$
\begin{aligned}
 f_0^p-v^p&=r_0^p/Y_0^{dp},\\
 f_1-w+C_p(f_0,-v)&=r_1/Y_0^{dp}-dY_1 r_0^p/Y_0^{(d+1)p}.
\end{aligned}                                                    \tag{7}
$$
These follow from $r=Y^d(f(X/Y)-Z/Y^d)$ and $p$ odd. In (6) replace the displayed generators $f_0^p,f_1$ by $v^p,w-C_p(f_0,-v)$, leaving the multipliers fixed. Each product then contains $v^p$ or $w$, except possibly terms from $C_p^2$. These have factors $f_0^a v^{2p-a}$. If $a\ge p$ replace one $f_0^p$ by $v^p$ again. Call the result $R$. Every term now contains $v^p$ or $w$.

Set $F=Y_0^{Kp}R$. It is a polynomial and admits (2) with distinguished term
$$
           Y_0^{gp}\left(Y_0^{b_0p}A(t,u)\right).
$$
Here are the denominator and degree bounds. The substituted expressions are
$$
 t=\frac{X_0}{Y_0},\quad
 u=\frac{X_1}{Y_0^p}-\frac{X_0^pY_1}{Y_0^{2p}},\quad
 v=\frac{Z_0}{Y_0^d},\quad
 w=\frac{Z_1}{Y_0^{dp}}-\frac{dZ_0^p Y_1}{Y_0^{(d+1)p}}.
$$
Each denominator exponent is at most the temporary weight. The same bound applies to (7) including its right sides, taking weights $dp$ and $(d+1)p$ respectively. Each difference of products is expanded one factor at a time. Thus the weight bound in (6) suffices to clear all denominators in the congruence, and $K\ge(b_0+2)d$. For the distinguished multiplier use (5). Giving the $X,Y,Z$ slots their normalized degrees times $1,1,d$ respectively, the expressions for $t,u,v,w$ are homogeneous of degree zero. Hence $F$ has degree $K$ and all multipliers have degree at most $K$, also bounding their ordinary normalized degrees. Every term of $F$ has at least one normalized degree in the $Z$ slots. Its $\tau$-degree is therefore at most
$$
               (K-b_0-1/2)/(8d)\le\gamma.
$$
Now (2) forces vanishing at the integer input. There the equations hold in the Witt ring and $Y_0\ne0$, so (5) gives the contradiction, proving (3).

## The odd orbit on a curve of genus zero

**Corollary.** For the full projective block system with arbitrary positive rational weights, $n=3^s\ge81$, the alternative of genus zero in [the common-curve theorem](one-curve.md#the-simultaneous-conclusion) gives $\|X\|_\infty\le H^{n^c}$ with an absolute computable $c$.

Use [the small-element convention](dense-curves.md#two-conjugate-coordinates-at-a-time). We can restrict to visits above the earlier cutoff, enlarging it by any fixed polynomial bit bounds below. In particular the actual point gives a rational point of the smooth model. Indeed it is smooth on the generating pair chart and all conjugate rational expressions are defined there by [the resultant argument](one-curve.md#one-more-coordinate-in-the-norm). They give the same readings in the original coordinates and identify a unique point.

Here is a small rational parameter constructed independently of this point. Over $E$ the pair equation is $F_2(U)V^2+F_1(U)V+F_0(U)=0$ with $U=Y_0$. Write its discriminant as $S(U)^2 q(U)$ with $q$ squarefree, including a constant factor. The quadratic cover by $U$ has exactly two branch points by Riemann–Hurwitz. One is infinity by [the double pole](one-curve.md#double-poles-on-every-axis), so $q$ is linear. Thus $t=(2F_2 V+F_1)/S$ satisfies $t^2=q(U)$ and parametrizes the curve over $E$. All the $Y_i$ are small rational functions of $t$ by substitution. The marks $P_i$ are $E$-rational since each is the unique pole of its $Y_i$, so their parameters are small by factorization. Make all of them finite by replacing $t$ by $1/(t-b)$ for a suitable integer $0\le b\le n$.

Each conjugate $\sigma t$ is a fractional linear function of $t$ with small coefficients. To compute it, permute the $Y_i$ in the defining expression and substitute their small rational functions, then cancel common factors. Let $D=\sum_i P_i$, $m=(n-1)/2$ and $Q(t)=\prod_i(t-t(P_i))$. The rationally defined line bundle $\mathcal O(D)\otimes\omega_C^{\otimes m}$ has degree one. Its sections over $E$ have basis
$$
                    (dt)^m/Q(t),\qquad t(dt)^m/Q(t),
$$
as is seen at the finite points and at infinity, where the first section has order $n-2m=1$. The Galois actions on this basis are small matrices, by substitution of the fractional linear maps and their derivatives. This uses products of $O(n)$ small factors in one variable. The invariant sections have rational dimension two by Galois descent. Expanding invariance in the radical basis gives a rational linear system with $4n$ unknowns and $O(n^2)$ rows of polynomial bit size. Minors give a small basis. Its ratio $t'$ is a degree-one parameter over $\mathbb Q$ with small coefficients over the original chart.

The values $\alpha_i=t'(P_i)$ form one orbit of degree $n$, disjoint from zero and infinity. Form the primitive integral binary form
$$
                  \Phi(R,S)=c_0\prod_i(R-\alpha_i S).
$$
Its coefficients are small by the common denominator and conjugate bounds. Each $Y_i$ is a small quadratic polynomial in $1/(t'-\alpha_i)$, and the shared coordinate $x=\sum_iY_i$ has a genuine double pole at every mark. Thus $x=N(R,S)/(b\Phi(R,S)^2)$ for a small positive integer $b$ and small integral binary form $N$ of degree $2n$ coprime to $\Phi$. At the actual point write $t'=[r:s]$ in primitive integer coordinates. The grid yields $\Phi(r,s)^2\mid M N(r,s)$. By Bézout in the two affine charts the gcd of $N(r,s)$ and $\Phi(r,s)^2$ divides the product of two nonzero small resultants. Indeed it divides each chart's resultant times a power of the corresponding homogenizing coordinate, and $r,s$ are coprime.

It follows that $0<|\Phi(r,s)|\le H^{n^{O(1)}}$. Apply (3) with $d=n$ to obtain $\log\max(|r|,|s|)\le n^{O(1)}\log H$, since (1) is polynomial at $k=(100n)^4$. The formula for $x$ gives the same bit bound, and [the real estimate](dense-curves.md#two-conjugate-coordinates-at-a-time) gives the result for every coordinate.
## A uniform bit bound for Thue inequalities

**Corollary.** Let $F$ be a nonzero integral binary form of degree $d$ with at least three distinct geometric roots on the projective line, with arbitrary multiplicities. Every integer solution of
$$
                             0<|F(x,y)|\le L,\qquad L\ge1
$$
has bit length at most
$$
               C(d+1)^C(1+\log\|F\|_1+\log L)                     \tag{8}
$$
for an absolute computable $C$. In particular existence for a specified nonzero integer value, or for such an interval, is in NP for dense input. Extra polynomial-time tests on the two integers are allowed. The displayed dependence is a bit bound. Enumerating the entire box can be very expensive.

Take the primitive squarefree part $\Psi\in\mathbf Z[X,Y]$ of degree $s\ge3$. It divides $F$ in the integral polynomial ring by Gauss's lemma. Its coefficient bits are $O(d+\log\|F\|_1)$ by the univariate Mahler measure bound after dehomogenizing, allowing a factor at infinity. Choose consecutive integers $a,a+1$ in $[0,2s+1]$ avoiding the roots of $\Psi(t,1)$. Among the $s+1$ disjoint pairs one works. Using the columns $(a,1),(a+1,1)$ gives a unimodular change with coefficient cost $O(d\log(2d))$ in bits and with both axes regular. Denote the new form by $\Phi$, the transformed integer vector by $v$, and its maximum norm by $T$.

We have $0<|\Phi(v)|\le L$. For $s\ge9$, (3) gives (8) since the exponent is at least $1/2$ and the fixed budget polynomial (1) is evaluated at a polynomial in $s$.

For $3\le s\le8$ we spell out why the bounded-degree case costs only a constant in the bit estimate. Put $H=\max(2,\|\Phi\|_1)$ and arrange $v=(x',y')$ with $|y'|=T$ by swapping coordinates if needed.
 The roots of $\Phi(t,1)$ have heights $O(\log H)$ and mutual distances at least $H^{-O(1)}$ by the discriminant and root bounds. If $x'/y'$ is not within one third of the minimum separation of a real root, the product of the distances is $\gg H^{-O(1)}$, using conjugation for the nonreal roots. Otherwise for that real root $\alpha$ use [the real-place product estimate](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) at tolerance $1/2$ with forms $Y,X-\alpha Y$. Off the rational exceptions it gives
$$
              |y'(x'-\alpha y')|\ge H^{-O(1)}T^{-1/2}
$$
by applying it first to the primitive vector. On the exceptional lines the primitive vector has height $O(\log H)$, and its integral form value is nonzero, bounding the scaling factor by $L^{1/s}$. Elsewhere multiplication by the remaining $s-1$ factors gives $L\gg H^{-O(1)}T^{s-5/2}$, sufficient in every case. This proves (8).

Each exponent of a repeated factor has disappeared from the small-value condition because the *other* factor is already a nonzero integer. For two geometric roots (8) can fail even at value one by the Pell equation.
