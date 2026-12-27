# Integral points on a projective curve of genus one with transverse infinity

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Arithmetic input](witt-binary.md#a-fixed-number-of-coordinates-and-two-witt-slots) · [Models for the exceptional curve](witt-model.md#the-full-projective-system) · [Exact checks](check_witt_affine.py)

## The integral estimate

Let $F_1,\ldots,F_4$ be integral homogeneous forms of degree $d\ge2$ in $T,X_1,X_2,X_3$. Suppose a positive integer $R$ has the following property at every prime $p\nmid R$. Over $K=\overline{\mathbb F}_p$, the reductions $f_j$ satisfy the following conditions.

* They cut out, as a projective scheme, a smooth connected curve $C\subset\mathbb P^3$ of genus one and degree $n\ge3$. The hyperplane $T=0$ cuts a reduced divisor $D$, and $X_i$ is nowhere zero on $D$ for each $i$.
* For $m\ge4d$ the map from degree-$m$ forms to $H^0(C,\mathcal O_C(m))$ is onto and its kernel is $(f_1,\ldots,f_4)_m$.
* The given projective equations over $\mathbb Z_{(p)}$ cut out a flat scheme over this ring.

**Theorem.** Put
$$
 \ell=10d,\qquad g=\ell+6d+8,\qquad k=4g,\qquad
 H_0=1+\log R+\log\max\big(1,\max_j\|F_j\|_1\big).
$$
For every integer triple $a$ with $F_j(1,a)=0$ for all $j$,
$$
                   h=\log\max(1,\max_i|a_i|)< B_4(k) H_0,      \tag{1}
$$
where $B_4$ is the fixed polynomial in [the two-slot criterion](witt-binary.md#a-fixed-number-of-coordinates-and-two-witt-slots).

Suppose instead $h\ge B_4(k)H_0$ and take $|a_1|=\exp(h)$ by permutation. Use the criterion on the three affine coordinates, the four dehomogenized equations and the signed first coordinate with positive value. Take
$$
     J=8h,\quad\tau_i=1/8,\quad \gamma=g/8-1/k,\quad M_*=a_1R.
$$
All coefficient, degree, input and exclusion bounds hold by definition. Fix its prime $p>k$. We construct a polynomial of normalized degree at most $g-1$ in the two slots which is congruent to $X_1^{gp}$ times a multiplier modulo the allowed equations and is nonzero at the integer Witt vectors. Here and through the geometric construction $X_i$ denotes the **first** slot, of weight $1$, and $U_i$ the **second**, of weight $p$. These weights are $p$ times normalized degree. The homogenizing variable $T$ has weight $1$ and second slot zero.

## The bundle of affine linear polynomials in the second slots

The second Witt slot of $F_j$ is the weighted homogeneous form of weight $dp$
$$
 G_j=\eta_j+\sum_{i=1}^3 f_{j,X_i}^p U_i,\qquad
 \eta_j=\left(\frac{F_j(T^p,X^p)-F_j(T,X)^p}{p}\right)\bmod p .  \tag{2}
$$
This follows by the second ghost equation. At $T=1$ the two equations allowed by the criterion are $f_j^p$ and $G_j$.

Let $Y\subset\mathbb P^3$ be defined by the $f_j^p$. It has underlying curve $C$. Write $\mathcal O(m)$ for the ambient twist on any indicated scheme. On $Y$ set
$$
 W=\mathcal O_Y\oplus\mathcal O_Y(-p)^3,\qquad
 \Gamma:\mathcal O_Y(-dp)^4\longrightarrow W,
$$
where the columns are the affine linear polynomials $G_j$, the first summand representing constants. Projection of $\Gamma$ onto the last three summands has locally split image of rank two. Indeed the matrix before taking $p$th powers has rank two on $C$. On the affine chart this follows from smoothness, and at infinity it follows from transversality of $T=0$. Its three-row minors vanish on $C$, so their $p$th powers vanish on $Y$, and the nonzero two-row minors give the local splittings.

Take the image in $\mathcal O_Y$ of the kernel of this projected map under the constant part of $\Gamma$. This ideal $\mathcal J$ vanishes on $C$. In fact on $T=1$ every geometric point of the special fiber lifts to a point over the two-slot Witt ring of $K$. This follows from flatness and smoothness of the fiber. Explicitly, two equations with independent gradients generate the local ideal on the fiber, and lift to generators over $\mathbb Z_{(p)}$ by flatness and Nakayama's lemma. Solve these two equations across the square-zero extension by their independent gradients. Thus (2) admits simultaneous values of $U_i$ there, proving the assertion on the dense affine chart and hence on $C$.

Put $Y'=V(\mathcal J)\subseteq Y$. On $Y'$ the cokernel $E'$ of $\Gamma|_{Y'}$ is locally free of rank two. Indeed after the local splitting of the projected map the only further relations on the constant are precisely the elements of $\mathcal J$. On $C$ the restriction $E$ fits into
$$
          0\longrightarrow\mathcal O_C\xrightarrow{1} E
           \longrightarrow (\Omega_C^1(D))^{\otimes p}
           \longrightarrow0 .                                  \tag{3}
$$
To see the last term, before taking $p$th powers consider triples of variations of the homogeneous coordinates $X_i$, with variation of $T$ zero. The kernel of their normal map $\mathcal O_C(1)^3\to N_{C/\mathbb P^3}$ is a line bundle by the same rank calculation. Its projection to $T_C$ is an isomorphism away from $D$. Locally at $D$ use $X_i\ne0$ and the parameter $y=T/X_i$. A tangent vector lifts to a variation with $T$ fixed precisely when its derivative of $y$ is divisible by $y$, since a radial variation may be added. Such a lift is unique as a section, since a radial variation with $T$ fixed vanishes on a dense open set. Hence the kernel is $T_C(-D)$. Taking duals and Frobenius pullback gives (3).

## A lower bound for degrees of quotient lines

Every quotient line bundle $Q$ of $E$ satisfies
$$
                         \deg Q\ge (p-1)n/2 .                    \tag{4}
$$
If the constant maps to zero, the quotient is the last term of (3), of degree $pn$. Otherwise the image of $1$ has an effective zero divisor $A$ of degree $\deg Q$. Divide the quotient map by this section. The result is evaluation at a meromorphic solution of (2) on $C$, with poles bounded by $A$ in local trivializations. On $T\ne0$ use coordinates $x_i=X_i/T$ and write $u_i$ for the images of the affine second slots $U_i/T^p$.

There is a meromorphic map of line bundles given on the affine chart by
$$
            (dx_i)^{\otimes p}\longmapsto x_i^{p-1}dx_i+du_i .
                                                                    \tag{5}
$$
Indeed the Frobenius pullbacks of the relations $df_j=0$ are respected. Differentiate (2) in the affine chart, using the displayed integral formula for $\eta_j$ before reducing, to obtain
$$
           \sum_i f_{j,X_i}^p(x_i^{p-1}dx_i+du_i)
                             =f_j^{p-1}df_j=0 .
$$
The map is nonzero. At a regular affine point off $A$ choose $x_i$ whose difference from its value is a parameter $t$. The coefficient of $t^{p-1}dt$ in $x_i^{p-1}dx_i$ is one, and no exact differential of a regular function has such a coefficient.

At a point of $D$, take $y=1/x_i$ as above. The image of $(dy/y)^{\otimes p}$ is
$$
                       dy/y-d(u_i/x_i^p).
$$
Here $u_i/x_i^p$ is the second-slot evaluation in the $X_i$ trivialization, so its poles are bounded by $A$. Consequently (5) gives a nonzero regular map
$$
       (\Omega_C^1(D))^{\otimes p}\longrightarrow
                       \Omega_C^1(D)(A+A_{\rm red}).
$$
Comparison of degrees gives $pn\le n+2\deg A$, proving (4).

There is also a saturated subline of $E$ of degree at least $\lfloor(pn-1)/2\rfloor$. Tensor $E$ with the inverse of a line of that degree and use Riemann–Roch, then saturate a nonzero section. This degree is at least $(p-1)n/2$ since $n\ge3$. By (4) the quotient has the same lower bound. The resulting filtration of $\operatorname{Sym}^{\ell} E$ has line quotients of degrees at least $\ell(p-1)n/2$.

## A section on the thickening

For each integer $0\le b\le 2p-2$, and each point $P\in C$,
$$
 H^1\big(C,(\operatorname{Sym}^{\ell} E)(-p-bd)\otimes\mathcal O_C(-P)\big)=0,
                                                                    \tag{6}
$$
and the same holds without the point twist. Indeed the filtered lines have degrees at least $\ell(p-1)n/2-(p+bd)n-1>0$. This proves global generation on $C$ at $b=0$.

The ideal of $C$ in $Y'$ has $(2p-1)$st power zero, since locally it is generated by two elements whose $p$th powers vanish. Its $b$th successive quotient is a quotient of a sum of copies of $\mathcal O_C(-bd)$, using the four generators $f_j$. Thus the same $H^1$ vanishing holds for each successive quotient tensored with $(\operatorname{Sym}^\ell E)(-p)$, since $H^2$ of a coherent sheaf on a curve is zero. The sections on $C$ lift successively to $Y'$.

Take $P=[1:a_1:a_2:a_3]\bmod p$. On the affine chart its actual two-slot Witt vectors give an evaluation on $E_P$ sending $1$ to one. Hence we can choose
$$
               \sigma\in H^0(Y',(\operatorname{Sym}^{\ell} E')(-p))
                                                                    \tag{7}
$$
whose evaluation is nonzero there. In fact global generation on $C$ allows us to prescribe the element $1^{\ell}$ at $P$ in the $T$ trivialization.

## Polynomial representatives with bounded degrees

We give the details of lifting (7) to an identity with the original generators. They avoid any bound on generators of the syzygies introduced by the nilpotents in $Y'$.

First, for $m\ge(4d+4)p$, on $Y$ we have $H^1(\mathcal O_Y(m))=0$ and
$$
    K[T,X]_m\longrightarrow H^0(Y,\mathcal O_Y(m))
     \quad\text{is onto with kernel } (f_1^p,\ldots,f_4^p)_m .      \tag{8}
$$
Indeed decompose the polynomial ring over its subring of $p$th powers in the basis of monomials with each exponent less than $p$. This works after quotienting by the $f_j^p$ and after localizing at any coordinate, by making denominator exponents multiples of $p$. Thus in the Čech complex on the coordinate charts, a basis monomial of exponent vector $\alpha$ with $|\alpha|\equiv m\pmod p$ contributes a Frobenius copy of the complex for $\mathcal O_C((m-|\alpha|)/p)$. The latter twist is at least $4d$, so the assumptions and genus one give (8) and the vanishing.

On $Y$ let
$$
 \mathcal P_q=\operatorname{Sym}^q W
      =\bigoplus_{|\alpha|\le q}\mathcal O_Y(-p|\alpha|) U^\alpha,
 \qquad \mathcal Q=\bigoplus_{j=1}^4\mathcal P_\ell(-dp).
$$
We identify the symmetric powers with polynomials of degree at most $q$ in the second slots by setting the constant generator to one. Write $G:\mathcal Q\to\mathcal P_{\ell+1}$ for multiplication and summation by the $G_j$. The kernel of the natural surjection $\mathcal P_\ell\to\operatorname{Sym}^{\ell} E'$ (viewing the target on $Y$) is contained in the image of $G$ inside $\mathcal P_{\ell+1}$. Indeed modulo $\mathcal J$ the relations are generated by $G_j$ times polynomials through degree $\ell-1$. The remaining terms belong to $\mathcal J\mathcal P_\ell$, and $\mathcal J$ itself consists locally of sums of the $G_j$ with the linear parts cancelling. This explains the one extra degree allowed in the target.

Use the two affine opens $T\ne0$, $X_1\ne0$ covering $Y$. Lift (7) there to $\alpha,\beta$ in $\mathcal P_\ell(-p)$ respectively. On the affine overlap,
$$
                       \alpha-\beta=G q
$$
for some section $q$ of $\mathcal Q(-p)$. Affineness gives the asserted lifts and the expression in the image. Put $N=gp$. By (8), $H^1(Y,\mathcal Q(N-p))=0$ since the smallest twist is $(g-1-d-\ell)p$. Consequently, modulo differences of sections on the two opens, $q$ can be written
$$
                q=\frac{v}{T^N X_1^N},\qquad
                     v\in H^0(Y,\mathcal Q(2N-p)).
$$
Indeed the connecting map is onto in the exact sequence obtained by tensoring $\mathcal Q(-p)$ with
$$
  0\to\mathcal O_Y\xrightarrow{(T^N,X_1^N)}
    \mathcal O_Y(N)^2\xrightarrow{(X_1^N,-T^N)}\mathcal O_Y(2N)\to0 ,
$$
and its Čech representative is the displayed fraction. Absorb the differences by subtracting their images under $G$ from $\alpha,\beta$, now viewed in $\mathcal P_{\ell+1}(-p)$. These changes preserve evaluation on any actual Witt lift.

Then $A=T^N\alpha$ and $F=X_1^N\beta$ extend globally as sections of $\mathcal P_{\ell+1}(N-p)$. For example on $X_1\ne0$ the first equals $T^N\beta+Gv/X_1^N$. They satisfy
$$
                       X_1^N A-T^N F=Gv                            \tag{9}
$$
on $Y$. Lift all coefficients to polynomials by (8). For $A,F$ the smallest twist is $(g-2-\ell)p$ and for $v$ it is $(2g-1-d-\ell)p$, both at least $(4d+4)p$. The coefficients of the difference in (9) also have twists at least $(4d+4)p$. Thus (9) holds as a polynomial identity up to a sum of multiples of $f_j^p$ of the indicated homogeneous weight.

Set $T=1$. This gives precisely [identity (2) of the criterion](witt-binary.md#a-fixed-number-of-coordinates-and-two-witt-slots), with distinguished term $X_1^{gp}A$. All multipliers have normalized degrees at most $2g\le k$. The polynomial $F$ has normalized degree at most $g-1$, hence $\tau$-degree at most $(g-1)/8\le\gamma$. At the actual Witt lifts $A$ evaluates to the nonzero value of (7), and $X_1\ne0$ since $p\nmid M_*$. Equation (9) therefore makes $F$ nonzero there, contradicting the criterion. This proves (1).
