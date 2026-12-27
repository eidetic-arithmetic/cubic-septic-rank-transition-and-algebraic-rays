# Positivity determines the simple terms on a rational curve

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Common curve](one-curve.md#the-simultaneous-conclusion) · [Stationarity](ternary-lines.md#symmetry-at-conjugate-marks) · [Checks](check_pole_positivity.py)

## A reduction with arbitrary positive weights

Suppose the [common-curve theorem](one-curve.md#the-simultaneous-conclusion) gives genus zero for the full projective system. Use a real projective parameter $t$ with $P_0=\infty$, possible because the curve has the real point $P_0$. For $i\ne0$ put $z_i=t(P_i)$. These are distinct and $\bar z_i=z_{-i}$, so none is real. Discard column constants and write
$$
 Y_0(t)=a_0t^2+b_0t,\qquad
 Y_i(t)=\frac{a_i}{(t-z_i)^2}+\frac{b_i}{t-z_i}.
$$
On $I=G\setminus\{0\}$ set $C_{ij}=c_{0ij}$, using the [cubic coefficients](ternary-lines.md#symmetry-at-conjugate-marks). Form the three matrices with zero diagonal
$$
         M_{ij}=\frac{C_{ij}}{z_i-z_j},\qquad
         H_{ij}=\frac{C_{ij}}{(z_i-z_j)^2},\qquad
         K_{ij}=\frac{C_{ij}}{(z_i-z_j)^3}\quad(i\ne j).
$$
Write $a,b$ for the vectors indexed by $I$ only.

**Theorem.** The matrices
$$
                    M,\qquad R=HM^{-1}H-2K                        \tag{1}
$$
are invertible. The same holds for every principal submatrix of either matrix indexed by a nonempty set closed under $i\mapsto-i$. If $J$ consists of the marks in the upper half-plane, then $\big(\mathrm i M_{i,-j}\big)_{i,j\in J}$ and $\big(\mathrm i R_{i,-j}\big)_{i,j\in J}$ are positive definite Hermitian matrices. The stationarity equations through $0$ are equivalent to
$$
                             b=-M^{-1}H a.                         \tag{2}
$$
For their solutions, the transverse quadratic at $0$ applied to the column functions satisfies
$$
          \tfrac12 Y_I(t)^{\mathsf T} C Y_I(t)
                  =\sum_{i\in I}\frac{a_i(Ra)_i}{t-z_i}.          \tag{3}
$$
All assertions require only distinct conjugate marks and positive definiteness of $C$ on $v_{-i}=\bar v_i$, with $C$ symmetric and zero on the diagonal. In the full projective system this definiteness follows from the [transverse quadratic](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection). Indeed changing the coordinate along $d_0$ has no effect, and the real vector space just specified maps isomorphically to the real transverse quotient.

There is a test on the marked points and weights alone. Substitute (2) in
$$
       T_{ij}(a)=\sum_{k\in I\setminus\{i,j\}}
                    c_{ijk}\,\frac{Y_k(z_j)-Y_k(z_i)}{z_i-z_j}
                         \qquad(i,j\in I,\ i\ne j).
$$
The linear map $a\mapsto T(a)$ must have in its image a matrix
$$
                  \big(C_{ij}(z_i+z_j+\beta)\big)_{i\ne j}        \tag{4}
$$
for some scalar $\beta$. Indeed divide the remaining stationarity equations by $z_i-z_j$ and then scale the functions by $1/a_0$. Failure of this linear test excludes the curve and gives the polynomial bit bound. It also follows that for fixed marks and prescribed double coefficients, **all** simple terms including $b_0$ are unique. There is no extra choice of $b_0$ after using one equation in (4), since all $C_{ij}$ off the diagonal are nonzero.

## Two residue calculations

Call a vector real if $v_{-i}=\bar v_i$ and use $q(v)=v^{\mathsf T}Cv/2$. The matrices above commute with the conjugate-linear involution defining this real space. With $V_i(t)=b_i/(t-z_i)$ the scalar $q(V)$ has at most simple poles since $C$ has zero diagonal. The residue at $z_i$ is $b_i(Mb)_i$. If a conjugation-stable principal submatrix of $M$ is singular, its kernel contains a nonzero real vector. Extend it by zero. Then all residues vanish, even at indices outside the support, and $q(V)$ is regular and zero at infinity. At every finite real $t$, positivity gives $V(t)=0$, impossible. This proves the assertions on invertibility for $M$.

For the complete double poles the equations through $0$ say
$$
                    \sum_{j\ne i} C_{ij}Y_j(z_i)=0,
$$
where only the coordinates in $I$ are used. These are precisely (2). They remove the double pole from $q(Y_I)$ at $z_i$. The remaining residue is
$$
              a_i\sum_{j\ne i}C_{ij}Y'_j(z_i)
                   =a_i(-2Ka-Hb)_i=a_i(Ra)_i .
$$
Both sides of (3) vanish at infinity, proving the identity. If a principal submatrix of $R$ on a conjugation-stable set had a nonzero real kernel vector, extend that vector by zero to give $a$ and use (2) on **all** indices. Again all residues vanish. Positivity would force $Y_I(t)=0$ at every real $t$, contrary to a nonzero double coefficient. This proves the second invertibility assertion.

Finally both $M$ and $R$ are skew-symmetric. The stated Hermitian property follows by conjugation and skew-symmetry. For a nonzero real vector $a$ integrate (3) on the real axis and close the contour in the upper half-plane. The integral is strictly positive and finite since the functions are real in the indicated sense, have no real poles and decay at infinity. It is equal to
$$
             2\pi\mathrm i \sum_{i\in J} a_i(Ra)_i
                 =2\pi\sum_{i,j\in J}a_i(\mathrm i R_{i,-j})\bar a_j .
$$
The terms with both indices in $J$ cancel by skew-symmetry. The upper coordinates $a_i$ are arbitrary complex numbers, giving positive definiteness. The simple-pole calculation proves it for $M$ as well.

## The same argument for any orders

Let $m_i\ge1$ be constant on conjugate pairs. Given arbitrary top coefficients $u_{i,m_i}$, there is exactly one completion by lower coefficients in
$$
                       V_i(t)=\sum_{a=1}^{m_i}\frac{u_{i,a}}{(t-z_i)^a}
$$
such that $\sum_j C_{ij}V_j$ vanishes to order at least $m_i-1$ at each $z_i$. Indeed this is a square linear system. With the top coefficients zero, a nonzero kernel vector could be taken real. The products $V_i\sum_j C_{ij}V_j$ have no poles at $z_i$, and in $q(V)$ all terms involving the $i$th slot sum to this product. Thus $q(V)$ has no poles, contradicting positivity as before.

For the unique completion the residue at $z_i$ of $q(V)$ is the top coefficient times the coefficient of degree $m_i-1$ in $\sum_j C_{ij}V_j$. This latter vector is a linear function of the top coefficients with a skew-symmetric matrix. Indeed the sum of residues is zero for every complex choice of the top coefficients. The principal invertibility and upper half-plane definiteness follow word for word from the preceding two arguments.
