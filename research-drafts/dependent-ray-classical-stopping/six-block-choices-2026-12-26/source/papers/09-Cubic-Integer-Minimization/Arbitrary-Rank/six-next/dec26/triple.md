# The first six blocks can lose every affine norm

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Previous distance-four theorem](../opposite-products.md#1-a-distance-four-theorem) · [Question about the two six-block codes](../../../../../research/cubic-transfers/Handoff-2026-12-26.md#force-a-hidden-field-or-manufacture-the-first-irreducible-dependence)

## 1. A neutral end with three representations

**Theorem 1.** In the six-block code with a triply represented product there are rational cubic objectives with all six blocks touched, zero drift and the following properties on the shifted real tube of any fixed positive width times $x^{-1/2}$.

1. For every number field and every nonconstant affine form over that field, the product of its coefficient conjugates is unbounded. This includes arbitrary rational regroupings and translations of the original coordinates.
2. Every rational polynomial of degree at most three bounded on the tube belongs to $\mathbb Q+\mathbb Q f$.
3. Both conclusions hold even if boundedness is required only on a relatively open patch of the limiting ellipsoid at a rational level above contact, interpreting the polynomial modulo the level equation.

The first conclusion persists for any number of pairs in the construction below. These are statements on the real end. They leave open a last height on the lattice using classical inputs.

Take independent ternary basis vectors $h,p_1,\ldots,p_s$, $s\ge3$, and columns
$$
                  p_i,\quad q_i=h-p_i,\qquad 1\le i\le s.
$$
Every relation is a sum of the pairs with coefficients adding to zero, so the distance is four. For $s=3$ these are the signed pairs $(1,2),(-3,5),(-4,6)$ of the [first example with three representations](../check_collisions.py#L66-L71) in a changed basis. Label the basis by distinct primes $\pi_0,\ldots,\pi_s$ different from three. Use the blocks of the [distance-four theorem](../opposite-products.md#1-a-distance-four-theorem) with
$$
 m_{p_i}=\pi_i,\quad m_{q_i}=\pi_0\pi_i^2,\quad
 \theta_j=m_j^{-1/3},\qquad g=\pi_0^{-1/3},\quad \kappa=g^3.
$$
Thus $\theta_{p_i}\theta_{q_i}=g/\pi_i$. Write $x$ for the common coordinate, $y_j,z_j$ for the two variables of a column, $N_j=N_{m_j}$ and $d=(1,(\theta_j,\theta_j^2)_j)$.

Choose two independent rational vectors $u,v$ of length $s$ with entry sums zero and $(u_i,v_i)\ne(0,0)$ for each $i$. Choose rational $B_i$ satisfying
$$
              B\cdot u=-2\kappa\|v\|^2/9,\qquad
              B\cdot v=-2\|u\|^2/9.                              \tag{1}
$$
The two constraints are independent. Put $b_{p_i}+b_{q_i}=B_i$ with rational entries, and set
$$
\begin{aligned}
 f={}&\sum_j N_j(x-b_j,y_j,z_j)+G+\ell x,\\
 G={}&\sum_i(\pi_i u_i y_{p_i}y_{q_i}
               +\pi_i^2 v_i z_{p_i}z_{q_i}),\qquad
 \ell=\tfrac29\kappa\, u\cdot v .                                 \tag{2}
\end{aligned}
$$
For an explicit instance take $s=3$, primes $(2,5,7,11)$, $u=(1,1,-2)$, $v=(1,-2,1)$, $B=(-8/9,2/9,0)$ and $b_{q_i}=0$. Then $\ell=-1/3$.

**Correction, 26 December.** In (2) the mixed contribution to the completed minimum is $-2\kappa(u\cdot v)/9$. The earlier coefficient $2/3$ in place of $2/9$ left a nonzero drift, equal to $-2/3$ in the example. The two constraints in (1) and the stationary shifts in (3) are unchanged. The [exact check](check_dependent_complexity.py) includes the drift in all three radical coordinates.

Indeed $G(d)=0$. In a block $j$ in pair $i$ write $y_j=\theta_j(x-b_j+Y_j)$ and $z_j=\theta_j^2(x-b_j+Z_j)$. The contribution to the coefficient of $x$ besides $\ell$ is
$$
  3(Y_j^2-Y_jZ_j+Z_j^2)+u_i g(Y_j-b_j)+v_i g^2(Z_j-b_j).
$$
The minimizing entries are
$$
              Y_i^*=-(2u_i g+v_i g^2)/9,\qquad
              Z_i^*=-(u_i g+2v_i g^2)/9 .                         \tag{3}
$$
The total minimum is
$$
 \ell-B\cdot u\,g-B\cdot v\,g^2
       -\tfrac29\big(\|u\|^2g^2+(u\cdot v)\kappa+\|v\|^2\kappa g\big)=0 .
$$
Let $a$ be the resulting offset in the original coordinates, $a_x=0$. The exact Taylor expansion has form
$$
 f(xd+a+w)=x\,H(w)+f(a+w)\qquad(w_x=0)
$$
with $H$ positive definite on the transverse space. The leading part is nonnegative on the orthant with this unique zero ray. Outside a narrow cone it dominates, and inside that cone $xH$ absorbs the cubic error for large $\|w\|$. Thus the objective is bounded below there and its fixed sublevels have the asserted width near infinity. The limiting ellipsoid at level $l>f(a)$ is $H(W)=l-f(a)$ for $w=x^{-1/2}W$. Every point lifts to a real arc by the implicit function theorem. On the whole tube and on an open patch of such an ellipsoid a nonzero linear form of $W$ cannot vanish identically.

Equation (1) explains the failure of the [two opposing equations](../opposite-products.md#2-the-two-opposing-equations). For two representations the opposite coefficient lists are proportional. At three they span the whole plane of sum zero, and the independent translations solve both equations simultaneously. In particular all local valuation and leading residue conditions on those equations are met.

## 2. How many conjugate marks can one hyperplane contain?

Normalize the variables to have value one at $d$. The marks over $\mathbb Q$ are parametrized by independent cube roots of unity $w,t_1,\ldots,t_s$. Here $w$ is the multiplier of $g$ and $t_i$ that of $\theta_{p_i}$. The four slots of pair $i$ have multipliers
$$
                t_i,\ t_i^{-1},\ w/t_i,\ t_i/w.
$$
All choices occur by the independent radical basis. Write $\mu_3$ for the cube roots of unity.

For a fixed nonconstant affine form $F$ with complex coefficients and linear part $F_1$ let $P$ be the fraction of conjugate marks $d'$ with $F_1(d')\ne0$. Let $D$ be the fraction with $F_1(d')=0$ but $F(a')\ne0$, using the corresponding conjugate $a'$ of the offset. Both fractions have the whole orbit as denominator.

**Lemma 2.** One has $3P+D>1$.

**Proof.** At fixed $w$ the linear reading has the form
$$
          c+\sum_i(A_i(w)t_i+D_i(w)t_i^{-1}),
 \qquad A_i(w)=a_i+b'_i/w,\quad D_i(w)=d_i+e_i w .
$$
Each nonconstant summand has atoms of mass at most $2/3$. With two nonconstant summands, condition on all others. A single atom of their sum has mass at most $5/9$ by matching the ordered multiplicities, each list bounded in concentration by $(2,1,0)$. With $c=0$ and just one nonconstant summand the zero probability is at most $1/3$ by multiplying through by $t_i$.

Suppose first that no slice has identically zero linear reading. Then $P\ge1/3$. Equality requires exactly one active pair in each slice. Any pair present at all is active at two or more $w$, so there is only one pair. Its two block multipliers $t_i,w/t_i$ are independent on the full set of marks. The same two-summand test leaves only a single block $j$. Interpolating on the three multipliers shows that $F_1$ is a nonzero multiple of
$$
       x+\zeta y_j/\theta_j+\zeta^{-1}z_j/\theta_j^2,
                    \qquad \zeta\in\mu_3 .                         \tag{4}
$$
Now fix $w$ and use the two block multipliers where (4) vanishes. Their affine readings differ, up to the same nonzero overall factor, by
$$
   (\omega-\omega^2)(Y_i^*(gw)-Z_i^*(gw)),
$$
where $\omega\ne1$ is a cube root of unity and (3) is evaluated with $g$ replaced by $gw$. This is nonzero by the radical basis and $(u_i,v_i)\ne(0,0)$. Hence $D>0$.

Otherwise there is a zero slice $w_0$, forcing $c=0$ and $b'_i=-a_i w_0$, $d_i=-e_i w_0$. Every pair with $(a_i,e_i)\ne(0,0)$ is active in both remaining slices. With one such pair $P\ge4/9$. With at least two,
$$
                          P\ge\tfrac23\cdot\tfrac49=\tfrac8{27}.
$$
This estimate alone is insufficient. On the whole missing slice $w_0$ consider the affine reading of the conjugate offset. With $\Delta_i=Y_i^*(gw_0)-Z_i^*(gw_0)$ the two oscillating coefficients in pair $i$ now become
$$
          a_i(\Delta_i-b_{p_i}+b_{q_i}),\qquad
          e_i w_0(\Delta_i+b_{p_i}-b_{q_i}).
$$
Both parentheses are nonzero by the radical basis. Thus at least two pairs remain active. The same atom estimate works with any constant term, giving
$$
                D\ge\tfrac13\cdot\tfrac49=\tfrac4{27},
                 \qquad 3P+D\ge\tfrac{28}{27}>1 .
$$
This proves the lemma. $\square$

The offset is essential. For example take the linear reading
$$
                (1-1/w)(t_1-t_2+w/t_1-w/t_2).
$$
It is a linear form on the slots of the marks. It vanishes on the slice $w=1$ and has nonzero fraction $4/9$ on each remaining slice because $t+w/t$ has multiplicities $(2,1)$. Thus $P=8/27$ is attained.

## 3. The norm consequence

Take a normal field containing both the coefficients of $F$ and the marked data. Over all automorphisms, the fractions of conjugate forms having a nonzero linear or a first nonzero constant reading at $(d,a)$ equal $P,D$ by applying the inverse automorphism to the evaluation. The remaining forms have a nonzero transverse linear part since they vanish linearly on $d$ and $d_x=1$. Choose a transverse $W$ outside their finitely many kernels, on the indicated ellipsoid patch if required. Along the corresponding real arc the product has magnitude asymptotic to a positive constant times
$$
           x^{[E:\mathbb Q]\{P-(1-P-D)/2\}},
$$
where $E$ is the chosen normal field. The exponent is positive by Lemma 2. Passing back to the original field only extracts a fixed root of the absolute value. This proves the affine assertion, including at a fixed level.

## 4. Cubics singular at the marks

**Lemma 3.** Over the complex numbers the homogeneous cubics singular at every mark are exactly the span of the original $2s$ block norms.

**Proof.** Use normalized coordinates so that each variable at the marks is its character, with label one of $0,p_i,p_i-h,-p_i,h-p_i$. Group cubic monomials by the sum of their three labels. At every sum separately the vector of counts of the variables in each monomial, multiplied by its coefficient and summed, must be zero. Indeed this is Fourier separation after multiplying each partial derivative by its variable.

Call the projection of the label sum on the $p_i$ coordinates its support vector. If three coordinates are nonzero each of those indices supplies one factor of the prescribed sign. Within the sign the two possible labels differ by $h$. Orient each binary choice so its increment is $h$. The three bits then have prescribed sum modulo three. Their possible vectors are affinely independent, being either the two opposite corners of weights zero and three, the three unit vectors, or their complements. The count equations give zero sum and zero bit marginals, hence every coefficient vanishes.

With two nonzero coordinates $i,j$ one possibility is a double at $i$ of sign opposite the prescribed sign and a single at $j$. The two rows for this opposite sign at $i$ see only these terms. The double contributes one of $(2,0),(1,1),(0,2)$ in these rows. Its three label sums are distinct, and the two choices at $j$ allow at most two of them. Any two vectors displayed are independent. Thus the double terms vanish, also with $i,j$ interchanged. What remains has one $x$ and two singles, with at most one possible partner for each choice at $i$. These terms vanish too.

With a single nonzero coordinate $i$, terms involving another index $j$ must use both signs there and a single at $i$. In the two-by-two array of signs' choices at $j$ the sums run through all three multiples of $h$. At least one cell is missing since the single at $i$ has only two choices, and in each allowed cell this single is determined. All row and column sums vanish, hence the array is zero.

For completeness the remaining local count tests use symbols $X,A,B,C,D$ of labels $0,p_i,p_i-h,-p_i,h-p_i$. Interchanging the two blocks or reversing signs, every nonzero sum with nonzero $p_i$ coordinate is represented by $p_i$ or $p_i+h$. The lists are
$$
 \begin{array}{c|l}
 p_i& X^2 A,\ XC^2,\ A^2 C,\ ABD\\
 p_i+h& XCD,\ A^2D,\ B^2C .
 \end{array}
$$
Their count vectors are independent in each row. For the first list the $B$ row removes the last term, leaving determinant of absolute value nine on $X,A,C$. In the second list the $X,A,B$ rows suffice.

At support vector zero and sum $h$ each index separately contributes only $XAD,AB^2,C^2D$, independent already without the $X$ row. Sign reversal handles $-h$. At total sum zero the only monomials are the pure cubes and $XAC,XBD$ for each index. Every pure cube has its own count row, so the nullity is exactly $2s$. The block norms are independent and singular at all marks. $\square$

## 5. The linear coefficient has to match

Now let $s=3$ and let $R$ be a rational polynomial of degree at most three, bounded on the end. Denote its homogeneous pieces by $R_k$. Expanding at $xd+a+x^{-1/2}W$, or following a lifted arc with $W$ tending to a point of the ellipsoid patch, first gives $R_3(d)=0$ and then $dR_{3,d}(a)+R_2(d)=0$. The term of order $x^{3/2}$ forces $dR_{3,d}=0$ on the transverse space, hence everywhere by homogeneity. It follows that $R_2(d)=0$. The coefficient of $x$ must vanish, and that of $x^{1/2}$ next gives
$$
      d^2R_{3,d}(a,\cdot)+dR_{2,d}(\cdot)=0
                       \quad\text{on the transverse space}.     \tag{5}
$$
In these steps each transverse linear identity holds on an open patch and so holds identically. A higher power once removed vanishes identically on the transverse space, so later terms of the arcs do not affect the comparisons.

By rationality the cubic is singular at every mark. Lemma 3 writes it as $\sum_j r_jN_j$ with rational $r_j$, as seen also from its pure cube coefficients. Equation (5) fixes each $y_j,z_j$ row of the quadratic to be $r_j$ times the corresponding row of the quadratic part of $f$. Indeed only the $j$th block contributes to that Hessian row and both quadratic rows are rational linear forms determined by their values at the rationally independent coordinates of $d$.

Symmetry of the quadratic now forces $r_{p_i}=r_{q_i}=t_i$ because each pair has at least one nonzero mixed coefficient. The remaining freedom is a multiple of $x^2$. Evaluating at $d$ gives
$$
                    0=c_0+(t\cdot u)g+(t\cdot v)g^2
$$
since the translations of the separate blocks contribute quadratic polars vanishing at $d$. Thus $c_0=0$ and $t$ is orthogonal to $u,v$, which span the plane of sum zero in dimension three. All the $r_j$ are equal. Subtract that multiple of $f$. The linear part of the remainder vanishes at $d$, hence vanishes identically. This proves Theorem 1.

## 6. What the four-block calculation tests

The [Gemini four-block example](../../../../../research/cubic-transfers/Gemini-Beyond-Incrementalism-2026-12-25.tex#L400-L423) has positive transverse minimum $(3b^2-4)/(9a^2b^2c^2)$, with $b^3=3$. The product identities there are consistent with the effective growth case. In the neutral case the two-representation argument already rules out its cross term. The six blocks above satisfy the additional neutral hypothesis. A linear reading on a quadratic lift pulls back to a polynomial of degree at most two. Theorem 1 eliminates bounded rational readings of this kind. It also eliminates any bounded norm of an affine reading on the original coordinates, even when the coefficient field is enlarged arbitrarily. It does not eliminate norms of quadratic readings. A useful transfer from [logarithmic forms](../../../../30-Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves/Adelic-Linear-Forms-in-Logarithms-and-k-Free-Polynomial-Sieves.tex) would first require the multiplicative parametrization of the moving points or some other source of the fixed logarithms.
