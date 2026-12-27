# Unequal weights and several poles per function

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The common curve](one-curve.md#the-simultaneous-conclusion) · [Finite ternary obstruction](ternary-lines.md#a-finite-ternary-obstruction-in-characteristic-zero) · [Checks](check_fourier_weights.py)

## Weights with few Fourier coefficients

Keep the full projective system and height conventions of [the equal-weight theorem](ternary-lines.md#a-uniform-bound-at-every-neutral-shift). Use $G=\mathbb F_3^s$ for the set of marks and $G^*$ for the dual space of block labels. Regard the positive rational weights $\lambda_g$ as an even function on $G^*\setminus\{0\}$.

Allow a subspace $W\le G^*$ and an even function $u:G^*\to\mathbb Q$ agreeing with $\lambda$ outside $W$. Its values on $W$, including the value at $0$, may be chosen freely subject to evenness. For $\omega$ a primitive cube root of unity write
$$
       T(v)=\sum_{g\in G^*}u(g)\omega^{g\cdot v},
                \qquad S=\{v:T(v)\ne0\},\qquad p=|S|.
$$
The transform is even and rational.

**Theorem.** There are an absolute computable $c$ and an explicit function $s_*(p)=\exp(O(p^2))$ such that
$$
                  \operatorname{codim}W\ge s_*(p)
                  \quad\Longrightarrow\quad
                  \|X\|_\infty\le H^{n^c}                          \tag{1}
$$
for every point of the given orthant sublevel on the grid. This uses only the elementary arithmetic estimates of the common-curve theorem. The exponent $c$ is independent of $p$ and of the exceptional weights. No height bound on the auxiliary $u$ is needed.

In particular if the weights depend on $b$ linear forms outside $W$, one may take $p\le3^b$ by Fourier inversion on the quotient. For $W=0$ and each fixed $b$ the polynomial bit bound holds for **all** ranks $s\ge2$, with $c$ then allowed to depend on $b$. Indeed the remaining bounded ranks follow from the [local arithmetic theorem](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) using OpenAI's joint prime count. This applies, for example, to two distinct positive weights chosen according as a linear form vanishes or does not vanish. Neither weight class in this example need be sparse.

## From symmetry to a translated sum

Suppose a point exceeds the height cutoff of [the common-curve theorem](one-curve.md#the-simultaneous-conclusion), taking $s\ge4$. Use its degree-two functions $Y_i$ with double poles at the distinct $P_i$. The mixed coefficients of [the symmetry equation](ternary-lines.md#symmetry-at-conjugate-marks) satisfy for $i,j\in W^\perp$ and **every** $l\in G$
$$
     c_{ijl}=3\bigl(T(0)-T(i-j)-T(i-l)-T(j-l)+2T(i+j+l)\bigr).      \tag{2}
$$
Take $c_{ijl}=0$ for repeated indices. Indeed the contributions from $W$ vanish even with the replacement weights. The indicator that the three phases at $i,j,l$ are distinct is $2/9$ times the expression in parentheses with each $T(v)$ replaced by $\operatorname{Re}\omega^{g\cdot v}$. Check the three cases of one, two or three distinct phases. Sum over both signs of each projective label and use the block coefficient $27\lambda_g$.

There is a subspace $U\subseteq W^\perp$ with
$$
           U\cap S\subseteq\{0\},\qquad
           \dim U\ge \operatorname{codim}W-\lceil\log_3(p+1)\rceil .
$$
Take the kernel in $W^\perp$ of a random map to a ternary space of the indicated ceiling dimension. The expected number of nonzero elements of $S$ in the kernel is less than one. For positive-dimensional $U$ we have $T(0)>0$. In fact (2) on three distinct collinear indices of $U$ gives $9T(0)$, positive because some block distinguishes them.

Put
$$
\begin{aligned}
 Z_i(P)&=\sum_{l\in G}T(i-l)Y_l(P),&
 z_i&=\sum_{l\ne i}T(i-l)Y_l(P_i),\\
 V_i&=\sum_{l\ne i}Y_l(P_i),&
 B_i(P)&=Z_i(P)+T(0)V_i-z_i .
\end{aligned}
$$
For $i\in U$, $B_i$ has double poles at the $p$ marks $P_{i-v}$ for $v\in S$. Of the marks indexed by $U$ its only pole is $P_i$.

For distinct $i,j,k\in U$ with $i+j+k=0$, substitute (2) in the symmetry equation. The resulting equality is
$$
      0=T(0)(V_i-V_j)-z_i+Z_i(P_j)-Z_j(P_i)+z_j
                          +2Z_k(P_i)-2Z_k(P_j).
$$
In expanding at $P_i$ one may include $l=j$, since its total coefficient is zero. The terms involving $Z_j(P_i),Z_k(P_i)$ have zero coefficient on $Y_i$. The analogous conventions hold at $P_j$. Thus
$$
             2\bigl(B_k(P_i)-B_k(P_j)\bigr)=B_j(P_i)-B_i(P_j).
$$
The [cyclic equations (4)](ternary-lines.md#symmetry-at-conjugate-marks) follow unchanged.

## Recovering the poles without knowing their positions

Let $t$ be the least integer with $L=3^t>4p$. Group the indices of $U$ into cosets of a fixed $t$-dimensional subspace, using a linear splitting to identify the positions in each coset with $\mathbb F_3^t$. For each coset record all $L$ marks and their functions $B_i$, including the other poles of these functions.

For three distinct cosets $I,J,K$ summing to zero, the first two tuples determine the third up to finitely many choices. As before, each $P_k$ for $k\in K$ lies on a prescribed fiber of $B_i-B_j$ for $i\in I,j\in J$ with $i+j+k=0$. The pole at $P_i$ makes the difference nonconstant. With $P_k$ known the other identity in (4) gives $B_k(P_i)$ for each of the $L$ choices of $i$. Any two candidate functions of degree $2p$ agreeing there coincide. Indeed their difference has total pole order at most $4p$. This recovers the **whole** function, even though $p-1$ of the pole positions may initially be unknown.

To spell out the algebraic data, in genus zero write a constant plus $p$ principal parts
$$
                   \frac{a_v}{(z-z_v)^2}+\frac{c_v}{z-z_v}
                           \qquad (v\in S).
$$
In genus one use a short Weierstrass model and a constant plus $p$ terms $a_v x(P-R_v)$. This presentation holds since each original $Y_l$ has one double pole. In both presentations impose distinct poles within a function, nonzero double coefficients, and put the distinguished pole $P_i$ first. Use parameters avoiding the point at infinity at all poles. These tuples use at most
$$
                             m=L(3p+1)
$$
coordinates. A recovered function gives only finitely many possible data, as the poles are determined up to ordering and the coefficients at fixed poles and the constant are unique. This proves algebraicity over the field of the two tuples and the fixed model, over arbitrary algebraically closed extensions.

Apply the [finite ternary lemma](ternary-lines.md#a-finite-ternary-obstruction-in-characteristic-zero) with these coset tuples. Use the same linear pullback from $\mathbb F_3^3$ and allow all kernels. Within each array require distinct distinguished marks for different indices, and that no distinguished mark is a pole of another function. Extra poles of different functions may coincide. Impose (4) on the uncollapsed lines for all choices of positions summing to zero. The preceding recovery proves the required algebraicity. We can take
$$
               h=3^9 2^{(27Lp)^2},\qquad q=8p+5 .
$$
Indeed allow the two elliptic addition charts for each needed evaluation at a distinct point. Each summand has denominator degree at most two and numerator degree at most five, and each equation uses at most $4p$ such summands plus constants.

Thus with $D_0=1$, $D_{j+1}=h q^{27m} D_j^{28}$, the number of cosets satisfies $3^{\dim U-t}\le D_m$. Taking
$$
          s_*(p)=4+\lceil\log_3(p+1)\rceil+t+\lceil\log_3 D_m\rceil
$$
excludes every high visit under (1). Here $p\ge1$ whenever $W$ is proper. Since $L\le12p$, $\log D_m=\exp(O(p^2))$, as claimed. The [real estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) completes the bound on the other coordinates.
