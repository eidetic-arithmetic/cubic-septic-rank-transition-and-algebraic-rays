# Alternating Gram coordinates on a growing rectangle

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The field obstruction](cartesian-obstruction.md) · [A different product test](cartesian-products.md) · [Checks](check_alternating_gram.py)

## A fixed-size measurement

Fix $s\ge 8$ rows. Only the width $T$ has to be recorded, with $T\le H$, $H\ge2$. Consider
$$
 \frac{Y_{ik}}{E_i F_k}=x+A_{ik}+e_{ik},\qquad
 \frac{Z_{ik}}{E_i^2 F_k^2}=x+B_{ik}+f_{ik},
                       \qquad x\ge 2.                           \tag{1}
$$
Assume $|A|,|B|\le H^{O(1)}$, $|e|,|f|\le H^{O(1)}x^{-1/2}$ entrywise. Suppose $F_k^{-3}=\rho_k\in\mathbf Q^\times$ and
$$
                   M_{ij}=\sum_k\rho_k Y_{ik}Z_{jk},\quad i\ne j,
$$
are rational with a common denominator at most $H^{O(1)}$. No restriction is imposed on the fields of $A,B$. In the following, **small** means in a common real number field of bounded degree with absolute logarithmic height $O(\log H)$.

**Theorem 1.** Take small nonzero $E_i$ with all $s(s-1)$ elements $E_i E_j^2$, $i\ne j$, linearly independent over $\mathbf Q$. Suppose there is a space $W\subset\mathbf 1^\perp\subset\mathbf R^s$ of dimension $h$ with a small basis such that in that basis the restriction of the alternating form
$$
                          A B^{\mathsf t}-B A^{\mathsf t}          \tag{2}
$$
has small entries. For zero row sums of both arrays $A,B$ assume $\binom h2>2s+2$, and for arbitrary row sums assume $\binom h2>4s$. Then $x\le H^C$, effectively in the fixed bounds. For zero sums and $s=8$ one can take $h=7$.

### Three sizes before taking the alternating part

First assume $\sum_k A_{ik}=\sum_k B_{ik}=0$. The extension to arbitrary sums is below. Use the $s(s-1)+1$ rational entries $(M_{ij},1)$ and divide each off-diagonal entry by its own small factor $E_i E_j^2$ inside the linear forms. The resulting incomplete matrix satisfies
$$
 U_{ij}=T x^2+x\left(\sum_k e_{ik}+\sum_k f_{jk}\right)
                  +(A B^{\mathsf t})_{ij}+O(H^{O(1)}x^{-1/2}).
                                                                    \tag{3}
$$
The space of off-diagonal arrays of the form $a_i+b_j$ has dimension $2s-1$. Indeed every entry of $a$ has to be equal in the kernel, by comparing through a third index. It contains the constant arrays.

Covering the first two terms of (3) therefore costs just **one** factor $x^2$ and **$2s-2$** factors $x^{1/2}$ up to powers of $H$. More precisely take a basis of the annihilator of this space, extend to one of the annihilator of the constant arrays, then to the full dual. All the first forms are bounded by a power of $H$.

Inside the first annihilator start with
$$
                   w^{\mathsf t}(U-U^{\mathsf t})v
                              \qquad(w,v\text{ distinct basis vectors of }W),
$$
one per unordered pair. These $\binom h2$ forms use only off-diagonal entries. They are independent by the inclusion of the exterior square of $W$ in that of the row space. They annihilate the $a_i+b_j$ since $W\perp\mathbf1$. Use the last coordinate to subtract their small values on $A B^{\mathsf t}$, and include this last coordinate itself as a form. The basis completions use only fixed-size linear algebra over the small field. The full product is at most
$$
                    H^{O(1)}x^{\,s+1-\frac12\binom h2}.           \tag{4}
$$

Clear the common denominator of the rational point and make it primitive. This affects the bound by at most a power of $H$. Its size is at most $H^{O(1)}x^2$. Apply the [real-place product theorem from OpenAI's joint count](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) with a sufficiently small fixed tolerance. Away from its exceptional spaces the negative exponent proves the assertion. A proper exceptional space has an integral normal of size $H^{O(1)}$ by its height bound. If only the last coefficient is nonzero the equation is impossible. Otherwise the coefficient of $Tx^2$ on substitution into that normal is nonzero by the independence hypothesis. Its magnitude is at least $H^{-O(1)}$ by bounded field degree. The remaining terms are $O(H^{O(1)}x^{1/2})$, proving the bound there too.

With arbitrary row sums add $x(\sum_k A_{ik}+\sum_k B_{jk})$ in (3). This is still an array of the indicated form. Change the $2s-2$ exponents $1/2$ to $1$, obtaining $2s-\frac12\binom h2$ in (4). The exceptional-space comparison is unchanged with an error of order $x$ in place of $x^{1/2}$. ∎

## Saturated width in the Cartesian construction

Use the [orthogonal columns, proper coloring and orientation](cartesian-obstruction.md#choosing-the-lists-for-the-mixed-terms) on $N$ even rows, $N\ge900$, with width $T=2N-1$. The two columns of each edge color correspond to the two possible orders. Use the same convention for all edges of a color, with the smaller endpoint first in the forward direction. Keep $s$ first rows fixed. Take the same [objective and shifts](cartesian-obstruction.md#cancellation-for-arbitrary-edge-scales), with $c_i$ the vector of translations in row $i$ and arbitrary nonzero rational edge scales. We will allow an arbitrary division of the required dot product between the two endpoints on each directed edge. Keep all $c_i$ of sum zero.

Write $C$ for the matrix of the first $s$ translations. Let $\mathcal I$ consist of **both** columns for each edge color occurring among the first $s$ vertices, hence at most $s(s-1)$ columns. Project each row of $C$ orthogonally away from their span, obtaining $C_*$. Suppose the span of the differences between rows of $C_*$ has dimension $b$ with
$$
                       \binom{s-1-b}{2}>2s+2 .                   \tag{5}
$$

**Theorem 2.** Every point on the integer orthant in a supplied sublevel has $O(L)$ bits per coordinate, where $L$ is the total input length including the rational block data and threshold. The same holds on grids with their common denominator included. This covers, in particular, **all edge scales** if the dot products for edges leaving the first eight vertices are paid entirely by the other endpoint, in both directions. There are such inputs of polynomial size in $N$ for which the joint field of slope and offset of **every** pair of independent rational readings has degree $>3^{\lfloor\sqrt N/30\rfloor}$.

### Why only a bounded set of edge colors enters

Take $H=2^{O(L)}$. The [real sublevel estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) gives (1) with $Y,Z$ the original slots and
$$
 A=-C-(2P+V)/9,\qquad B=-C-(P+2V)/9,\qquad
 P_i=\sum_{j\ne i}\xi_{ij}g_{ij}u_{ij},\quad
 V_i=\sum_{j\ne i}\xi_{ji}g_{ji}u_{ji}.
$$
Here $g_{ij}=E_i/E_j$, $E_i=\pi_i^{-1/3}$, $F_k=\rho_k^{-1/3}$ and the primes are distinct. The factors $E_iE_j^2$ are independent by the radical basis. The entries and row sums have the required bounds, and the Gram denominator divides the square of the grid denominator. Bounded $x$ also bounds every other coordinate by the same real estimate.

Take $W=\mathbf1^\perp\cap\ker C_*^{\mathsf t}$, of dimension $s-1-b$. A small rational basis follows by minors, since $s$ is fixed and projecting onto each of the boundedly many orthogonal columns uses only sums of products and one division. In particular the total bit length of the input bounds linearly the bit size of each such dot product, by clearing common denominators before summing. From
$$
  2A-B=-C-P/3,\qquad 2B-A=-C-V/3
$$
we obtain
$$
   3(AB^{\mathsf t}-BA^{\mathsf t})=
     (C+P/3)(C+V/3)^{\mathsf t}-(C+V/3)(C+P/3)^{\mathsf t}.      \tag{6}
$$

Against $W$ the part of $C$ outside $\mathcal I$ vanishes. For colors outside $\mathcal I$ the partner of each retained vertex is exterior, so its outgoing column is forward and its incoming column backward. Consequently *every* outgoing column here is orthogonal to *every* incoming column, even in a different retained row. All these contributions disappear from (6). For each remaining color at most $s$ partners occur, one at each vertex by proper coloring. Thus the field needed to evaluate (6) on $W$ uses at most $s+s^2(s-1)$ row radicals. All entries are small. Theorem 1 gives the result.

### Keeping the obstruction

For an explicit rule with $s=8$, divide the required dot product equally on edges internal to the eight vertices or internal to their complement. For any edge between the sets assign the whole value to its exterior vertex. Do this also for the reverse edge. The orthogonal basis at each vertex gives the unique sum-zero $c_i$ satisfying these prescriptions. The neutral correction uses only $(c_i+c_j)\cdot u_{ij}$ for the indicated ordered edge, which is unchanged. Each of the first eight translations is now in the span of $\mathcal I$, so $b=0$. No other restrictions on $\xi$ occur.

In the [proof of the large-field obstruction](cartesian-obstruction.md#what-a-field-of-small-degree-would-allow) all comparisons imposing equations on the scales avoid the translations. With an unmarked row the two-row label excludes them, with an unmarked column one tests a row not used by the reading, and for marked supports one again tests an unused row. The equations are unchanged, so the [same grid exclusion](cartesian-obstruction.md#exclusion-with-polynomial-input-size) supplies edge scales of polynomial bit size. The new translations also have polynomial bit size by the same dot products. This proves Theorem 2. ∎

## What this leaves

The profiles in the construction with $T=2N-1$ exhaust the coordinate-sum-zero hyperplane. With the all-ones vector they fill $\mathbf R^T$, where the [diagonal product identity (2)](cartesian-products.md#the-array-theorem) is impossible, as seen on two coordinate vectors. The new measurement uses two **different** offset arrays and their alternating product. It works even if neither array admits a short description over a small field.

The equal division on **all** edges in the original example need not have the rank drop in (5). In that case $PV^{\mathsf t}$ still uses only the bounded set of colors, but (6) leaves the alternating part of $C_*(V-P)^{\mathsf t}$ involving exterior radicals linearly in $E_j$ and $E_j^{-1}$. The next step is to control precisely this linear remainder or to measure it separately at the same precision. One may also apply Theorem 1 whenever the residual alternating form itself becomes small on a large space, even if the translation projection has high rank.
