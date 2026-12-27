# Dense neutral cubics can defeat every small-field linear projection

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Uniform height from local data](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) · [Block conventions](active-rank.md#the-sharp-bound)

## A simultaneous obstruction for all choices of rows

Let $s\ge4$, $n=3^s$ and take all $r=(n-1)/2$ projective columns of $\mathbb F_3^s$ with one representative each. Use distinct primes greater than three as generators of the cube classes and weight one on each cubic. Write $d$ for the direction and $a$ for the minimizing offset with $a_0=0$. The $n$ entries of $d$ are a rational basis of the radical field $K$ of degree $n$.

**Theorem.** There are rational neutral objectives with **every possible quadratic cross coefficient nonzero** and with the following property. Choose any four independent rational rows $v_0,v_1,v_2,v_3$. Define
$$
         m_i=\frac{v_i d}{v_0d},\qquad b_i=v_i a-m_i v_0 a
                                  \qquad(1\le i\le3).
$$
Then
$$
              [\mathbb Q(m_1,m_2,m_3,b_1,b_2,b_3):\mathbb Q]
                                  \ \ge\ n/9.                     \tag{1}
$$
The property holds off a proper algebraic subset of the space of rational quadratics vanishing at $d$, with linear term chosen for neutrality. With the first $s$ permitted primes one can take **$O(n\log n)$ bits per coefficient**. These examples are computable.

The same lower bound holds for rational affine readings, since translation changes $b_i$ only by a rational constant plus a rational multiple of $m_i$. Choosing a different origin or scale of the stationary line does not change the data under consideration. These are precisely the directions and offsets obtained when the **first reading itself** parametrizes the projected line. Thus a reduction to four independent coordinates over a bounded-degree field cannot hold in general, even allowing arbitrary rational linear recombinations and a new longitudinal parameter. The bound concerns this type of reduction. It gives no lower bound on witness heights or on the cost of using different tests at different scales.

## All quadratics and the derivative of the center

Use a rational symmetric matrix $Q$ for the quadratic $X^{\mathsf T}QX$. The condition $d^{\mathsf T}Qd=0$ imposes $n$ independent rational conditions, because the monomials $X_0X_j$ already supply a basis of $K$. Thus the dimension of this space is $N=n(n-1)/2$. For example for every unordered pair of nonshared slots $i,j$, allowing repetitions, take
$$
             X_i X_j-c_{ij}X_0 X_{\ell(i,j)},\qquad
             d_i d_j=c_{ij}d_{\ell(i,j)} ,
$$
using the unique slot of the sum label, including slot zero. These quadratics give a rational basis. Write $q$ for its $N$ coefficients.

Let $C$ be the leading cubic, $H_d$ its Hessian at $d$. The transverse quadratic in the coefficient of $t$ of $f(td+e)$ is
$$
          \tfrac12 e^{\mathsf T}H_d e+2e^{\mathsf T}Qd+L(d)
                                       \qquad(e_0=0).
$$
The restricted Hessian is positive definite. Thus $a$ depends linearly on $Q$ over $K$, independently of $L$. We can always choose $L$ rational and unique to make the minimum zero, by expanding the required value in the basis $d$. Define the rational linear map
$$
                  A_q:K\to K,\qquad A_q(vd)=v a .
$$

Fix four rational rows as in the theorem. Consider the linear map in the **quadratic coefficients**
$$
             q\longmapsto
                  \bigl(A_q(v_i d)-m_i A_q(v_0 d)\bigr)_{i=1}^3
                    \quad\text{into }K^3.                         \tag{2}
$$

**Lemma.** The rational rank of (2) is at least $\lceil 3n/2\rceil$, for every choice of the rows.

**Proof.** Extend scalars to an algebraic closure and use the $n$ embeddings $\sigma$ of $K$. The conjugate directions $d_\sigma$ are a basis, by the nonsingular embedding matrix of a field basis. In this new basis the matrices $Q$ range over all symmetric matrices with zero diagonal. Indeed these are precisely the $n$ conditions $d_\sigma^{\mathsf T}Qd_\sigma=0$. Write the freely varying entries as edges
$$
                    u_{\sigma\tau}=d_\sigma^{\mathsf T}Qd_\tau
                          \qquad(\sigma\ne\tau).
$$
At a fixed $\sigma$ the vector $Qd_\sigma$ ranges over the annihilator of $d_\sigma$, using just the $n-1$ incident edges. Restriction to the nonshared coordinates is an isomorphism on this annihilator since $(d_\sigma)_0=1$. The same holds for the conjugate restricted Hessian, by its nonzero determinant. Solving for the conjugate offset therefore gives an isomorphism from the incident edge space to the space $e_0=0$.

The three rows $v_i-\sigma(m_i)v_0$ are independent, and their restrictions to $e_0=0$ stay independent. Indeed each kills $d_\sigma$. This gives a three-dimensional space of equations supported on the incident edges at $\sigma$. Choose pivot columns on the span of **all** the equation rows, so restriction to these columns is injective there. At least three pivot edges must touch each vertex, since the three-dimensional space there is supported on those incident edges. Each pivot has only two ends, proving the lemma. $\square$

## Allowing the rows and the field to move

Every candidate for the field in (1) is a subfield $E$ of $K$. There are only finitely many, since $K$ is a number field. Its degree $D$ divides $n$. A violation of (1) therefore requires $D\le n/27$.

Fix one such subfield. To include all choices of rows take parameters
$$
                 u\in K,\qquad m_i,b_i\in E\quad(1\le i\le3).
$$
They use $n+6D$ rational coordinates. In the situation of interest $u=v_0d\ne0$ and $1,m_1,m_2,m_3$ are independent over $\mathbb Q$. Conversely these conditions give four independent rows from $u,um_1,um_2,um_3$ by the basis property. The equations are
$$
                    A_q(um_i)-m_i A_q(u)=b_i .                   \tag{3}
$$
By the lemma the coefficient matrix on $q$ has a nonzero $h$-rowed minor for $h=\lceil3n/2\rceil$. Take all choices of this minor. On each chart solve just those $h$ equations, retaining $N-h$ free coordinates of $q$. Cramer's rule describes every possible bad $q$ in the image of one of finitely many rational maps with at most
$$
       P=N-h+n+6D\le N-5n/18
$$
parameters. Each has a common denominator and numerators of degree at most $2h+1$, since the coefficients on $q$ in (3) are bilinear in $u,m_i$. In particular each image lies in a proper algebraic subset, proving the simultaneous exclusion.

## Small rational data

Here are degree bounds to keep the entries small as $n$ grows. Write $l=2h+1$. For any integer $B\ge P$ the $\binom{N+B}{N}$ monomials of degree at most $B$ in $q$, after substitution and clearing the common denominator to power $B$, span a space of dimension at most $\binom{P+lB}{P}$. To get a strict dimension gap it suffices that
$$
                         B^{N-P}>N!(l+1)^P .
$$
Indeed the first count is at least $B^N/N!$ and the second at most $((l+1)B)^P$. A common $B$ of logarithm $O(n\log n)$ suffices by the bound on $N-P$. Thus every chart is covered by a nonzero rational polynomial of degree at most $B$.

There are at most $\binom{3n}{h}\binom Nh$ charts per field. The normal closure is contained in $K(\omega)$ for a primitive cube root of unity $\omega$, of degree at most $2n$. Even counting all subsets of its Galois group bounds the number of intermediate fields by $2^{2n}$. Multiplying the chart polynomials and all coordinate functions $q_j$ gives a nonzero polynomial of degree $B_*$ with $\log B_*=O(n\log n)$. On the grid $\{1,\ldots,B_*+1\}^N$ some value is nonzero by univariate interpolation in each coordinate. This gives the desired quadratic coefficients and ensures every cross coefficient occurs.

For the first $s$ primes each radicand and every rational factor in multiplying two basis elements have logarithmic height $O(s\log(s+1))$. Their denominators divide a fixed power of the product of these primes. Computing the offset by [the local formula](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) and expanding $\tfrac12 a^{\mathsf T}H_d a$ for the linear term uses only products of a bounded number of such entries and coefficients, summed over polynomially many indices. A fixed power of the same prime product times a bounded integer clears the denominators. This gives the asserted bit bound. The argument is constructive by computing subfields, chart minors, linear relations on monomials and then searching the indicated grid. No efficiency of that search is asserted.
