# Three pairs with a common product

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The neutral obstruction](triple.md#1-a-neutral-end-with-three-representations) · [The other six-block code](fourth.md#1-the-six-block-decision) · [Exact support and coefficient checks](check_pairs.py)

## 1. Only the common product survives

**Theorem 1.** For the first six-block code with columns $p_i,q_i=h-p_i$ for $1\le i\le3$, with $h,p_1,p_2,p_3$ independent in the ternary space, every neutral stationary end has cross-block quadratic part supported at the two signed degrees $h,-h$. This holds for every choice of independent cube classes, all positive rational block weights, all rational separate translations and all rational lower terms, in the [distance-four setting](../opposite-products.md#1-a-distance-four-theorem). At each of these two degrees let the triple of coefficient values be taken in the order of the three pairs. Either both triples vanish or they form a rational basis of the plane of sum zero after dividing out their respective radicals.

Thus if either of the two triples is absent, or if they are proportional after rescaling, exact optimization follows from the [two recovered cubic fields](../opposite-products.md#3-decision-and-scope). Otherwise the common product case is necessary, and [it does occur](triple.md#1-a-neutral-end-with-three-representations). The theorem gives a reduction to that case without the large-denominator restriction of the [row construction](rows.md#5-a-distance-four-application-with-no-affine-norm). The unrestricted last height in that case remains open.

### Signed indices and the three equations

Write $e_i=p_i+h$, so $p_i=e_i-h$, $q_i=-e_i-h$. Extend indices by $e_{-i}=-e_i$ and put $b_i=e_i-h$ for either sign. The six blocks are $b_i$ for $i=\pm1,\pm2,\pm3$. A minus sign on the *index* exchanges paired blocks. A minus on the *column* exchanges its two slots.

The only weight-four words are differences of two pairs. Hence apart from $h,-h$ every collision has the form
$$
             e_i-e_j=b_i-b_j=b_{-j}-b_{-i},\qquad |i|\ne |j|.
$$
Write $x_{ij}$ for the value on the first representation and $-x_{ij}$ on the second. Thus $x_{-j,-i}=-x_{ij}$, and $x_{ij}$ belongs to the radical line $K_{e_i-e_j}$ in the notation of [the opposing equations](../opposite-products.md#2-the-two-opposing-equations). There are twelve different signed degrees.

Let $w_i=w_{-i}>0$ denote the sum of the two positive numbers $1/(9\lambda)$ in pair $i$. Put $d_i=-d_{-i}$ equal to the common-coordinate translation of block $b_i$ minus that of $b_{-i}$. Define
$$
                      F_i=\sum_{|j|\ne|i|}x_{ij}
$$
where the sum takes both signs of the two other indices. The contributions of these twelve degrees to the two slots of $b_i$ are $(F_i,-F_{-i})$. Since every signed column has nonzero $h$ coordinate in the basis $h,e_1,e_2,e_3$, and mixing a term of degree $\pm h$ with a difference cannot give a pure difference-space degree, the [square completion](fourth.md#1-the-six-block-decision) gives
$$
    \sum_{i=1}^3\{w_i(F_i^2-F_iF_{-i}+F_{-i}^2)
                          +d_i(F_i-F_{-i})\}\in\mathbb Q .          \tag{1}
$$
Products of two $h$ terms or their opposites cannot affect a nonzero degree in the difference space either.

For signed indices $i,j,k$ of distinct absolute values, compare the coefficients of $e_j-e_i$, $-e_i$ and $-e_i-e_j-e_k$ in (1). They give
$$
\begin{aligned}
0={}&(w_i+w_j)x_{ij}^2+(d_i+d_j)x_{ji}
                  +w_k(x_{jk}x_{ki}+x_{j,-k}x_{-k,i}),             \tag{2}\\
0={}&(2w_i-w_j)x_{ij}x_{i,-j}
                      +(2w_i-w_k)x_{ik}x_{i,-k},                   \tag{3}\\
0={}&w_ix_{ij}x_{ik}+w_jx_{ji}x_{jk}+w_kx_{ki}x_{kj}.              \tag{4}
\end{aligned}
$$
In (4) divide by two. For example, in (3) the product $x_{ij}x_{i,-j}$ occurs with coefficient two at $i$ and minus one at $j$. The [coefficient check](check_pairs.py#L73) expands the complete expressions.

## 2. Thirty-six proper supports

The following finite step uses just zero patterns. The [script](check_pairs.py#L1-L71) enumerates all $2^{12}-1$ nonempty subsets of the ordered labels $(i,j)$ with $|i|<|j|$, reading $(i,j)$ and $(-j,-i)$ as the same occupied slot. Here are the exact tests and counts so the reduction can also be repeated independently.

* For every occupied $x_{ij}$ require an occupied cycle $(i,j,t)$ or $(j,i,t)$ for some $t=\pm k$, meaning all three successive directed entries, including the closing entry, are occupied. If $x_{ji}=0$ require the first orientation. Indeed multiply (2) by $x_{ij}$ and subtract the reversed equation multiplied by $x_{ji}$. The translation cancels, and $x_{ij}^3-x_{ji}^3$ is nonzero by the distinct radical lines and real cubing. This test rejects 3,222 subsets.
* For each of the eight choices of signs in (4) forbid exactly one occupied product. This rejects 804 more.
* In (3), if only the first product is occupied require $w_j=2w_i$, and similarly for the second. If both are occupied and one such equality is required, require both. Discard contradictory requirements. The script uses only directed cycles of doublings and the incompatibility of $w_j=w_k=2w_i$ with $w_k=2w_j$. This rejects 32 more.

There remain the full support and 36 subsets each contained in one signed triangle with both orientations allowed. This means a set of the six slots $ij,jk,ki,ji,kj,ik$ for one choice of signs, together with the identifications $x_{-j,-i}=-x_{ij}$. We handle these two cases separately.

## 3. One triangle and its reverse

By the cycle test choose the orientation in which the three forward entries are nonzero. Write
$$
 (x_{ij},x_{jk},x_{ki})=(w_k x,w_i y,w_j z),\qquad
 (x_{ji},x_{kj},x_{ik})=(w_k X,w_i Y,w_j Z).
$$
Use cyclic notation $x_1,x_2,x_3=x,y,z$ and $X_1,X_2,X_3=X,Y,Z$ for this section. Put $P=xyz$, $Q=XYZ$, $\Delta=P-Q$. The subtractions in the first support test give
$$
       x_t^3-X_t^3=-\kappa_t\Delta,\qquad
       \kappa_1=\frac{w_i w_j}{w_k(w_i+w_j)}
$$
and the cyclic versions, since only the chosen triangle contributes. In particular $\Delta\ne0$. The numbers $b_t=1+\kappa_t$ satisfy $b_t>1$ and
$$
                         \sum_t 1/b_t=2                          \tag{5}
$$
by using $1/w_i,1/w_j,1/w_k$ as the three weights in the ratios.

If $X,Y,Z$ all vanish, multiplying the three cube equations gives $P^3=-\kappa_1\kappa_2\kappa_3 P^3$, impossible. Otherwise (4) and its simultaneous sign reversal become
$$
              xZ+yX+zY=0,\qquad Xz+Yx+Zy=0 .
$$
Thus there are real $L,L'$ with
$$
        x^2-yz=L X,\qquad X^2-YZ=L' x                         \tag{6}
$$
and their cyclic versions. Indeed the two equations say that each vector is orthogonal to the two cyclic rotations of the other. Those rotations are independent since neither nonzero vector has all its entries equal, by the distinct radical lines. Their cross product gives (6).

Set $S=\sum b_t$ and $R=\prod b_t$. Multiplying (6) by $x,X$ respectively and subtracting gives $(L-L')xX=-b_1\Delta$ and its cyclic versions. Hence $L\ne L'$ and
$$
              x_t X_t=c b_t,\quad c=-\Delta/(L-L')\ne0,
              \qquad PQ=c^3 R,\quad LL'=cS .
$$
For the last identity apply the quadratic map $(x,y,z)\mapsto(x^2-yz,y^2-zx,z^2-xy)$ twice. The result is $(x^3+y^3+z^3-3xyz)(x,y,z)$, and the scalar is $L\sum x_tX_t$. The map does not vanish at either vector, by independence of their rotations.

From $x_t^3=P+L c b_t$ and $X_t^3=Q+L' c b_t$, multiplying gives
$$
                b_t^3=S b_t^2+\frac{P L'+Q L}{c^2} b_t+R .
$$
Since $b_t$ are distinct (equality would give equal nonzero $x_t$), they are all the roots of this monic cubic. By (5) the linear coefficient on the right is $-2R$. Therefore
$$
 V=P+cL=Q+cL',\qquad
 V(P+Q)=2PQ+c(P L'+Q L)=0 .
$$
But $S>R$. Indeed $S/R=\sum_{i<j}1/(b_i b_j)>1$ by expanding in the three positive numbers $1-1/b_t$ that sum to one. If $V=0$ then $PQ=c^2 LL'=c^3 S$, impossible. If $P+Q=0$ then $c<0$ and $V^2=P^2+c^2 LL'=c^3(S-R)<0$, also impossible. This excludes every proper support.

## 4. Full support

Call an absolute index $i$ balanced when
$$
              r_{ij}r_{i,-j}=r_{ik}r_{i,-k},
                   \qquad r_{ij}=x_{ij}/x_{ji}.
$$
This is unchanged on reversing the sign of $i$. By dividing (3) by its simultaneous sign reversal, the index is balanced unless $w_j=w_k=2w_i$. Since the weights are positive at least two indices are balanced. Take them to be $j,k$.

For signed choices in this order write
$$
          A=r_{ij},\quad B=r_{jk},\quad C=r_{ki},\qquad R=ABC .
$$
Flipping the sign of $j$ or $k$ leaves $R$ unchanged by balance and $r_{-j,-i}=r_{ij}$. Thus $R$ depends at most on the sign of $i$. Divide (4) and its sign reversal by $x_{ij}x_{jk}x_{ki}$. The vector
$$
                (w_i/x_{jk},w_j/x_{ki},w_k/x_{ij})
$$
is perpendicular to $(1/C,1/A,1/B)$ and $(1/A,1/B,1/C)$. These two vectors are independent. Otherwise the real numbers $A,B,C$ would all be equal, impossible since $r_{ij}$ lies on the radical line of degree $e_j-e_i$ and similarly at the other two slots. Taking their cross product yields a common nonzero constant $E$ on this triangle with
$$
    x_{ij}=w_k E\frac{A^2}{A^3-R},\quad
    x_{jk}=w_i E\frac{B^2}{B^3-R},\quad
    x_{ki}=w_j E\frac{C^2}{C^3-R}.                             \tag{7}
$$
All denominators are nonzero by the nonzero entries of the perpendicular vector.

For each fixed sign of $i$ the constant $E$ is the same for all signs of $j,k$, by applying (7) on the unchanged edge of each flip. Compare the two signs of $i$ on the edge $jk$. We obtain
$$
                    \frac{E_+}{B^3-R_+}=\frac{E_-}{B^3-R_-}
$$
for both $B=r_{jk}$ and $B=r_{j,-k}$. These have distinct cubes since they lie on distinct radical lines and are real nonzero. Thus $E_+=E_-$ and $R_+=R_-$. Reversing all signs gives $R=1/R$. In (7) the ratio $x_{-i,-j}/x_{ij}$ must be $-1/A$ by definition and equals $-R/A$ by the formula for $R=\pm1$. Consequently $R=1$. On every triangle the two opposite products are therefore equal. Subtracting the reversed equation in (2) after multiplication as in §2 forces $x_{ij}^3=x_{ji}^3$, a contradiction. This excludes full support.

## 5. The remaining two columns of coefficients

We have eliminated all twelve signed degrees, leaving $h,-h$. On choosing a fixed nonzero $g$ in $K_h$, the remaining values on the three pairs have the form $g u_i,g^2 v_i$ with rational lists of sum zero. Write $B_i$ for the sum of the two common-coordinate translations in pair $i$. Projecting the completed square onto $h,-h$ gives
$$
 B\cdot u=-g^3\sum_i w_i v_i^2,\qquad
 B\cdot v=-\sum_i w_i u_i^2 .                                   \tag{8}
$$
If one list vanishes then both do. If $v=t u$ and $u\ne0$ then $t^3g^3=1$, impossible for rational $t$. For independent lists the equations simply prescribe two independent linear functionals on $B$. The remaining constant of the completed square is rational, so a rational linear term in the common coordinate supplies it. This proves Theorem 1 and identifies exactly which neutral cases require further arithmetic.
