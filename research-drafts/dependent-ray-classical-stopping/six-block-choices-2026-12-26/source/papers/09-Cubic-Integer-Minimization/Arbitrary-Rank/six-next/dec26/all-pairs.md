# Neutral dependence with arbitrarily many representations

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Three pairs](pairs.md#1-only-the-common-product-survives) · [Uniform coefficient heights](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) · [Exact identities](check_all_pairs.py)

## Only the common product can occur

Let $s\ge3$, with $h,p_1,\ldots,p_s$ independent ternary vectors. Use the $2s$ [pure cubic blocks](../opposite-products.md#1-a-distance-four-theorem) labelled
$$
                       p_i,\quad h-p_i\qquad(1\le i\le s)
$$
or their sign changes. Allow any independent positive rational cube classes, any positive rational block weights and arbitrary rational lower terms. Assume the quadratic term vanishes on the direction and the minimum of the next, transverse quadratic is zero.

**Theorem.** Every cross-block quadratic term has degree $h$ or $-h$. After dividing the evaluations of these terms by a generator $g$ of the radical line $K_h$ and by $g^2$ respectively, the two lists of rational coefficients have sum zero. Either both vanish or they are linearly independent. Conversely every two independent lists of sum zero can occur.

In particular, **every block has at most one neighbor**, even though the rank proportion $(s+1)/(2s)$ approaches $1/2$ and there are quadratically many other possible collisions. The hypothesis of [Theorem 1 on uniform heights](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) holds with $b=1$ for all these neutral systems. For fixed $s$ and all pairs touched, [the two powers of the moving-grid scale](dependent-heights.md#the-precise-scale-for-the-common-product) therefore require no hypothesis on the support. The example at [the limit of the sampling lemma](dependent-heights.md#finding-the-blocks-by-sampling-columns) cannot have zero transverse minimum, even after arbitrary adjustment of the lower terms that keeps its cross terms.

The proof studies the terms at other collisions. Whenever both directions of an edge remain, its two actual coefficients determine a point $(D,F)$ on a cubic
$$
                           F^2=(\alpha D+\beta)^2-4D^3 .
$$
On an oriented clique the drift equations prescribe the slopes of chords. Adding around triangles forces $\beta=0$. In this case the slopes permit an elementary order argument. No nonsingularity or rational point theorem for this cubic is needed.

## Two sets of equations on a signed graph

Set $e_i=p_i+h$, $e_{-i}=-e_i$, and use the orientation $e_i-h$ for the block indexed by $i$, with $i$ ranging over $\pm1,\ldots,\pm s$. The orientation only specifies which slot comes first. Every relation among the original columns has equal coefficients within each pair, with those coefficients summing to zero. Thus all weight-four relations are between two pairs. Besides the common product, every collision has just the two representations
$$
               e_i-e_j=(e_i-h)-(e_j-h)=(e_{-j}-h)-(e_{-i}-h)
                 \qquad (|i|\ne |j|).
$$
Let $x_{ij}$ be the evaluation of the first term in this signed comparison. It lies in $K_{e_i-e_j}$, and $x_{-j,-i}=-x_{ij}$. Write $w_i=w_{-i}>0$ for the sum of $1/(9\lambda)$ over the two blocks of pair $i$, and $d_i=-d_{-i}$ for the difference of their common-coordinate translations, taking block $i$ first.

With $B_i=\sum_{|j|\ne|i|}x_{ij}$, the contributions of the differences to the two slots of block $i$ are $B_i,-B_{-i}$. As in [the three-pair calculation](pairs.md#signed-indices-and-the-three-equations), the projection of the square completion to the span of the $e_i$ gives
$$
        \sum_{i=1}^s\bigl[w_i(B_i^2-B_iB_{-i}+B_{-i}^2)
                                +d_i(B_i-B_{-i})\bigr]\in\mathbb Q .
$$
Indeed products with one common degree and one difference still have nonzero $h$ coordinate, and the block labels all have nonzero $h$ coordinate.

Compare $e_j-e_i$ and $-e_i-e_j-e_k$ for indices of distinct absolute values. A sum over an index from now on uses both signs, excluding all displayed absolute indices unless specified.
$$
\begin{aligned}
 0&=(w_i+w_j)x_{ij}^2+(d_i+d_j)x_{ji}
                              +\sum_k w_k x_{jk}x_{ki},\\
 0&=w_i x_{ij}x_{ik}+w_j x_{ji}x_{jk}+w_k x_{ki}x_{kj}.
\end{aligned}
$$
In the first equation the square is counted at both ends, while the two steps through $k$ use opposite slots there. In the second they use the same slot and the coefficient has been divided by two.

Put $y_{ij}=w_iw_j x_{ij}$ and $a_i=1/w_i$. Define
$$
\begin{aligned}
 D_{ij}&=y_{ij}y_{ji}, &
 S_{ij}&=y_{ij}^3+y_{ji}^3, &
 F_{ij}&=y_{ij}^3-y_{ji}^3,\\
 \Delta_{ijk}&=y_{ij}y_{jk}y_{ki}-y_{ji}y_{kj}y_{ik}.
\end{aligned}
$$
The first two quantities are symmetric, the third antisymmetric and the last alternating. On any occupied edge both $F_{ij}$ and $S_{ij}$ are nonzero, since nonzero readings on opposite radical lines cannot be equal up to sign. Multiply the first equation by $x_{ij}$, subtract its reversal and multiply by $w_i^2w_j^2$. In the second equation also use simultaneous sign reversal. We obtain
$$
 \begin{aligned}
    0&=(a_i+a_j)F_{ij}+\sum_k a_k\Delta_{ijk},                    \tag{1}\\
    0&=y_{ij}y_{ik}+y_{ji}y_{jk}+y_{ki}y_{kj}
      =y_{ji}y_{ki}+y_{ij}y_{kj}+y_{ik}y_{jk}.                   \tag{2}
 \end{aligned}
$$

## Single arrows cannot survive

Draw the arrow $i\to j$ when $y_{ij}\ne0$. Suppose it is single, so $y_{ji}=0$. For any $k$ with $\Delta_{ijk}\ne0$ the arrows $j\to k\to i$ exist. If either remaining reverse arrow occurs, (2) gives
$$
                 y_{ij}y_{ik}+y_{ki}y_{kj}=0,\qquad
                 y_{ij}y_{kj}+y_{jk}y_{ik}=0 .
$$
Consequently $y_{jk}y_{ki}=y_{ij}^2$ and $\Delta_{ijk}=F_{ij}$. Positivity in (1) requires a triangle $i\to j\to k\to i$ consisting entirely of single arrows.

There is at most one such triangle through the arrow. Two single outgoing arrows to vertices of distinct absolute values violate (2). If both $k$ and $-k$ complete the triangle, the single arrow $j\to-k$ also gives the single arrow $k\to-j$ by sign reversal and transposition. This violates the same condition at $k$, which already has $k\to i$.

Put $P=y_{ij}y_{jk}y_{ki}\ne0$ for this unique triangle. The three equations (1) on its successive arrows now read
$$
            c_{ij}y_{ij}^3=-a_k P
$$
and the cyclic versions, with $c_{ij}\ge a_i+a_j>0$, since the other nonzero contributions are copies of $F_{ij}$. Multiplication gives $P^3$ equal to a negative multiple of itself. This excludes every single arrow.

## The cubic on a clique

In the remaining undirected graph all edges carry both arrows. Two successive edges close to a triangle whenever the three absolute indices are distinct, by (2). Each nontrivial connected component therefore contains all edges between vertices of distinct absolute indices. Indeed, along a shortest path of length at least two, vertices two apart must be antipodes. A shortest path of length at least three would start $i,j,-i,-j$, where the last and first vertices are already joined by the reversal of the middle edge. Thus a component either uses one sign of each of its indices or contains both signs of every index it uses, since the negative of a component is also a component. At least three absolute indices are needed by (1).

Take a clique of vertices of distinct absolute indices. Temporarily call one vertex $0$ and put
$$
 u_i=y_{0i},\quad v_i=y_{i0},\quad D_i=D_{0i},\quad
 F_i=F_{0i},\quad S_i=S_{0i}.
$$
For every two of its other vertices the two equations (2) are
$$
       v_i y_{ij}+v_j y_{ji}=-u_i u_j,\qquad
       u_j y_{ij}+u_i y_{ji}=-v_i v_j .
$$
If $D_i=D_j=D$, compatibility gives $(u_i u_j)^3=D^3$, hence $u_j=v_i$, impossible on distinct radical lines. Thus $D_i\ne D_j$ and
$$
                 y_{ij}=\frac{v_i v_j^2-u_i^2u_j}{D_i-D_j}.      \tag{3}
$$
In particular on a triangle all three $D$ values are distinct.

There are common $\alpha,\beta$ on the clique with
$$
                            S_{ij}=\alpha D_{ij}+\beta .          \tag{4}
$$
Here are the identities giving this fact and the second chord that we will use. Take $\alpha=(S_i-S_j)/(D_i-D_j)$, $\beta=S_i-\alpha D_i$ initially for one pair and put $T=(F_i+F_j)/(D_i-D_j)$. Substitution of (3) and its reversal gives
$$
\begin{aligned}
 S_{ij}&=S_i+\alpha(D_{ij}-D_i),\\
 F_{ij}&=F_i+T(D_{ij}-D_i),&
 \Delta_{0ij}&=F_i-TD_i .                                       \tag{5}
\end{aligned}
$$
For any three other vertices $i,j,k$, substitute (3) in the first sum in (2). After multiplication by $(D_i-D_j)(D_i-D_k)(D_j-D_k)$ it becomes
$$
              u_i u_j u_k\det\begin{pmatrix}
                      S_i&S_j&S_k\\ D_i&D_j&D_k\\ 1&1&1
                              \end{pmatrix}.
$$
Thus the same $\alpha,\beta$ work throughout. All these expansions are also checked in the [identity script](check_all_pairs.py).

If the component includes both signs of at least four absolute indices, (4) is common to all its edges. Indeed changing one sign of a full choice of representatives preserves a triangle, which determines the line uniquely. Reversing all signs leaves $D$ unchanged and negates $S$. This forces the line to be zero, impossible. If the component includes both signs of just three absolute indices, apply [the full-support argument for three pairs](pairs.md#4-full-support). The equations there apply exactly, including the coefficients at $-e_i$ since no difference edge leaves this component. This excludes such components.

## The slopes add on four vertices

A remaining component is a clique with one sign per index. On a directed triangle there is a unique scalar $t_{ijk}$ such that
$$
      F_{ij}=t_{ijk}D_{ij}+\Delta_{ijk},                         \tag{6}
$$
and the cyclic versions hold with the same slope. This follows from (5), with $t_{0ij}=T$. These slopes are alternating. The three $D$ values are the distinct roots of
$$
             4D^3+(tD+\Delta)^2-(\alpha D+\beta)^2=0,            \tag{7}
$$
by $F^2=S^2-4D^3$.

We claim that on any four distinct vertices
$$
                    t_{ij\ell}+t_{jk\ell}+t_{ki\ell}=t_{ijk}.    \tag{8}
$$
Here is a direct verification including singular cubics. Name the vertices $0,1,2,3$ and put
$$
 (D_1,D_2,D_3)=(A,B,C),\qquad (F_1,F_2,F_3)=(x,y,z),\qquad
 T=t_{012},\quad U=t_{013},\quad V=t_{023}.
$$
Then $T=(x+y)/(A-B)$ and similarly for $U,V$. The sum of roots in (7) gives $D_{12}=(\alpha^2-T^2)/4-A-B$ and likewise $D_{13}=(\alpha^2-U^2)/4-A-C$. By (5),
$$
 \begin{aligned}
 &4(A-B)^2(A-C)^2(B-C)
   \bigl[F_{12}+F_{13}-(T+V-U)(D_{12}-D_{13})\bigr]\\
 &\quad=\bigl(2Ax+Ay+Az-Bx-Bz-Cx-Cy\bigr)
           \sum_{\rm cyc}(B-C)(-4A^3+\alpha^2 A^2-x^2).
 \end{aligned}
$$
The second factor vanishes since $-4A^3+\alpha^2 A^2-x^2=-2\alpha\beta A-\beta^2$. Divide by $D_{12}-D_{13}\ne0$ to obtain $t_{123}=T+V-U$. This proves (8).

## Positive weights exclude the remaining cliques

Let $a=\sum_i a_i$ over the clique and $r_{ij}=F_{ij}/D_{ij}$. Equations (1) and (6) give
$$
              a r_{ij}=\sum_{k\ne i,j}a_k t_{ijk} ,               \tag{9}
$$
since outside the component the triangle product vanishes. Add this around a triangle. For every fourth vertex use (8), giving
$$
                         r_{ij}+r_{jk}+r_{ki}=t_{ijk}.            \tag{10}
$$
Also $\sum_{j\ne i} a_j r_{ij}=0$ at each vertex, directly from (9) by alternation.

By (6) and (10), writing $t=t_{ijk}$, $\Delta=\Delta_{ijk}$,
$$
                  0=2t+\Delta\sum_{\rm cyc}1/D_{ij}.
$$
The reciprocal sum from (7) gives $\beta(\alpha\Delta-t\beta)=0$. If $\beta\ne0$ then $F/S$ is constant on the triangle. This makes $y_{ij}^3/y_{ji}^3$ the same on its three directed edges, contrary to the distinct radical lines of the ratios $y_{ij}/y_{ji}$. Thus $\beta=0$ and $\alpha\ne0$.

Set $P=y_{ij}y_{jk}y_{ki}$ and $Q=y_{ji}y_{kj}y_{ik}$. The product of the three roots in (7) is $PQ$, so $4PQ=-(P-Q)^2$, giving $P=-Q$ on every triangle. The ratios $R_{ij}=y_{ij}/y_{ji}$ now satisfy $R_{ij}R_{jk}R_{ki}=-1$. Hence there exist nonzero real $z_i$ with $R_{ij}=-z_i/z_j$, by fixing one vertex. Their absolute values are distinct since $R_{ij}\ne\pm1$. As $S_{ij}=\alpha D_{ij}$,
$$
           r_{ij}=\alpha\,\frac{R_{ij}^3-1}{R_{ij}^3+1}
                 =\alpha\,\frac{z_i^3+z_j^3}{z_i^3-z_j^3}.
$$
Choose $i$ maximizing $|z_i|$. All the $r_{ij}$ have the same strict sign, contradicting $\sum_{j\ne i} a_j r_{ij}=0$.

Only the common product remains. At each of $h,-h$ the evaluations sum to zero. The [two equations for the remaining lists](pairs.md#5-the-remaining-two-columns-of-coefficients) hold unchanged with $s$ entries. If one list vanishes both do, and proportional nonzero lists would force $g$ rational. Conversely two independent lists prescribe two independent rational equations on the $s$ translation sums, always soluble. A rational linear term in $x$ adjusts the constant of the completed square to zero. This proves the theorem.
