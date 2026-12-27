# Hardness with every quadratic cross coefficient positive

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Polynomial witness bits](witt-model.md#all-ranks-from-two-and-the-cost-of-minimization) · [The graph construction](orthant-hardness.md#a-graph-with-prescribed-weights) · [Exact checks](check_dense_hardness.py)

## The classification

Take the [neutral cubic block problem](active-rank.md#the-sharp-bound) on all nonnegative integer points. Use **all** projective columns over $\mathbb F_3$ in rank $s\ge2$. The cube classes come from distinct primes greater than three. The lower terms are rational, the leading block weights are positive rationals and the two neutrality conditions are promises.

**Theorem.** The weak and strict threshold problems are $\mathsf{NP}$-complete. The minimum and the lexicographically first minimizer are $\mathsf{FP}^{\mathsf{NP}}$-complete under polynomial-time metric reductions. Parity of a promised integer minimum is $\mathsf P^{\mathsf{NP}}$-complete. Hardness holds simultaneously with integer coefficients, all leading weights equal, and **all four quadratic cross coefficients between any two distinct blocks strictly positive**. Every minimizer in the reduction encodes an optimal independent set of the input graph. The number of blocks is linear in the number of vertices.

The upper bounds follow from [the full projective theorem](witt-model.md#all-ranks-from-two-and-the-cost-of-minimization), also with rational cuts and a full-rank rational affine lattice. The reductions below use neither. All size claims are for binary input. The products defining the radicands can grow faster than any fixed power of the number of vertices.

## Keeping corrections off the vertex slots

Use a graph of maximum degree three on $v\ge2$ vertices with positive integer weights $w_i\le W$. We use [the Boolean reductions](orthant-hardness.md#a-graph-with-prescribed-weights) there, including the transcript and parity choices. Put $J=2(W+1)$.

Color the graph greedily with colors $b_i\in\{0,1\}^2$. Give its vertices labels
$$
       a_i=(1,b_i,t_i)\in\mathbb F_3^s,\qquad
       s=3+\lceil\log_3 v\rceil ,
$$
using distinct $t_i$. These are projectively distinct. For every edge $ij$ the label $-a_i-a_j$ has a $2$ in a color coordinate. It cannot be any vertex label.

Complete these columns to the full projective list, with either sign for each new column. The slot labels in block $a$ are $a$ for $y_a$ and $-a$ for $z_a$. Thus each nonzero label occurs exactly once. Write $U_b$ for the slot with label $b$, $d_b$ for its direction entry, and $d_0=1$. In block $a$ these entries are $m_a^{-1/3},m_a^{-2/3}$ respectively, where $m_a$ is the product of the first $s$ primes greater than three with exponents given by $a$ in representatives $0,1,2$.

For slots of **different** blocks take the quadratic
$$
        R_{bc}=U_b U_c-\frac{d_b d_c}{d_{-b-c}^2}\,U_{-b-c}^2 .
$$
The displayed coefficient ratio is a positive rational with odd numerator and denominator by addition of labels. Every $R_{bc}$ vanishes at $d$. Let $P$ be the sum of $R_{a_i a_j}$ over edges, and $Q$ the sum of $R_{bc}$ over all unordered pairs of slots from distinct blocks. On the subspace retaining only the vertex slots $y_i=U_{a_i}$, $P$ restricts to the sum of $y_i y_j$ over edges. The squares subtracted in $P$ miss **all** the designated slots.

Use the sum of absolute coefficients as polynomial norm. Choose a positive odd $K$ making $\epsilon=2/K$ satisfy $\epsilon\|Q\|_1<1/64$. Set
$$
                              R=JP+\epsilon Q .
$$

## The exact linear term

Use a shared coordinate $t$. For an odd integer $S$ and an odd $B\ge 5$ to be chosen, translate the vertex $z$ slots by
$$
                 c_i=\frac{1+w_i/(S m_i)}{3B}
$$
and set $c_i=0$ on the other blocks. Denote the corresponding vector with all other entries zero by $c$. Use the cubic
$$
 F(t,U)=S\sum_i N_{m_i}(t,y_i,z_i-c_i)+R(U)+L(t,U),
 \qquad N_m(t,y,z)=t^3+my^3+m^2z^3-3mtyz .
$$
To specify $L$, define $D_i=d_{a_i}R_{y_i}(d)$ and $E_i=d_{-a_i}R_{z_i}(d)$ on **all** blocks. Choose the unique rational linear form satisfying
$$
           L(d)=\frac{1}{9S}\sum_i (D_i^2+D_i E_i+E_i^2)
                               -\nabla R(d)\cdot c.              \tag{1}
$$
Indeed the $d_b$ including $d_0$ are a rational basis. Products of basis elements reduce to rational multiples with odd denominators of single basis elements. These operations have polynomial bit cost by the explicit ternary table. All coefficients of $L$ have odd denominators and even numerators, since $R$ has this property and $S,B$ are odd.

The quadratic part vanishes at $d$, since $R(d)=0$ and translated norms add polars that vanish there. Along $td+c+e$, $e_t=0$, the coefficient of $t$ is
$$
  \sum_i\big[3S(u_i^2-u_i v_i+v_i^2)+D_i u_i+E_i v_i\big]
                               +\nabla R(d)\cdot c+L(d),
$$
where $u_i=e_{y_i}/d_{a_i}, v_i=e_{z_i}/d_{-a_i}$. The minimum of each bracket is $-(D_i^2+D_i E_i+E_i^2)/(9S)$. Thus (1) gives neutrality exactly.

Write the right side of (1) in the field basis, as coefficients of
$S^{-1},B^{-1},(BS)^{-1}$. First choose $S$ odd with
$$
       S>100(1+W+J\|P\|_1)
$$
large enough to make the first contribution to $\|L\|_1$ less than $1/128$. Take $B$ sufficiently large to give $\|L\|_1<1/64$. To choose the final size of $B$, take an integer $A\ge S$ bounding $\|F\|_1$ independently of $B$ above this cutoff. For instance use $\|L\|_1\le1$ and the sum of absolute coefficients in the other terms with $c_i$ treated as indeterminates, since $0\le c_i<1/2$. Require
$$
                   B^3>16A(1+20A)^3.
$$
Each of the successively chosen integers can be taken to be the next odd integer meeting the bounds, using sums, products and comparisons of numbers of polynomial bit length. Hence all choices take polynomial time.

## Comparing all points of the ordinary orthant

Give as integer objective
$$
                 G(x,U)=D_*[F(x-B,U)-F(-B,0)]
$$
with $D_*$ the product of the positive reduced denominators of the coefficients in brackets, an odd integer of polynomial bit length. Translation by $-B$ in the shared coordinate preserves the quadratic condition and the transverse minimum, since it replaces the transverse offset by its translate and the longitudinal parameter by $x-B$. It leaves every cross coefficient between distinct blocks unchanged before multiplication by $D_*$. These coefficients are all positive.

The origin costs zero. For $x\ge B$ the [uniform lower bound](orthant-hardness.md#an-elementary-bound-uniform-in-the-translation) gives $F(x-B,U)\ge-A(1+20A)^3$. Its proof uses only the norm lower bound, neutrality and the coefficient sum. Meanwhile $F(-B,0)\le -S B^3+B/64$, so no such point minimizes.

Call every slot other than the $y_i$ at vertices auxiliary. For $0\le x<B$ the mixed terms of the norms on unshifted blocks are nonnegative. At a vertex the translated $z_i$ contributes, relative to setting it zero,
$$
       S m_i^2[(z_i-c_i)^3+c_i^3]+3 S m_i(B-x)y_i z_i
                                \ \ge\ S z_i^3/4 .
$$
This uses $z_i=0$ or $z_i\ge1$ and $c_i<1/2$. Hence every nonzero auxiliary slot $u$ costs at least $S u^3/4$ before $R,L$. Setting it to zero removes only nonnegative cross terms. The squares and linear terms lost can cost at most
$$
               (J\|P\|_1+1/64)u^2+u/64 < S u^3/4 .
$$

After setting all auxiliary slots to zero, the shared cubes increase by at least $SB^2 x$ relative to $x=0$ for $0<x<B$, since $B^3-(B-x)^3\ge B^2 x$. The remaining mixed terms $3 S m_i(x-B)c_i y_i$ are nondecreasing, and the change of $L$ costs at most $x/64$. Thus $x=0$ is forced. There the cost before multiplying by $D_*$ is
$$
  \sum_i[S m_i(y_i^3-y_i)-w_i y_i]
       +J\sum_{ij\ {\rm edge}} y_i y_j + E(y),                  \tag{2}
$$
where $E$ is the restriction of $\epsilon Q+L$ at $t=0$ with auxiliary slots zero. In particular $\|E\|_1<1/32$, and its cross coefficients are nonnegative.

Replacing a coordinate $y_i\ge2$ by one strictly improves (2). Indeed the saving is at least $S(y_i^3-y_i)-W(y_i-1)-(y_i^2-1)/32>0$. On binary vectors $|E(y)|<1/32$. Deleting an endpoint of a selected edge therefore strictly improves the cost, and a loss of even one in the weight of an independent set cannot be made up by $E$. Thus every minimizer gives a maximum weight independent set. Rounding $-\min G/D_*$ to the nearest integer gives its weight. For either threshold test for weight at least $k$, use $-D_*(k-1/2)$. Finally $D_* E(y)$ is an even integer on integral vectors, since $E$ has even numerators, odd denominators and its terms in (2) become integral after scaling. On a minimizing vector this proves that the parity of $\min G$ equals the parity of the optimum weight. This gives all the stated reductions.
