# Linear optimizer bits at every positive rank density

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The shift formula](active-rank.md#the-support-with-three-term-relations-allowed) · [The earlier sampling bound](dependent-heights.md#finding-the-blocks-by-sampling-columns) · [Finite checks](check_signed_classes.py)

## The height theorem

Use the [neutral cubic block model](active-rank.md#the-sharp-bound) with
$r\ge2$ nonzero, projectively distinct ternary columns $a_i$. Allow
three-term dependencies, all positive rational weights and arbitrary
rational lower terms. Work in a rational subpolyhedron of the nonnegative
orthant on a full-rank rational affine lattice. Write $L$ for the total
explicit binary input length.

**Theorem 1.** Fix any rational $\delta>0$. If the ternary rank is at
least $\delta r$, every point in a supplied rational sublevel has
$O_\delta(L)$ bits per coordinate, including the threshold in $L$.
A nonempty feasible set has an attained minimum and **every optimizer**
has $O_\delta(L)$ bits per coordinate without a supplied threshold.
The constants are computable.

The same assertion holds with the following possibly larger rank.
Write one formal basis vector for each block and impose only the
ternary relations from comparing representations of the same occupied
degree, as specified below. Take the dimension of this quotient.
One may also take a set $B$ of at least $4/\delta$ blocks, kill all
generators outside $B$ in the quotient, and require only that its
remaining dimension be at least $\delta |B|$.

The [threshold, value, lexicographic optimizer and parity classifications](dependent-complexity.md#the-complexity-theorem)
therefore hold at every fixed positive rank density $\delta\le2/3$.
The same lower bounds already hold in rank $2r/3$.
The height proof uses OpenAI's joint prime count through the
[fixed-dimensional real-place estimate](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places).

The point of summing inside a class is that individual vertices can
have many neighbors. Two sums of normalized offsets retain only
boundedly many terms, even if no estimate for any individual offset
is available. The class sizes in this argument depend on $1/\delta$.
The result leaves open systems of vanishing rank density such as the
[growing saturated rectangle](quadratic-tube.md#the-degree-two-obstruction).

## Comparing signed representations

Remove rational translations in the two nonshared slots of each
block as in the [slot reduction](active-rank.md#the-support-with-three-term-relations-allowed).
In the quadratic $G$ of that reduction use the following representations
of each degree $h$ occupied by a cross term.

* A pair of signed slots $(i,s),(j,t)$, $i\ne j$, has degree
  $s a_i+t a_j$, with $s,t\in\{1,-1\}$. Use the actual nonzero cross
  terms, once each.
* If $h=s a_i$, include the single signed slot $(i,s)$ representing
  the reference product with the shared coordinate $x$, even when
  its coefficient is zero.

Write $v_R$ for the value of the term at the direction. Then
$\sum_{R:\,\deg R=h}v_R=0$ in each degree. Write $P_{i,s}$ for the
sum of values using slot $(i,s)$. These are precisely the two slot
sums denoted by $P_i,T_i$ in the reduction.

For two distinct representations at the same degree, subtract their
signed incidence vectors over $\mathbf F_3$. Call this a comparison.
Its support has size three or four and is the union of the two
supports. Indeed two different pairs sharing a vertex must use opposite
signs there by projective distinctness. A singleton cannot meet a pair
at its degree, since this would make the other column zero or
proportional to the first. Thus even the coefficient at a repeated
vertex is nonzero. The comparison holds as a relation among the
$a_i$. Consequently the space $V$ on $r$ formal generators $e_i$
modulo all comparisons maps onto the span of the actual columns.

**Multiplicity bound.** At most 1000 comparisons contain any given
three vertices, even counting both orders. There are at most five
possible supports. Apart from the triple itself, signs on the triple,
up to simultaneous reversal, determine the projective class of the
fourth column. For a support of size four there are at most six
ordered partitions into pairs and sixteen sign choices. For size three
there are six ordered singleton-pair partitions with eight choices of
signs, or six ordered overlapping pairs with sixteen choices. Hence
$4\cdot96+48+96<1000$ suffices. This bound uses the original columns
even when the later quotient identifies some of them.

## Two signed sums on a small class

Take a further quotient of $V$ by any set of the generators. Partition
the indices with nonzero images into projective classes. For a class
$I$ choose signs $\eta_i$ so that all images of $\eta_i e_i$ have
the same nonzero value. Say that a comparison pairs $i\in I$ if
there is another $j\in I$ in its support such that the two contributions
to the comparison, including their coefficients, sum to zero in the
quotient.

**Lemma 2.** Suppose $|I|\le K$ and at each $i\in I$ at most $D$
comparisons containing $i$ fail to pair it. Then both sums
$$
                  S_{I,s}=\sum_{i\in I} P_{i,s\eta_i},
                    \qquad s=\pm1,                                \tag{1}
$$
are sums of boundedly many individual readings, with a bound depending
only on $K,D$.

Mark every degree of a pair internal to $I$ and every degree of a
comparison failing the stated pairing at some class vertex. At most
$4\binom K2+KD$ degrees are marked. In any other degree that meets
$I$, every representation meets $I$ exactly once. Indeed comparing
one meeting $I$ with one avoiding $I$ gives an unpaired vertex.
Moreover all these occurrences have the same sign after orientation.
Two different ones on the same vertex would use opposite signs, leaving
only one class vertex in the comparison. On two distinct vertices the
pairing in the comparison says exactly that the two oriented signs
agree. This includes comparison with a singleton. Thus all values of
this degree enter just one sum in (1), where their sum is zero.
For a marked degree, any one signed slot determines its partner if
a pair exists. At most $2K+1$ representations of that degree meet
$I$, each contributing at most twice. This proves the lemma.

## Finding the classes

**Lemma 3.** Fix $0<\delta\le1$ and a set $B$ of blocks. Suppose that
after killing the generators outside $B$, the quotient has dimension
at least $\delta |B|$. A further quotient by generators has at least
$\delta |B|/2$ nonzero projective classes satisfying Lemma 2 with
constants depending only on $\delta$.

Let
$$
 K=\lceil4/\delta\rceil,\qquad \rho=\delta/8,\qquad
 (2K+1)(1-\rho^3)^m\le\delta/8
$$
with $m$ a positive integer. Set $A=2000m$ and $D=6Am$.
At a vertex $i$ normalize each incident comparison to coefficient
one at $i$. Call $(j,\epsilon)$ frequent there if $j\ne i$ has
coefficient $\epsilon$ in at least $A$ of them. We do this on the
original supports, before any quotients.

Independently sample each generator in $B$ with probability $\rho$
and kill the sample as well. For a frequent $(j,\epsilon)$ the
equation
$$
                            e_i+\epsilon e_j=0                     \tag{2}
$$
holds in the new quotient except with probability at most
$(1-\rho^2)^m$. Indeed choose $m$ comparisons with disjoint
remainders off $i,j$. At each choice at most $2\cdot1000$ comparisons
are lost by the multiplicity bound. Each remainder contains one or
two vertices. Killing all its vertices has probability at least
$\rho^2$, independently for these disjoint sets, since vertices
outside $B$ are already killed.

At $i$ also consider the comparisons with **no** frequent signed
partner there. If more than $D$ occur, choose $m$ with disjoint
remainders off $i$. A chosen remainder has at most three vertices,
each occurring in fewer than $2A$ such comparisons by considering
the two signs. Greedy choice therefore works. Except with probability
at most $(1-\rho^3)^m$, one whole remainder is killed and $e_i=0$.

For each $i\in B$ test (2) on all its frequent signed partners if
there are fewer than $K$ distinct partner vertices. Otherwise test
one frequent sign at each of $K$ distinct vertices chosen in advance.
Also test the zero conclusion whenever the preceding count exceeds
$D$. The probability of any failure at $i$ is at most $\delta/8$.
If $i$ passes and lies in a nonzero class of size at most $K$, the
second choice of partner list was impossible, since (2) would supply
$K$ other vertices in that class. Thus every comparison with a
frequent partner pairs $i$, and at most $D$ comparisons remain.

The number of nonzero classes is at least the dimension of the new
quotient, hence at least $\delta |B|$ minus the sample size. Discard
classes larger than $K$ and those containing a failed vertex. The
expected number left is at least
$$
          \bigl(\delta-\rho-1/(K+1)-\delta/8\bigr)|B|
                         \ \ge\ \delta |B|/2 .
$$
This proves Lemma 3. No independence between different vertex tests
is needed.

## Four small linear forms

Assume first that $|B|\ge4/\delta$, taking all blocks for the
global rank hypothesis. Keep two of the classes given by Lemma 3.
Put $H=2^{O(L)}$, including a grid denominator $M$ and the threshold.
By the [transverse estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection),
it suffices to bound $x\ge2$. Denote the translated grid entries by
$X_{i,s}$, the corresponding directional entries by $d_{i,s}$,
and put $c_i=1/(9\lambda_i)$ with $\lambda_i$ the block weight.
With $b_i$ the common-coordinate translation of that block, set
$$
          D_{i,s}=X_{i,s}/d_{i,s}-x+b_i.
$$
The slot formula gives
$$
 \begin{aligned}
 D_{i,s}
   &=-c_i(2P_{i,s}+P_{i,-s})+O(H^{O(1)}x^{-1/2}),\\
 2D_{i,s}-D_{i,-s}
   &=-3c_i P_{i,s}+O(H^{O(1)}x^{-1/2}).
 \end{aligned}
$$
Thus for each of the two classes and both signs we have a form
$$
       S_{I,s}+\sum_{i\in I}
                  \frac{2D_{i,s\eta_i}-D_{i,-s\eta_i}}{3c_i}
                         =O_\delta(H^{O(1)}x^{-1/2}).             \tag{3}
$$
The constants in these affine forms multiply a last coordinate $1$.

All four forms are defined in one field of bounded degree with
coefficient logarithmic heights $O_\delta(L)$. Indeed Lemma 2 leaves
only boundedly many marked terms. Each cross term uses two radicals.
Each singleton value is a rational multiple of its own slot radical,
even if many pairs enter its coefficient. To check the bit cost, for
a fixed degree each signed slot occurs in at most one pair. The
ratio of its product of two direction entries to the singleton
direction entry is rational. Its cube is the corresponding ratio of
rational cubes. Its denominator divides the denominator of that
reduced cube. The product of these denominators over the pairs,
apart from the common singleton factor, divides a product of fixed
powers of the numerators and denominators of the input radicands.
The common singleton factor is needed only once in a common
denominator. Clearing also the input quadratic coefficients gives
$O(L)$ bits for the sum, by the individual size bounds. The within-block
translation calculation uses only fixed-size rational systems per
block. For the selected blocks one common denominator still costs
$O_\delta(L)$ bits. This justifies the same grid convention after
translation.

Use $x$, the two slots in every selected block and the last
coordinate. The four forms are independent on the slot part alone.
For each class, restricting to any one member gives a nonsingular
two-by-two matrix because the two-by-two numerator matrix has
determinant three. Complete the four forms there by individual
$D_{i,s}$, then append $x$ and $1$. Each completing $D_{i,s}$ costs
$H^{O(1)}$ by the real estimate. The product of the absolute values
of the full basis is at most
$$
                          H^{O_\delta(1)} x^{-1}.
$$
The determinant has absolute value at least $H^{-O_\delta(1)}$
by the bounded degree and height. Clear the grid and take a
primitive integer tuple. This preserves the product upper bound
up to another factor $H^{O_\delta(1)}$ and gives ordinary size
at most $H^{O_\delta(1)}x$. The real-place theorem cited above,
with tolerance $1/2$, now bounds $x$ by $H^{O_\delta(1)}$ off
proper rational exceptional spaces.

On each such space use an integral normal of size $H^{O_\delta(1)}$
from the height bound there. A normal supported only on the last
coordinate is impossible. Otherwise the coefficient of $x$ after
substituting the direction is nonzero by rational independence of
the selected directional entries, including $1$ for $x$. It has
absolute value at least $H^{-O_\delta(1)}$ by fixed degree. The
remaining terms have size $H^{O_\delta(1)}$, giving the same height
bound. This proves the point assertion. For fewer than $4/\delta$
blocks in the global case the [bounded-neighbor theorem](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks)
applies directly.

Finally the [small feasible incumbent and integer search](dependent-complexity.md#from-a-local-height-to-the-optimizer)
apply unchanged. They give the assertions on actual optimizers and
the complexity upper bounds, completing the proof.
