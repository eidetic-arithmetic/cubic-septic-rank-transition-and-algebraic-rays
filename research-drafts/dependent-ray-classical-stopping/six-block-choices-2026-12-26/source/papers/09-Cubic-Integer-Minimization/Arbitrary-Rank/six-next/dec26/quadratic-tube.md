# A quadratic test on every coordinate at once

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The saturated construction](cartesian-obstruction.md#cancellation-for-arbitrary-edge-scales) · [Equal division, including the affine and Gram tests](Equal-Division.tex) · [Finite checks](check_quadratic_tube.py)

## The degree-two obstruction

Use the saturated array of [Equal division](Equal-Division.tex), with even $N$, width $T=2N-1$, the given rational primes, any proper matching construction and either orientation at every edge. Fix the squared lengths from a rational orthogonal frame of the sum-zero space. Vary the frame by rational special orthogonal transformations on this space and vary all ordered scales independently. Use the **equal** split. Write $d,u$ for the direction and offset in the original coordinates, with $d_x=1$ and $u_x=0$.

**Theorem.** For all sufficiently large $N$ a nonempty rational Zariski open set of these parameters has the following property. For any field $L$ of degree at most $3^{\lfloor \sqrt N/12000\rfloor}$ over $\mathbb Q$, every polynomial $P$ over $L$ of degree at most two satisfying
$$
 P(td+u+w)=c+O(t^{-1/2}),\qquad c\in L,\quad w_x=0,\quad
                         \|w\|_\infty\le t^{-1/2}                  \tag{1}
$$
as $t\to+\infty$ is constant. One can take positive integral scales and a rational frame of polynomial bit length if the initial frame and primes have polynomial bit length.

Both the field and the polynomial can be chosen after seeing the full array. There are no restrictions on the coefficients, the number of rows and positions used, or which entries are multiplied. In particular, varying the weights from position to position and adding arbitrary affine corrections still cannot supply even one nonconstant measurement of type (1) generically. This extends the exclusions for bounded row Gram matrices and for individual affine forms. In [Equal division](Equal-Division.tex), the theorem *Two degrees at once* gives examples on a special locus where such corrected products do work.

**Sharp order.** Hence the least degree of a field admitting even one nonconstant polynomial of degree at most two satisfying (1) is $3^{\Theta(\sqrt N)}$ for jointly generic parameters. For the upper bound use *Order of the degree threshold* in [Equal division](Equal-Division.tex). Over the field of $h=\lceil\sqrt N\rceil$ row radicals and $h$ position radicals, the $h^2$ cells of their rectangle yield a nonzero affine measurement. Indeed on the negative part in (4) we can annihilate all $N-h$ unmarked labels by a nonzero linear combination. Undo the cell change and subtract the value of the linear part on $d$ times $x$, staying in this field. This gives (1) over a field of degree at most $3^{2h}$ for any parameters.

The theorem concerns uniform decay on a real tube. It does not decide polynomial optimizer bits. A relation using integrality at the individual visit can bypass (1), as can higher degrees.

## Marking the radicals

Put $a_i=E_i^3=1/\pi_i$, $F_k^3=1/\rho_k$, and write $v_{ij}=\xi_{ij}u_{ij}$ for the scaled profile of an ordered edge. At each vertex the profiles in both orientations use the whole basis. In row $i$ the two offsets are $E_i F_k A_{ik}$ and $E_i^2 F_k^2 B_{ik}$, where
$$
 A_i=-c_i-(2P_i+V_i)/9,\quad B_i=-c_i-(P_i+2V_i)/9,
 \quad P_i=E_i\sum_{j\ne i}v_{ij}/E_j,\quad
 V_i=E_i^{-1}\sum_{j\ne i} v_{ji} E_j.                           \tag{2}
$$
The translation $c_i$ has sum zero and on the column $u_{ij}$ the two endpoints have the same dot product
$$
 -\frac19\|u_{ji}\|^2\,\frac{\xi_{ji}^2}{\xi_{ij}}
                         \frac{\pi_i}{\pi_j}.                      \tag{3}
$$

Write $P=Q+\ell+c_0$, with $Q$ homogeneous quadratic and $\ell$ linear. Comparison in (1) first gives $Q(d)=0$. Comparing opposite $w$ shows $Q[d,w]=0$ for the symmetric polarization and all $w_x=0$. Hence $Q[d,\cdot]=0$ and $\ell(d)=0$. Finally $P(u)=c$. These conditions also suffice. Thus every coefficient row of $Q$ and the row $\ell$ kill $d$.

Adjoin a cube root of unity $\omega$ to the radical field and intersect this Galois field with $L(\omega)$. The intersection over $\mathbb Q(\omega)$ corresponds to a ternary subspace of labels of dimension at most $\lfloor \sqrt N/12000\rfloor$. Labels in distinct cosets are linearly independent over $L(\omega)$ in the sense that their lines belong to different character spaces. Indeed the Galois group after extension to $L(\omega)$ restricts to the group fixing the intersection.

Mark the supports of a basis of the part spanned by labels of weight at most twelve, choosing that basis among these labels. Write $J,K$ for the marked rows and positions, $U$ for the unmarked rows, $a=|J|$ and $b=|K|$. Then
$$
                  a+b\le \sqrt N/1000 .
$$
Every single offset term has weight at most three. Thus in $P(u)-c$, and likewise in the direction equations, each pattern on the unmarked indices vanishes separately. Terms in one coset have the same pattern by subtraction, of weight at most twelve before marking. We can therefore treat the marked radicals as scalar coefficients **after** this separation, collecting each pattern over the compositum of $L(\omega)$ with the field of marked radicals. Equivalently carry out the computations in formal symbols on the unmarked indices with each cube replaced by its specified rational value. We will prove ordinary full-rank assertions for the resulting coefficient arrays. This avoids extending the original field before doing the coset comparison.

A slot with both indices unmarked gives a singleton pattern in the direction equation of any row, so is absent from the polynomial. Since it is invariant in direction $d$, it suffices to show its restriction to $x=0$ is constant. Make the following invertible affine changes of its remaining variables and list their values at the shift. Constant terms involving the marked radicals are harmless.

* On $J\times K$ use as coordinates the entries of the two arrays
  $$
      C^-_i= E_i\sum_{q\in U}v_{iq,K} E_q^{-1},\qquad
      C^+_i= E_i^{-1}\sum_{q\in U}v_{qi,K} E_q
                       \quad(i\in J).                            \tag{4}
  $$
  Here a subscript $K$ means restriction to these positions. Equation (2) gives the change, since the two by two matrix has determinant three.
* At each $k\notin K$, on the marked rows use $F_k A_{ik}$ and $F_k^2 B_{ik}$, dividing the original slots by $E_i,E_i^2$. Denote the two arrays **without** the position factors by $R_k^+=A_{J,k}$ and $R_k^-=B_{J,k}$. They are affine linear in the $E_q^{\pm1}$.
* At each $i\in U$, on marked positions divide the slots by $F_k,F_k^2$, multiply by $-9$ and subtract constants. Writing $v_{ij}$ in this bullet for $v_{ij,K}$, the two vectors of values are
  $$
  \begin{aligned}
  Y_i&=2a_i\sum_{j\in U\setminus\{i\}}v_{ij}E_i^{-1} E_j^{-1}
        +\sum_{j\in U\setminus\{i\}}v_{ji} E_j
        +g_i E_i+h_i E_i^{-1},\\
  Z_i&=2\sum_{j\in U\setminus\{i\}}v_{ji} E_i E_j
        +a_i\sum_{j\in U\setminus\{i\}}v_{ij} E_j^{-1}
        +g'_i E_i^{-1}+h'_i E_i .                                \tag{5}
  \end{aligned}
  $$
  The vectors $g_i,g'_i$ are multiples of $c_{i,K}$, and $h_i,h'_i$ involve the edges to marked rows. No other unmarked variables occur in these coefficients.

We prove that the constant and every monomial through degree two in these variables are linearly independent as formal patterns. All the rank tests below concern nonconstant patterns, so shifts by constants in making the changes cause no issue.

## Three rank tools

Assume every square profile minor is nonzero as in [the orthogonal construction](cartesian-obstruction.md#choosing-the-lists-for-the-mixed-terms). Additional open conditions on the rotations will be proved below. The rank arguments may be made separately by specializations. Only after a full-rank minor is proved nonzero do we use the conclusion generically. In particular, if some variables have still to be eliminated, we either use patterns on which they cannot occur or include their columns in the rank test.

**Single labels and pairs.** On either sign in (4) the coefficient vectors indexed by unmarked $q$ span all $ab$ coordinates, even after deleting any two vertices, generically. Indeed assign $b$ separate vertices to each marked row, keeping only the relevant scale at that row for every assigned vertex. The minor condition gives the result. The same works with one more position $k\notin K$ added on every marked row. On a given sign, either $R_k^+$ or $R_k^-$ then provides the additional $a$ coordinates, by its nonzero multipliers in (2). Disjoint groups of vertices can be used for two tests. These matrices use only individual scales, so setting other scales formally to zero here does not use (3).

Write $D_{qr}^-$ for the coefficient vector of $E_q^{-1}E_r^{-1}$ in all the $Y_i$ of (5), and $D_{qr}^+$ for that of $E_q E_r$ in all the $Z_i$. Each is supported on the two endpoints. On each sign the vectors on the edges of a graph of minimum degree at least $2b+2$ span all the vertex blocks generically. Orient the edges with outdegrees at least $b$ by balancing the degrees using Euler tours. At each edge keep only the scale giving the outgoing endpoint in the desired sign. At a vertex any $b$ such columns are independent by the minor condition. This also applies on induced graphs after deletions when the degree bound remains.

**A graph and reserved vertices.** Call two distinct unmarked vertices compatible when the color lists of their edges to $J$ are disjoint. Each vertex has at most $a^2$ incompatible partners apart from itself. Put
$$
 h=\lceil\sqrt T\rceil,\qquad m=2h,\qquad
 e=\lceil\sqrt N/100\rceil,\qquad M=\lceil 6\sqrt N\rceil.
$$
We will use a bipartite graph on $U$ with no four-cycle and disjoint groups $D_i^-,D_i^+$ of size $m$ for each $i\in J$, all on the point side. Call their union $D$ and the remaining vertices ordinary. We require the following properties.

* Every vertex has at least $\sqrt N/5$ ordinary neighbors.
* For every $q\in U$, at most $e$ vertices in each group and at most $e$ neighbors of **each** vertex are incompatible with $q$, excluding $q$ itself.
* The assigned colors, meaning the color of $iq$ at each $q\in D_i^\pm$, are pairwise distinct.

To see existence, take the incidence graph of points $(x,y)$ and lines $y=sx+t$ over a prime field of order $p$ between $\sqrt N$ and $2\sqrt N$. Choose $\lfloor |U|/2\rfloor$ point slots and the remaining number of line slots, using full slices of constant $x$ and constant $s$ respectively, then at most one partial slice on each side. Two points have at most one common line. Reserve $2a$ preliminary groups of $M$ slots on the point side within $\lceil 2aM/p\rceil$ slices. Each full opposite slice gives one neighbor, and removing the reserved slices costs at most $0.013\sqrt N$ neighbors for large $N$. This gives the ordinary degree bound.

Randomly biject $U$ to the slots. For any fixed $q$ and any prescribed set of slots consisting of a preliminary group or the neighbors of a slot, the probability of at least $e$ incompatible partners is at most
$$
 \binom{\lceil 7\sqrt N\rceil}{e}
        \left(\frac{a^2}{|U|-e}\right)^e < (1/10)^e.
$$
This follows by choosing $e$ witness slots and exposing their occupants. There are $O(N^2)$ such tests.

Condition on the occupants of one preliminary group. Its assigned colors are distinct by proper coloring at $i$. If at least $r=\lceil M/4\rceil$ of its colors recur elsewhere among the assigned colors, we can choose $r$ of those slots and distinct witness slots in the other preliminary groups. Each witness admits at most one possible occupant by proper coloring at its own marked row. Thus the conditional probability is at most
$$
 \binom Mr\left(\frac{2aM}{|U|-M-r}\right)^r < (1/4)^r.
$$
The two numerical bounds follow from $a\le\sqrt N/1000$ and $\binom uv\le(3u/v)^v$ for large $N$. The union bound over all tests gives a good bijection. Discard from each group all slots with repeated assigned colors and then trim each to $m$, leaving the other vertices ordinary. This proves the requirements.

**Products of columns with missing pairs.** Fix two disjoint lists of $m$ frame columns $x_\alpha,y_\beta$. Let any set of allowed pairs omit at most $e$ pairs in each row and column. On a nonempty open set of rotations, if
$$
 x_\alpha^{\mathsf t}\big(\operatorname{diag}(w)+\iota_K B\iota_K^{\mathsf t}\big)y_\beta=0
                          \quad\text{for all allowed pairs},       \tag{6}
$$
where $w_K=0$ and $\iota_K$ inserts the marked coordinates, then $w$ is constant off $K$ and $B$ is that same constant times the identity. The matrix $B$ need not be symmetric.

We construct orthonormal lists in the real sum-zero space for one test. Split the $T-b$ unmarked positions into $h$ blocks as equally as possible, each of size between two and $h$. Use the first $h+2$ right columns supported off $K$. For each block $s=1,\ldots,h$ use a unit vector $y_s$ supported there, of sum zero and nonzero at every coordinate of the block. For the two other columns use normalized block-constant vectors with values $f(s),g(s)$, respectively. Here $1,f,g$ are the monic orthogonal polynomials of degrees $0,1,2$ on these indices with weights equal to the block sizes. The polynomials $f,g$ are coprime, since $f$ vanishes at the weighted mean and $g=f^2-\lambda f-\sigma^2$ with $\sigma^2$ the positive weighted variance.

In the unmarked space let $H$ be the perpendicular of the constant and the $h+2$ right columns. Its projection onto each block $s$ is the entire perpendicular of $y_s$ in that block. Indeed a vector of $H^\perp$ supported on the block must have block means given by a polynomial of degree at most two vanishing at all other indices. These means vanish, leaving just a multiple of $y_s$. The orthogonal projection of $H$ to the block-constant space is the perpendicular there of $1,f,g$.

Take the first $h+e+2$ left columns to be generic orthonormal vectors in $H$, extended by zero on $K$. For each chosen right column, its allowed partners in this left list span the required projection, onto its block for $y_s$ and onto the block-constant space for the other two. Indeed each such subset has size at least $h+2$, exceeding the target dimension. One can lift a basis of the projection, orthonormalize and complete, assigning the chosen subset first. These finitely many open conditions hold simultaneously by irreducibility of the special orthogonal group on $H$, with spare dimensions to adjust determinant.

Equation (6) on $y_s$ now implies that $\operatorname{diag}(w)y_s$ is proportional to $y_s$. Thus $w$ has some constant value $w_s$ on each block. On the other two columns we obtain $w_s f(s)=A(s)$ and $w_s g(s)=B'(s)$ for polynomials $A,B'$ of degree at most two. So $Ag-B'f$ vanishes on all $h>4$ indices and is identically zero. Coprimality and $\deg g=2$ give $A=c f$, $B'=c g$. At least one of $f,g$ is nonzero at each index, hence $w_s=c$ everywhere.

Complete both lists in the joint perpendicular in the full sum-zero space, so that any $b$ added columns on either side project to a basis on $K$. Indeed the $b$-space of sum-zero vectors constant off $K$ projects isomorphically to $K$. Pair an orthonormal basis of that space with $b$ orthonormal vectors in the remaining perpendicular supported off $K$, using normalized sums for one list and differences for the other. Complete the lists orthonormally and rotate the two added lists separately and generically. Each list projects onto $K$, so every indicated minor can be made nonzero, simultaneously by finite intersection. There is room since $2m<T-1$, and the numbers added are $h-e-2$ and $h-2$, both greater than $b+e$. Subtracting $c$ times the identity in (6) leaves only $B-cI$ on $K$. For each added right column the allowed added left partners project onto $K$, then the right projections span as well. Hence $B=cI$.

Rescale the columns to the prescribed lengths and adjust determinant on the remaining space. This proves the required rank condition is nonempty. The condition is open by minors, and rational rotations are Zariski dense by the Cayley chart. All tests hold together on a nonempty open set by finite intersection.

## Removing the unmarked position labels

Use any relation among the monomials. We use $-$ for a negative unmarked row label and $+$ for a positive one. A single row label of either sign in $R_k^\pm$ has a nonzero factor times the profile at $k$ and its own scale at each marked row.

For $k\ne k'$ off $K$, a pattern on those two distinct positions isolates the product of $R_k^\epsilon$ with $R_{k'}^{\epsilon'}$ for the specified signs. Remove the position factors. Compare two distinct negative row labels $-e_q-e_r$. On either of two disjoint sets of vertices, the joint $2a$-coordinate vectors of the negative single labels in $(R_k^\epsilon,R_{k'}^{\epsilon'})$ span generically, by assigning two vertices per marked row and using the two-position minors. The coefficient at the chosen pattern is the polarization of the product evaluated on the two joint vectors. Thus the entire rectangular block vanishes.

Fix one unmarked position $k$. The coefficient of either sign of $f_k$ contains only the product of one $R_k^\epsilon$ with a linear expression in the other variables (including a constant), and a quadratic in $R_k^{-\epsilon}$ multiplied by a known nonzero rational factor from the reduction of the cube. Compare the row pattern $-e_q-e_r+e_j$ for distinct indices. It arises just from the pair $D_{qr}^-$ and the single $+e_j$ in $R_k^\epsilon$. Vary $j$ off the pair and then the pair. The two span assertions remove all terms with the $Y_i$. Reversing signs removes those with the $Z_i$.

Next compare $-e_q-e_r$. Only the quadratic in $R_k^{-\epsilon}$ and the product with $C^-$ contribute. On a negative label the two $R_k$ vectors have proportional coefficients with ratio $2$ or $1/2$. The enlarged single-label test for $K\cup\{k\}$ on two disjoint sets therefore removes the quadratic and the product with $C^-$. In detail, these coefficients are the polarization of a quadratic in $a+ab$ independent coordinates evaluated on the two coefficient vectors. Its rectangular cross block gives the full coefficient matrix of the product with $C^-$. Use two positive labels for $C^+$, then a single label for the linear term. This argument works for either position sign.

The only terms still containing unmarked positions are thus
$$
                    \sum_{k\notin K}\sum_{i,j\in J} w_{ij,k} A_{ik}B_{jk}.      \tag{7}
$$
Here $F_k^3$ has been absorbed into the weights.

## Removing the products on unmarked rows

In (5) abbreviate the two-label parts as the edge parts. All remaining terms outside (5) have at most two unmarked row labels, except products with (5).

**Four distinct labels.** The pattern with two negative and two positive indices gives the pairing of $D_{qr}^-$ and $D_{ij}^+$ for any disjoint pairs. For a fixed first pair, the second vectors span the blocks off that pair. For a fixed block $j$, the first vectors on pairs avoiding $j$ then span all other blocks. Thus every $Y_i Z_j$ coefficient with $i\ne j$ vanishes.

For four negative labels use the graph without four-cycles above. In the edge coefficients set both scales on every nonedge to zero. Four vertices admit at most one perfect matching on this graph, so the coefficient for any two disjoint edges gives the pairing of their two $D^-$ vectors in the symmetric quadratic on the $Y$ variables. The same span argument, now on the graph with at most two deletions, proves injectivity on the off-diagonal blocks. The diagonal blocks cannot contribute on four distinct indices. Hence all cross-vertex quadratic blocks vanish generically. Four positive labels give the same conclusion for $Z$.

**Three distinct labels with both signs.** For $-e_q-e_r+e_j$ the possible terms are the square block on $Y_j$ from its two edge factors, and terms using the negative edge $qr$. The latter can come from a square on $Y_q$ or $Y_r$ using one single label, or from a product with $C^+$. In particular a block $Y_i Z_i$ cannot contribute, since the single positive term in $Z_i$ uses $i$ itself. All these equations are polynomial in the individual scales, as the single-label terms with $g_i,h_i,g_i',h_i'$ cannot occur on three distinct indices.

Take $q,r$ distinct neighbors of $j$ on the same graph and specialize off the graph as before. There is no edge $qr$. Thus the symmetric block at $j$ pairs any two distinct outgoing vectors $v_{jq,K},v_{jr,K}$ to zero. It vanishes since any $b$ of the vectors span and there are more than $b$. To see that the other blocks also vanish **in the same specialization**, fix a graph edge $qr$ and vary $j$ off the pair. The $C^+$ vectors span by the separate free choice of scales between $J$ and $U$. Now use the graph span assertion for $D^-$. This proves joint injectivity on these square and product blocks. The reversed argument removes all $Z_i$ squares and $Z_i C^-$ terms.

**Three labels of one sign.** Write the remaining within-vertex block as $Y_i^{\mathsf t} W_i Z_i$. For three negative indices the possible terms are the products $Y_i C^-$ and, at center $i$ with other indices $q,r$, the contribution
$$
 2a_i^2\left(v_{iq,K}^{\mathsf t} W_i v_{ir,K}
                      +v_{ir,K}^{\mathsf t} W_i v_{iq,K}\right).
$$
In particular this sees only the symmetric part of $W_i$. Use the graph specialization. Restrict the negative coefficients of $C^-$ to the reserved vertices, choosing them to span even with any one vertex removed. This is possible since $m>b$ in each group. Keep the scales on the graph generic. Take $q,r$ distinct ordinary neighbors of $i$. All product contributions with $C^-$ vanish because $q,r$ are ordinary and $qr$ is not an edge. Thus the symmetric parts vanish at all centers.

For $q,r$ ordinary and $j$ reserved, the equation now pairs $D_{qr}^-$ with the coefficient of $-e_j$ in $C^-$. Spanning on the ordinary graph removes all $Y_i C^-$ terms at ordinary vertices. For distinct reserved vertices $q,j$ and an ordinary $r$, there remain exactly the terms using the two edges $qr,jr$ at their reserved ends. The row vectors as $r$ varies have the two blocks
$$
                 (2a_q v_{qr,K},\,2a_j v_{jr,K}) .
$$
These span both blocks because the two reserved vertices have at most one common neighbor, and each has more than $b$ ordinary neighbors. Thus the product block at $q$ kills every $C^-$ coefficient except possibly its own. The others span. This finishes the joint rank test on the symmetric parts and these products. The three-positive-label test likewise removes $Z_i C^+$, since the corresponding symmetric contribution uses $v_{qi,K},v_{ri,K}$. We are left with skew matrices $W_i$.

## All position weights reduce to a single Gram matrix

For distinct $q,r$ compare the mixed pattern $-e_q+e_r$. In addition to the skew blocks there are only (7) and products of $C^-$ with $C^+$. The edge parts of (5) with linear coefficients cannot contribute to this sign pattern. Write $v_{iq,k}$ for an entry at position $k$ of the indicated full profile. After factoring out the nonzero multipliers $E_i/E_j$, the contributions from the marked rows can be written
$$
 \sum_{i,j\in J}\frac{E_i}{E_j}\,
 v_{iq}^{\mathsf t} \left(\operatorname{diag}(t_{ij})
              +\iota_K B_{ij}\iota_K^{\mathsf t}\right)v_{rj},
 \quad t_{ij,k}=\frac{4w_{ij,k}+w_{ji,k}}{81}\quad(k\notin K),
 \quad t_{ij,K}=0 .                                                 \tag{8}
$$
The $B_{ij}$ are the coefficients on $C_i^- C_j^+$. The map on the $w$ is invertible.

Use **only compatible pairs**. Each matrix in parentheses can be changed by a scalar identity without affecting these rows of the linear system, because the two columns are orthogonal. We prove full rank modulo these scalar identities, jointly with the skew matrices.

The contribution from $W_i$ for $i\notin\{q,r\}$ is
$$
                         3a_i v_{iq,K}^{\mathsf t}W_i v_{ri,K}.      \tag{9}
$$
Indeed the edge product gives $4a_i$ and the single-label product gives $-a_i$ by skew symmetry. The terms at $i=q$ or $r$ involve at least one scale of the edge $qr$. They may also involve one translation from (3). To handle denominators in this test, take the following one-parameter family with parameter $\tau$.
* On unmarked graph edges keep both scales equal to one. On all other edges within $U$ take both scales $\tau^5$.
* For each $q\in D_i^-$ keep $\xi_{iq}=1$, and for each $r\in D_j^+$ keep $\xi_{rj}=1$. All remaining scales between $U$ and $J$ are $\tau$. Inside $J$ take both scales equal to one.

Every translation is $O(\tau^{-1})$ by (3), since the two $\tau^5$ scales always occur together. On pairs $q,r$ in the same bipartite part the endpoint terms just described are therefore $O(\tau^4)$.

For each $i$ choose distinct ordinary neighbors $q,r$ which are compatible. The coefficient (8) tends to zero. Since no other vertex is a common neighbor, the only limiting term is (9) at $i$. For fixed $q$ there are at most $e+1$ excluded neighbors $r$. Thus as $r$ varies its vectors span, and then so do those for $q$. This forces all $W_i=0$ in the limiting system.

Next take $q\in D_i^-$ and $r\in D_j^+$. They are in the same part. Use just compatible pairs, omitting at most $e$ entries per row and column of this test. The limiting system now gives exactly (6) for the matrix at $ij$, on the allowed pairs of the two lists of $m$ columns. All those columns are distinct by the assigned-color condition. The product test forces each matrix to be scalar. We have proved injectivity on the indicated quotient in the limit. Taking a nonzero minor there proves the same generic assertion, because the scalar matrices were in the kernel on these tests for **all** parameters.

Consequently $w_{ij,k}$ is independent of $k$ off $K$. Complete (7) to
$$
                  \sum_{i,j\in J} w_{ij}\, G_{ij},
             \qquad G_{ij}=\sum_k A_{ik}B_{jk}.                    \tag{10}
$$
Subtract the newly added terms on $K$ in the polynomial. Their $C^- C^+$ coefficients are precisely the $B_{ij}$ from the scalar identities in (8), so all such residual products disappear. Other terms on $K$ affect only the remaining quadratic blocks on $C^-$ and $C^+$ separately, linear terms and constants.

## Single labels finish the proof

On compatible pairs the coefficient of $-e_q-e_r$ in (10) is zero by orthogonality. Thus only the remaining quadratic on $C^-$ and the linear combination of the $Y_i$ through $D_{qr}^-$ matter. For this rank test keep generic graph scales within $U$, zero on the other edges within $U$. In $C^-$ for each $i$ keep only the scales on $D_i^-$. On compatible graph edges at least one vertex is ordinary. The $D_{qr}^-$ on these edges span because at most $e$ neighbors were lost per vertex. This removes the linear terms. For each reserved $q$, the other compatible reserved vertices have $C^-$ coefficient vectors spanning all $ab$ coordinates. Indeed in each $D_i^-$ there are at least $m-e-1\ge b$ usable vertices, any $b$ of which span the block at $i$. Thus the symmetric quadratic kills the coefficient vector at every reserved $q$, and these in turn span. This joint full-rank test uses no translations. Reverse the signs for the $C^+$ quadratic and linear $Z_i$ terms.

We must exclude a linear combination of (10), $C^\pm$ and a constant. We give the simultaneous argument since separate independence of the Gram and affine lists would not suffice.

Assign distinct vertices $q\in U$ to the $a^2$ ordered pairs $(i,j)$ in $J$ and to the $ab$ marked cells $(i,k)$. In either assignment call $iq$ the direct edge. Require only that the direct colors be distinct and avoid all internal colors of $J$. This is possible greedily, since at each step fewer than $2(a^2+ab)+\binom a2<|U|$ choices are excluded by the earlier vertices, earlier colors and internal colors.

For each selected vertex use the row of coefficients at $-e_q$ in $(G,C^-)$. As in the proof of *No linear offset measurement on a bounded set of rows* in [Equal division](Equal-Division.tex), these are Laurent polynomials in the scales. Write $L_{ij}$ for the elementary matrix. Select the following monomial in each row.

* For $(i,j)$ with $i\ne j$, take the edge at $j$ of the color of $iq$, and order it $hl$ so that $u_{hl}=u_{iq}$. Its only marked endpoint is $j$, and it is disjoint from $iq$. The coefficient of $\xi_{iq}\xi_{lh}^2/\xi_{hl}$ is a nonzero multiple of $2L_{ij}+L_{ji}$ by (2)–(3). The denominator identifies the translation edge at $j$, and the other direct factor identifies $i$.
* For $(i,i)$ take $\xi_{qi}^2$. In the diagonal entry $G_{ii}$ this is the only monomial at $-e_q$, with coefficient $-\|u_{qi}\|^2/(81\pi_q E_i^2)$. Indeed the square and translation contribute $2$ and $-3$ in units of $\|u_{qi}\|^2 (E_q/E_i)^2/81$. All other diagonal entries have zero coefficient on this monomial.
* For $(i,k)$ take $\xi_{iq}$. Its $C^-$ coefficient is $E_i u_{iq,K}$ in block $i$, and its Gram coefficient is zero by homogeneity. Conversely the preceding degree-two monomials have zero $C^-$ coefficient.

We claim that the product of the selected monomials in the determinant has coefficient equal to the determinant of their individual coefficient rows, even though the other colors at these vertices may overlap. The product has exactly $a(a-1)$ distinct negative exponents, all $-1$. Indeed direct and translation edges within a selection are disjoint, and different selections use different colors. Each off-diagonal Gram column can supply at most one negative exponent in any term at $-e_q$, of order one. This is because a translation has no unmarked row labels, so a term using it must pair it with a direct factor at $q$. No diagonal or affine column can supply a negative exponent.

Thus in any determinant term producing this product every off-diagonal column must use a translation, with precisely one of the prescribed denominators and no cancellation. Remove all translation factors $\xi_{lh}^2/\xi_{hl}$, which are fixed by their denominators. Each off-diagonal column now contributes one direct scale. The diagonal columns give the reverse squares above and the affine columns give direct scales. Thus every remaining factor in row $q$ must be a direct scale $\xi_{iq}$ or a reverse square $\xi_{qi}^2$ for some $i\in J$. Its unique unmarked endpoint determines its row, so the remaining factors are exactly those selected row by row. A translation can occur only with a direct scale of its own color by orthogonality. These colors are distinct, assigning each translation to its designated row. This proves the claim.

The determinant of the coefficient rows is nonzero. The off-diagonal blocks use $2L_{ij}+L_{ji}$ for both orders, the diagonal pivots are nonzero, and the marked-cell blocks use $b$ independent restricted profiles per row by the minor condition. Thus the $G$ and $C^-$ columns have full rank generically. The $C^+$ terms have no negative labels, and the positive single-label test then removes them. The constant now vanishes as well.

This proves the claimed independence. Empty blocks in the proof impose no tests. In particular, if $J$ is empty there are no position weights or Gram terms, and if $K$ is empty there are no variables from (4) or (5). Restriction to $x=0$ and translation invariance along $d$ give the theorem.

## Simultaneity and sizes

All the tests were on the original parameter space, by ranks of coefficient matrices or restrictions of the matrices to the indicated columns, patterns and quotients. A specialization using a zero scale was used only in matrices polynomial in that scale. The mixed test (8)–(9) used nonzero scales before passing to its limit. The open conditions on frame rotations are nonempty on the same irreducible rotation space, and each nonzero rank minor in the scales or rotations supplies a nonempty rational open condition by taking a nonzero rational component in the radical basis. There are finitely many tests even though there are infinitely many fields and coefficients to which the theorem applies. Only the sets of marks enter.

For each $N$ there are at most $\exp(N^{O(1)})$ tests, by listing all markings, edges, index subsets and minors. The individual matrices have polynomial order. In a rational Cayley parametrization of rotations on the sum-zero space, the entries, Laurent expansions and cleared minors have polynomial degree in the parameters by (2)–(5) and ordinary determinant bounds. Clearing denominators and taking the product of the nonzero tests therefore costs degree at most $\exp(N^{O(1)})$. An integer grid with side greater than that degree admits a good point, using positive integer scales. Evaluating the Cayley transform by minors and using (3) gives polynomial-bit output under the stated input bounds.

## Remaining question

For joint generic parameters, is every sublevel visit bounded in bits by a polynomial in the explicit input length? The first missing implication for the quadratic approach is now precise. A small-field linear form on the vector of all monomials of degree at most two cannot have a known value to the required precision on the whole tube. A proof using such monomials would need additional data, for example congruences depending on the visit.
