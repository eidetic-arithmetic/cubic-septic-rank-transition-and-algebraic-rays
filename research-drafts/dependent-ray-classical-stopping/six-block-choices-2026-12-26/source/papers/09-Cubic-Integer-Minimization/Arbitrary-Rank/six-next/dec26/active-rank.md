# The rank forced by neutral dependence

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Opposing equations](../opposite-products.md#2-the-two-opposing-equations) · [Three pairs](pairs.md#1-only-the-common-product-survives) · [Arithmetic checks](check_active_rank.py)

## The sharp bound

Take the [weighted pure cubic blocks](../opposite-products.md#1-a-distance-four-theorem), allowing **distance three**. Thus the ternary columns $a_j$ are nonzero and projectively distinct. The defining positive rational cube classes are independent, the weights $\lambda_j$ are positive rational, and all lower terms are rational. Write $d$ for the direction with coordinates $1,\theta_j,\theta_j^2$, and $f=C+Q+L+c$ for the objective. Assume $Q(d)=0$ and the minimum of the coefficient of $x$ in $f(xd+e)$, on $e_x=0$, is zero.

Take all blocks occurring in cross terms of $Q$ with nonzero coefficient. Let $U$ be the ternary span of their columns, $s=\dim U$, and let $R$ count **all** the given columns in $U$. This includes, for instance, a column representing the sum of two signed columns in a cross term. Call these $R$ blocks the selected blocks.

**Theorem 1.** If $R>0$ then
$$
                              3s\le 2R.                       \tag{1}
$$
In equality the selected columns split as a direct sum of the following groups, up to changes of signs.

* A dependent triple of rank two.
* Six columns $p_i,h-p_i$ for $1\le i\le3$, with $h,p_1,p_2,p_3$ independent. All active cross terms in this group have signed degree $h$ or $-h$. After dividing out their radicals, the two lists of coefficients form a rational basis of the plane of sum zero.

All active products are internal to the groups. In distance at least four only the second group occurs. Arbitrary direct sums of the [six-block construction](triple.md#1-a-neutral-end-with-three-representations) attain equality.

**Theorem 2.** Whenever $R>0$, there are nonzero rational polynomials strictly decaying on the entire real stationary tube of width $O(x^{-1/2})$. They can be computed using only the first coordinate and the selected blocks. In fact with $n=2R+1$ one can choose a polynomial of degree at most $100n$ decaying as $O(x^{-n-1/2})$, and every partial derivative of total order at most $2n$ still decays. For the six-block example with $s=4$, degree **65** already gives at least **833,649,124,530** independent rational polynomials decaying as $O(x^{-1/2})$.

The rational polynomials bounded on the tube generate the whole rational function field. The same holds on every rational level above contact, using the rational function field of the level. This rules out an [all-degree obstruction of the shifted nonic type](../general/triangle.md#1-what-persists-at-rank-six) for **every** neutral dependence in this block problem. There is no conflict with the [failure of every affine and quadratic norm](quadratic.md#1-the-norm-theorem) in the six-block example.

On a fixed rational grid each strictly decaying polynomial and all of its strictly decaying derivatives vanish at every sufficiently late visit, with a computable cutoff for the equations to hold given a bound on the tube width. The common zeros matter. The fraction-field conclusion alone gives no varying unit there and no classical bound on their heights.

## The support with three-term relations allowed

Use the radical lines $K_z$ and signed slots of the [square completion](../opposite-products.md#2-the-two-opposing-equations). A positive slot denotes $y_j$ and a negative one $z_j$. The degree of a product is the sum of its slot labels. Set $S=\{0,\pm a_j\}_j$ and $V=\bigoplus_{z\in S} K_z$. Write $G$ initially for the cross terms. For each of their signed degrees $h\in S$ use as reference the product of $x$ with the slot labelled $h$. Add to $G$ a rational multiple of this reference so the sum of the evaluations in degree $h$ is zero. This is possible because both evaluations belong to $K_h$. Degrees outside $S$ already have sum zero, by $Q(d)=0$. A cross term never has degree zero.

Now $Q-G$ is a within-block quadratic vanishing at $d$. Reducing by the three separate block polars leaves only $x^2,xz_j,z_j^2$, whose evaluations are independent. Thus $Q-G$ is absorbed by separate rational translations as before. If $b_j$ is the translation of $x$ in block $j$, set
$$
 P_j=\theta_j\,\partial_{y_j}G(d),\qquad
 T_j=\theta_j^2\,\partial_{z_j}G(d),\qquad c_j=1/(9\lambda_j).
$$
In particular the reference product contributes to just one slot. The calculation on $e_x=0$ is unchanged even though $G$ may involve $x$. The evaluation of its gradient on any fixed rational vector is in $V$. The constant term of the completed transverse quadratic gives
$$
       W=\sum_j\bigl[b_j(P_j+T_j)+c_j(P_j^2+P_jT_j+T_j^2)\bigr]
                      \in V .                                  \tag{2}
$$
After the rational translations in the two nonshared slots, the minimizing offsets divided by $\theta_j,\theta_j^2$ respectively are
$$
             -b_j-c_j(2P_j+T_j),\quad -b_j-c_j(P_j+2T_j).
                                                                    \tag{3}
$$
In particular the direction and offsets in the selected coordinates belong to the degree $3^s$ field $\bigoplus_{z\in U} K_z$.

For each occupied projective degree orient all its cross terms to the same signed sum $h$ by reversing signs on both slots if necessary. Ignore repeated copies of the same representation. Form a hypergraph of ternary dependencies as follows.

* If $h\in S$, join each pair to the reference block by the three-term relation between the columns. Include that block even if the reference coefficient is zero. It differs from both blocks of the pair by projective distinctness.
* Otherwise compare all pairs of distinct representations. There are at least two since at least one signed degree is active and has zero sum of evaluations. Subtraction gives a relation of weight four for disjoint representations and weight three if they share a block. In the latter case the shared slot signs must be opposite, and their difference remains nonzero in characteristic three.

The vertices are just the blocks so included. They lie in $U$, contain every cross-term block and span $U$. Each occupied degree is internal to one component. Write $r_i,s_i$ for the number of vertices and the ternary rank in component $i$. Its contribution to (2) has only degrees in its span.

## Connected components and extremal rank

In each component choose one relation and then repeatedly choose one meeting the covered vertices and introducing a new one, until all vertices are covered. The chosen relations are independent because each after the first uses a new vertex. With $m_i$ choices we have
$$
                 r_i\le 3m_i+1,\qquad s_i\le r_i-m_i
                       \le (2r_i+1)/3 .
$$
Group these components by joining two when their ternary spans have nonzero intersection and taking the connected groups for this new adjacency. In a group of $b\ge2$ components the rank is at most
$$
                   \sum_i s_i-(b-1)
                      \le \tfrac23\sum_i r_i+1-\tfrac{2b}3
                      <\tfrac23\sum_i r_i .
$$
Indeed add components in connected order, losing at least one dimension at each new step.

For a component with no such neighbor, suppose $3s_i>2r_i$. Both inequalities must be tight, so its whole relation space has a basis given by the chosen relations, each of weight four, adding three new vertices after the first. The incidence graph of blocks and chosen relations is a tree. We give the deletion argument also for later use.

**Deleting a leaf.** Suppose a basis relation of weight four uses three blocks appearing in no other basis relation. Orient the columns so the four are $p,a,b,p+a+b$, with $a,b$ independent modulo the span of all remaining blocks of this component, including $p$. The independence follows from the basis of relations. By projection any relation within this component on at most four columns using a new block must use all three, and the old column must be $p$ up to sign. Hence any occupied class touching a new block has exactly two representations in the occupied support, from one of the three partitions of this relation. The three degrees have projective representatives $p+a,p+b,a+b$. Modulo the old span they are nonzero and projectively distinct, and in the full space the three are independent. No collinear triple of occupied classes can involve one of them inside the component. They cannot belong to $S$, since otherwise the reference block is included and would give a three-term relation.

No other component contributes at either sign of one of these degrees by the no-neighbor hypothesis. Within the component the equations (2) at the two signs therefore give the [opposing equations](../opposite-products.md#2-the-two-opposing-equations)
$$
                A u^2+Dv=A v^2+Du=0,\qquad A>0 .
$$
Here $u,v$ are the two evaluations on the same representation in opposite degrees, allowing a missing sign. The translation coefficient $D$ is identical because the slots swap. Multiplication by $u,v$ and subtraction give $u^3=v^3$. The real radical lines are distinct, so both vanish. This contradicts coverage of the new blocks. A tree of four-term relations always has such a leaf, by taking a relation farthest from a root block.

This proves (1) even counting just the vertices before adjoining the remaining columns of $U$. In equality every component has no neighbor, their spans form a direct sum, all columns in $U$ were included, and $3s_i=2r_i$ for each. In particular no other given column can absorb a missing equation at a degree in a component span.

## A single cycle

Drop the component index. In equality the chosen relations form a basis with $m=r/3$. The connected incidence graph has $4m$ vertices and at most $4m$ edges. If one relation has weight three, all others have weight four and the graph is a tree. Root at that relation. Any other relation farthest from it would be a deletable leaf. Thus we have just the rank-two triple.

Otherwise all weights are four and the graph has exactly one cycle. Any relation node off that cycle farthest from it would again be a deletable leaf. Thus the basis consists of a cyclic list of $m\ge2$ four-term relations, with $m$ shared blocks on the cycle and two private blocks per relation.

When $m=2$ the relations share two columns. Normalize one relation on those columns to the sum of the two. Up to signs the second uses their sum or their difference. The private pairs have one free column each, independent together with the shared columns because these are all the relations. This gives precisely the [two six-block configurations](../opposite-products.md#4-overlapping-four-term-relations-in-arbitrary-rank). The [fourth-point calculation](fourth.md#3-application-to-both-lines-at-once) excludes the difference case. In the sum case [the common-product theorem](pairs.md#1-only-the-common-product-survives) gives the stated two signed degrees and the [basis of coefficient lists](pairs.md#5-the-remaining-two-columns-of-coefficients). These proofs only use (2) outside $S$ in this component span, so they apply without any assumption on the remaining blocks.

Suppose $m\ge3$. The only relations of weight at most four are the basis relations up to scalar. Two of them meet in at most one block, and any combination with at least three nonzero coefficients uses at least six private blocks. The shared columns are independent. Modulo their span each relation has its own independent private direction. For a relation written $u+v=a+b$ with $u,v$ shared and $a,b$ private, its three possible projective collision labels are
$$
                        u+v,\qquad u-a,\qquad v-a .
$$
A collinear triple involving one of the last two must involve both by projection onto the private direction. The third label would be $u-v$ up to sign, absent because no other relation has these same shared blocks. Thus the opposing equations eliminate both private-direction labels. Among the remaining sums of consecutive shared columns, a collinear triple requires a triangle in the cycle and consistent cancellation at all three shared columns. Otherwise the opposing equations finish the proof.

## The triangle of shared blocks

In the remaining case orient the three shared columns $e_i$ and the three degrees so that $h_i=e_j-e_k$ for cyclic $(i,j,k)$. All three projective classes must occur. Let $u_i,U_i$ be the evaluations in degrees $h_i,-h_i$ on the shared representation. The private pair carries their negatives. Write $w_i=c_{e_i}>0$ for the weights in (2) at the shared blocks, and $A_i$ for the sum of the four weights of relation $i$. In particular $A_i>w_j+w_k$.

In degree $-h_i$ equation (2) gives
$$
              A_i u_i^2+D_i U_i+w_i u_j u_k=0
$$
and at $h_i$ the same equation with cases exchanged. At their common shared block $u_j,u_k$ use opposite slots. At the fourth projective point the two orientations give
$$
                \sum_{\rm cyc} w_k u_i U_j=0,\qquad
                \sum_{\rm cyc} w_k U_i u_j=0 .
$$
Here the slots agree, so we divided by two. Indeed $h_i-h_j$ is independent of the cyclic choice and has all three shared coordinates nonzero. It is neither a shared nor a private column, and is absent from $S$ by equality in (1).

Set $u_i=w_i x_i,\ U_i=w_i X_i$, and $P=\prod x_i,\ Q'=\prod X_i,\ \Delta=P-Q'$. Subtract the two opposing equations after multiplying by $u_i,U_i$. We obtain
$$
 \begin{gathered}
 x_i^3-X_i^3=-(b_i-1)\Delta,\qquad
 b_i=1+\frac{w_jw_k}{w_i A_i},\\
 \sum_{\rm cyc}x_iX_j=\sum_{\rm cyc}X_ix_j=0,\qquad
 T=\sum_i\frac1{b_i}>2 .                                      \tag{4}
 \end{gathered}
$$
For the inequality, replacing $A_i$ by $w_j+w_k$ would give equality by writing $1/b_i$ as $(1/w_j+1/w_k)/\sum_\ell 1/w_\ell$. The gap $\Delta$ is nonzero by distinct radical lines. Reverse all degrees if needed so $P\ne0$. If all $X_i$ vanish, multiplying the three cube equations gives $1=-\prod_i(b_i-1)$, impossible.

We use the [inverse quadratic map](pairs.md#3-one-triangle-and-its-reverse), giving the algebra for the unequal weights here. The two cyclic rotations of each nonzero list are independent, since proportional rotations of a real triple force equal entries, excluded by its distinct radical lines. Taking cross products in (4) gives nonzero $L,L'$ with
$$
                 x_i^2-x_j x_k=L X_i,\qquad
                 X_i^2-X_j X_k=L' x_i .
$$
Multiplying by $x_i,X_i$ and subtracting gives $(L-L')x_iX_i=-b_i\Delta$. Hence $x_iX_i=c b_i$ for some nonzero $c$. Put $S_b=\sum b_i$, $R_b=\prod b_i$. Then
$$
          P Q'=c^3 R_b,\quad LL'=c S_b,\quad
          x_i^3=P+cLb_i,\quad X_i^3=Q'+cL'b_i .
$$
Indeed the square of the quadratic map on $x$ is $(\sum x_i^3-3P)x=Lc S_b x$. The $b_i$ are distinct by the formulas for $x_i^3$ and the distinct real radical lines. Multiplying the cube formulas shows that the $b_i$ are all the roots of
$$
              z^3-S_b z^2-(P L'+Q'L)z/c^2-R_b .
$$
Thus $(P L'+Q'L)/c^2=-T R_b$. Set $V_*=P+cL=Q'+cL'$, where equality follows from (4). Then
$$
 V_*(P+Q')=(2-T)P Q',\qquad
 (V_*-P)(V_*-Q')=c^3 S_b .
$$
So the two real numbers $V_*/P,V_*/Q'$ have sum $2-T$ and product $1-T+S_b/R_b$. With $t_i=1/b_i$ their discriminant is
$$
              T^2-4\sum_{i<j}t_i t_j
                       =\sum_i t_i(2t_i-T)<0,
$$
since $0<t_i<1$ and $T>2$. This excludes the triangle and proves Theorem 1. The same final argument works at $T=2$.

## Counting strictly decaying polynomials

Write $p$ for the selected direction, $a$ for the selected minimizing offsets with $a_x=0$. Both are in the degree $D=3^s$ field of (3). On the selected coordinates consider
$$
                  X=xp+a+x^{-1/2}Z,\qquad Z_x=0
$$
with bounded $Z$. For an integer $m>0$ homogenize a general rational polynomial of degree at most $m$ to $F(X,z)$ of degree $m$. Substitute $X=p+za+y$, $y_x=0$. In this polynomial kill all monomials $z^k y^\alpha$ with
$$
                       2k+3|\alpha|\le 2m+2n .                 \tag{5}
$$
Each coefficient imposes at most $D$ rational linear conditions. Substitution of $z=x^{-1}, y=x^{-3/2} Z$ and multiplication by $x^m$ now give $O(x^{-n-1/2})$. In the original variables the resulting polynomial expands in powers of $x$ and of the unscaled error $X'-xp'-a'$. Each differentiation costs at most $x^{1/2}$ in this bound, including differentiation in the shared coordinate by the chain rule.

The number of integer vectors $(k,\alpha)$ in (5) is at most
$$
                    \frac{(m+n+1+3(n-1)/2)^n}
                              {n!\,(3/2)^{n-1}} .
$$
Indeed place the positive unit cube at each vector and enclose their disjoint interiors in the enlarged simplex. There are $\binom{m+n}n\ge m^n/n!$ unknowns. For $m=100n$, the ratio of conditions to unknowns is at most
$$
             \left(\frac{2}{3^{2/3}}\right)^{n-1}
                        \left(\frac{41}{40}\right)^n <1 ,
$$
using (1) and $n\ge7$. Thus rational linear algebra produces the claimed polynomials. On a grid of bounded denominator all their values and the indicated derivatives have bounded denominators, so strict decay gives eventual vanishing with a computable threshold.

For $n=13,\ D=81$ take $m=65$ and replace the right side of (5) by $2m$ for strict decay alone. The number of conditions is at most
$$
 81\sum_{j=0}^{\lfloor 2m/3\rfloor}
     \binom{j+11}{11}\bigl(1+\lfloor(2m-3j)/2\rfloor\bigr)
                      =219\,662\,025\,165\,900 .
$$
There are $220\,495\,674\,290\,430$ unknowns. This counts dimensions only. There is no need to construct the matrix for the existence result.

## Fraction fields and exact levels

For any nonzero polynomial in all original coordinates, the highest exponent of $x^{1/2}$ on substitution along the full tube is well defined. Its coefficient is a nonzero polynomial in $Z$. The exponent is additive on products because the polynomial ring of coefficients is a domain. The objective has exponent zero, since its order-zero term is the contact value plus a positive definite transverse quadratic evaluated at $Z$.

The cubic $C$ is absolutely irreducible. In normalized block coordinates its equations for a singular projective point require $y_j^2=xz_j,\ z_j^2=xy_j$ in every block. This leaves only finitely many possibilities since $x=0$ is impossible and at $x=1$ each pair has finitely many choices. A reducible cubic in this dimension has a positive-dimensional singular locus. Thus every $f-l$ is absolutely irreducible by its leading part.

Fix a rational $l$. Take a nonzero polynomial from (5) in all coordinates by projection, and divide off every factor $f-l$. This preserves the decay exponent by additivity, since the exponent of $f-l$ is still zero. Call the result $P$. It remains nonzero modulo $f-l$. Both $P$ and $X_iP$ for every original coordinate are strictly decaying, including on the level. Their ratios recover all the coordinates as rational functions, on the full space and on the level. For $l$ above contact the limiting transverse ellipsoid is smooth. After writing $t=x^{-1/2}$ the equation extends polynomially through $t=0$. The implicit function theorem solves for one transverse coordinate locally in terms of the others and $t$. Varying $t$ in a small positive interval gives a real open patch in the smooth locus of the level, Zariski dense there. Hence no nonzero class obtained this way disappears identically on such a patch. This proves Theorem 2.

These ratios have a common denominator vanishing at every sufficiently late grid visit. The theorem supplies equations for any classical attempt to bound those visits. A cutoff using OpenAI's arithmetic is already available for any four independent coordinates by [the transverse rows](../../transverse-rows/varying-places.md#transverse-rows-and-last-heights).
