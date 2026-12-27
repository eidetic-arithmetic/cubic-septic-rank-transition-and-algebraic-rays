# The fourth point of a line of products

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The two six-block codes](../opposite-products.md#4-overlapping-four-term-relations-in-arbitrary-rank) · [The earlier pair equations](../opposite-products.md#2-the-two-opposing-equations)

## 1. The six-block decision

**Theorem 1.** For the six columns
$$
             e_1,e_2,e_3,e_4,\quad
             e_1+e_2+e_3,\quad e_1-e_2+e_4                       \tag{1}
$$
in the ternary space of dimension four, every neutral stationary end in the [distance-four problem](../opposite-products.md#1-a-distance-four-theorem) has zero cross-block quadratic part. This holds for arbitrary positive rational weights, arbitrary rational lower terms and arbitrary independent defining cube classes. Exact minimization and strict and weak threshold decisions on the stated lattices and subpolyhedra follow by classical arithmetic. There is no size condition on the defining radicals.

There are two collinear triples of repeated products. The opposing equations at a single product can no longer discard the other two. The missing constraint is at the **fourth projective point on each line**, which has no quadratic coefficient at all. The argument there also works as a deletion rule in larger codes.

Use the signed block notation of the earlier result. The radical lines $K_z$ are independent over $\mathbb Q$, $K_z K_w=K_{z+w}$, and $K_0=\mathbb Q$. A signed column $p$ designates one of the two coordinates of its block and $-p$ designates the other. Write $S$ for zero and all signed columns. An occupied class is a projective point $\{z,-z\}$ contributing a nonzero coefficient to the cross-block part $G_2$ of the quadratic. Each is a collision. In degree $z$ the contributions of the representations at the marked direction sum to zero.

After the separate block translations, let $P_j,R_j$ be the contributions of the signed slots of block $j$ to the gradient of $G_2$ at the mark, multiplied by the respective marked coordinates. Thus each term of value $w$ adds $w$ to exactly one slot at each of its two blocks. The [square completion](../opposite-products.md#2-the-two-opposing-equations) requires
$$
    W=\sum_j\big\{b_j(P_j+R_j)+
                  a_j(P_j^2+P_j R_j+R_j^2)\big\}
                      \in\bigoplus_{z\in S}K_z,\qquad
               a_j=1/(9\lambda_j)>0 .                           \tag{2}
$$
The $b_j$ are arbitrary rational translations of the common coordinate in the individual blocks. The formula is symmetric in the two slots and is valid after every choice of signs for the columns.

## 2. A deletion rule

Consider signed columns $p,q,r,s$ of four different blocks with
$$
                 s=p-q+r .
$$
Write
$$
     l=p+r=q+s,\qquad m=p-s=q-r,\qquad
     h=l+m=p+q,\qquad k=l-m=p-q-r=r+s .
$$
The four projective points on their line are distinct by independence of $p,q,r$, and none belongs to $S$ by distance four.

**Lemma 2.** Suppose the only representations of $l,m$ are the two displayed for each. Among the possible occupied classes, allow $h$ with any number of representations, and omit $k$. Assume $h$ has no representation involving the four blocks other than $p+q$. In (2) suppose that contributions from products of **different projective classes** at $\pm l,\pm m,\pm k$ can come only from the three classes $l,m,h$. Then the coefficients in both orientations at $l,m$ vanish.

The support condition can be checked by enumerating signed sums of classes before evaluating any coefficients. One may also discard products supported on disjoint sets of blocks. No restriction is put on the equations at $\pm h$.

**Proof.** Use $X,Y$ for the values in degrees $l,-l$ on the first representation $p+r$ and its negative. Use $U,V$ for those in degrees $m,-m$ on the first representation $p-s$ and its negative. The second representations carry their negatives. Finally let $H,K$ be the values on $-p-q,p+q$, respectively. The corresponding elements are real and lie on their prescribed radical lines. In the two slots of each of the four blocks the relevant terms are
$$
\begin{array}{c|cc}
             &+&-\\ \hline
 p&X+U+K&Y+V+H\\
 q&-X-U+K&-Y-V+H\\
 r&X-V&Y-U\\
 s&-X+V&-Y+U .
\end{array}                                                      \tag{3}
$$
Other contributions at $h,-h$ on other blocks do not meet $l,m$.

Put $a=a_p,b=a_q,c=a_r,d=a_s$ and
$$
 A=a+b+c+d,\qquad \alpha=a-b,\qquad \gamma=a+b-2c-2d .
$$
In degrees $-l,l,-m,m$ the equations from (2) are
$$
\begin{aligned}
 A X^2+\alpha H U+D_l Y&=0,&
 A Y^2+\alpha K V+D_l X&=0,\\
 A U^2+\alpha H X+D_m V&=0,&
 A V^2+\alpha K Y+D_m U&=0 .
\end{aligned}                                                    \tag{4}
$$
Here $D_l=b_p+b_r-b_q-b_s$ and $D_m=b_p+b_s-b_q-b_r$. In checking signs in this display one must use the same ordering for the chosen representations as in (3).

Multiply the four equations of (4) by $X,Y,U,V$ respectively and subtract within each row. This removes both translation terms and gives
$$
        A(X^3-Y^3)=A(U^3-V^3)=-\alpha(HXU-KYV).                 \tag{5}
$$
At the fourth point, degrees $k,-k$ have no linear entries and no squares from a single class. The three mixed pairs in each degree give
$$
  2\alpha(KU+HY)+\gamma XV=0,\qquad
  2\alpha(HV+KX)+\gamma YU=0 .                                  \tag{6}
$$
For instance $k=h+m=-h-l=l-m$. In the coefficient of $XV$ the first two blocks use opposite slots, while the other two use equal slots with opposite representation signs. This yields $\gamma$.

Write $D=X^3-Y^3=U^3-V^3$. Eliminate $H,K$ in (6) without division. Multiplying by the adjugate of the matrix with rows $(Y,U)$ and $(V,X)$ gives
$$
\begin{aligned}
 2\alpha(XY-UV)H&=-\gamma(X^2V-YU^2),\\
 2\alpha(XY-UV)K&=-\gamma(Y^2U-XV^2).
\end{aligned}
$$
Multiply by $XU,YV$ respectively and subtract. The right side becomes $\gamma (XY-UV)D$. By (5) this yields
$$
                   (2A+\gamma)(XY-UV)D=0 .                      \tag{7}
$$
The first factor is $3(a+b)>0$. If $D=0$, the injectivity of the real cube map and disjointness of $K_l,K_{-l}$ and of $K_m,K_{-m}$ give the result. If $XY=UV$, the ordered pairs $(X^3,-Y^3)$ and $(U^3,-V^3)$ have the same sum and product. Thus either $(X,Y)=(U,V)$ or $(X,Y)=(-V,-U)$. The four labels are distinct, so either coincidence forces all four values to vanish. The proof includes zero variables, equal weights and a missing class $h$. $\square$

## 3. Application to both lines at once

For (1) the complete list of projective collisions, with signed indices in the order of (1), is
$$
\begin{array}{c|c|cc}
 j&z_j&\multicolumn{2}{c}{\text{representations}}\\ \hline
1&e_1+e_2 &(1,2)&(-3,5)\\
2&e_1-e_2 &(1,-2)&(-4,6)\\
3&e_1+e_3 &(1,3)&(-2,5)\\
4&e_1+e_4 &(1,4)&(2,6)\\
5&e_2+e_3 &(-1,5)&(2,3)\\
6&e_2-e_4 &(1,-6)&(2,-4).
\end{array}
$$
Indeed a relation has last two entries $u,v$ and first four $-u-v,-u+v,-u,-v$. The weight-four words have exactly one of $u,v$ nonzero, and the three partitions of each give the table. With both nonzero the weight is five. The only collinear triples of distinct classes are $\{1,4,6\}$ and $\{2,3,5\}$, as seen by cancelling the third and fourth coordinates.

Apply Lemma 2 to blocks $(1,2,4,6)$. Then $l=z_4,m=z_6,h=z_1$ and $k=e_1-e_2-e_4$. The collinear triples give the condition at $\pm l,\pm m$. For the fourth point the only signed sums from distinct classes giving $k$ are
$$
                  z_4-z_6,\qquad z_1+z_6,\qquad -z_1-z_4 .
$$
This follows by looking first at the fourth coordinate and then at the third. The opposite sums give $-k$. Hence classes 4 and 6 vanish. Changing the sign of column 2 and interchanging columns 3 and 4 and columns 5 and 6 exchanges the two configurations. Applying the same lemma eliminates 3 and 5. Only 1 and 2 remain, each with two representations. The [opposing equations](../opposite-products.md#2-the-two-opposing-equations) eliminate both.

The [decision argument](../opposite-products.md#3-decision-and-scope) now applies unchanged. At zero drift the separate block translations remove the quadratic and the remaining linear term vanishes by rational independence. Two distinct cubic fields give bounded nonzero norms on a given sublevel, then a computable last height by the comparison of the two real unit powers. Other drift signs and the feasible domain test use the positive transverse form and density as there. This proves Theorem 1. The [exact checks](check_fourth.py) expand (3), verify the elimination identity and enumerate the signed sums.

## 4. Larger codes

The deletion rule and the earlier opposing equations may be applied repeatedly to any current list of possible occupied classes. The tests use only the ternary labels, their representations and the block incidences. If two blocks are left untouched they suffice for the same optimization algorithm. In particular arbitrary direct sums of copies of (1) and codes covered by the earlier cap result work with independent weights and arbitrary rational lower terms. A cross-summand collision would require a weight-four relation meeting both summands, impossible since both distances are at least four. Mixed products between the collision lists of two summands vanish in (2) by disjointness of blocks.

The other six-block configuration has a triply represented class. [A neutral example](triple.md#1-a-neutral-end-with-three-representations) shows that deleting every occupied class cannot work there. This distinction holds before any quantitative height question.
