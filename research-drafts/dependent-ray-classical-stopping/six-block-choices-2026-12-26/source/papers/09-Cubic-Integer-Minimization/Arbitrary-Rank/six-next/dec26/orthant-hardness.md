# Encoding the instance in the neutral cubic alone

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Complexity with a lattice](dependent-complexity.md#the-complexity-theorem) · [Uniform heights](dependent-heights.md#a-local-height-bound-independent-of-the-number-of-blocks) · [Arithmetic checks](check_orthant_hardness.py)

## A fixed feasible set in each dimension

Use the [neutral block problem](active-rank.md#the-sharp-bound) on the entire **ordinary nonnegative integer orthant**. Allow the number $r$ of blocks to grow. All input coefficients can be integers, all leading weights equal and all columns nonzero and projectively distinct. Impose the following promises in addition to neutrality.

* Every block occurs in at least one quadratic cross term.
* Each block has at most three other blocks as neighbors in those terms.
* The ternary rank is at least $(1/2+1/62)r$.

**Theorem.** Under these promises both strict and weak threshold are strongly $\mathsf{NP}$-complete. Exact minimum and lexicographically least optimizer are $\mathsf{FP}^{\mathsf{NP}}$-complete under polynomial-time metric reductions, and parity of the minimum is $\mathsf P^{\mathsf{NP}}$-complete. Every optimizer in the reduction determines the requested Boolean optimum. The ordinary integer points of every supplied sublevel have $O(L)$ bits per coordinate for total input length $L$.

For the lower bounds the only input besides the threshold is the cubic itself. We use distance three. A degree represented by an extra column can be paid for by a rational linear term. A [neutral triple of pairs](triple.md#1-a-neutral-end-with-three-representations) uses that column in an active cross term without changing the payment. The upper bounds are immediate from the [uniform proof](dependent-complexity.md#from-a-local-height-to-the-optimizer), using OpenAI's joint prime count. The construction and the comparison of **all** integer points for the lower bounds are elementary.

## A graph with prescribed weights

Take a simple graph on $n$ vertices with no isolated vertices and maximum degree three. Use positive integer weights $w_i$, let $W=\max_i w_i$, and put $J=2W+1$. Write $\mathcal E$ for its edge set, $E=|\mathcal E|$ and
$$
                 R=E+\sum_i \binom{\deg i}{2}.
$$
We construct an integer polynomial $G$ and a known positive odd integer $D_*$ with
$$
       \min_{\mathbb Z_{\ge0}^{2r+1}} G
                 =-D_* \max_{I\ {\rm independent}}\sum_{i\in I} w_i .       \tag{1}
$$
In fact all minimizers have common coordinate $x=0$, designated coordinates equal to the indicators of optimum sets and all remaining coordinates zero.

Here is the Boolean reduction, to specify the hardness used in (1). In a three-literal CNF replace occurrences of each variable by distinct copies, imposing the implications around a directed cycle of these copies when there are at least two. These new clauses have length two. The copies must agree, and each sign of each variable occurs at most twice. Use an adjacent pair of vertices for the two truth values of each variable, including unused variables, and a clique for each clause with one vertex for each position. Join that position to the truth value making its literal false. All degrees lie between one and three. At most one vertex per group can be taken, and all groups can be represented exactly when the formula is satisfiable. This gives the threshold reduction with all weights one.

For the exact outputs use the [lexicographic transcript construction](dependent-complexity.md#encoding-a-boolean-objective-by-parity-equations), where the CNF is satisfiable. For $t$ variables before copying, use a base weight $2^t$ on every vertex, adding $2^{t-i}$ to the true vertex of one designated copy of variable $i$. These additions sum to less than the base, so every maximum represents all groups. The residue modulo $2^t$ records the lexicographically greatest assignment. For a decision problem include the output of the verification circuit as a variable. Double all weights and add one to the true vertex of one copy of this output variable. This retains the optimum assignment and its output bit is the parity of the new optimum.

## Four kinds of columns

All named primes below are distinct and greater than three. Use the corresponding independent ternary basis vectors, with $m$ the positive integer given by exponents $0,1,2$, and $\theta_m=m^{-1/3}$. For a block write
$$
                 N_m(t,y,z)=t^3+m y^3+m^2z^3-3mtyz.
$$

1. Take one column $e_i$ with prime $m_i=\pi_i$ for each graph vertex.
2. For each edge $ij$ use an independent vector $b_{ij}$ with prime $q_{ij}$, and the two columns $b_{ij}$ and $e_i+e_j-b_{ij}$. Their radicands are $q_{ij}$ and $\pi_i\pi_j q_{ij}^2$. Denote their $y$ slots by $Y_{ij},Y'_{ij}$.
3. Take one column $c$ for each of the following $R$ labels,
$$
            h_{ij}=e_i+e_j\quad(ij\in\mathcal E),\qquad
            k_{i;jl}=-e_i+e_j+e_l\quad(j<l\text{ neighbors of }i).
$$
Use slots $y_c,z_c$ and radicands $\pi_i\pi_j$ and $\pi_i^2\pi_j\pi_l$, respectively.
4. For each $c$ use a separate group of three pairs. Its first column $p_1$ is the column $c$ **already counted**. Adjoin three independent basis vectors $h,p_2,p_3$ with new primes, the prime of $h$ denoted by $\rho$. The five additional columns are $p_2,p_3,h-p_1,h-p_2,h-p_3$.

The displayed labels are projectively distinct. In the third list the signed pattern on the three indices distinguishes the center, even in a triangle. The new independent components of the second and fourth lists separate them from the other lists. Every basis direction belongs to the span. Thus
$$
          r=n+2E+6R,\qquad s=\operatorname{rank}=n+E+3R=(r+n)/2 .
$$
Since $E\le3n/2$ and $R\le9n/2$, we have $r\le31n$. All primes required can be found by sieving a polynomial interval, and every radicand is bounded by a polynomial in $n$.

## The objective before shifting the shared coordinate

Let $S>8J\max q_{ij}$ be an odd integer, and use this same leading weight on every block. A large odd $B\ge5$ will be chosen later. We first give an objective $F$ in the shared coordinate $t$. On the vertex blocks use
$$
              S N_{m_i}(t,y_i,z_i-c_i),\qquad
                 c_i=\frac{1+w_i/(S m_i)}{3B}.
$$
On the two blocks for each edge use $S N_m(t,y,z)$ without translation. Add
$$
                     J\sum_{ij\in\mathcal E}
                        (y_i y_j-q_{ij}Y_{ij}Y'_{ij}).             \tag{2}
$$

On each group of three pairs use the following instance of the neutral construction. Write $p'_a=h-p_a$ and
$$
                L_a=(m_{p_a}m_{p'_a}/\rho)^{1/3}\in\mathbb Z .
$$
Indeed the exponent sum at each prime besides $\rho$ is zero or three. Put
$$
 \begin{gathered}
     u=\frac{\rho}{K}(1,1,-2),\qquad v=\frac{\rho}{K}(1,-2,1),\\
     b_{p}=\frac4{9K}(-\rho-2,\rho-1,0),\qquad b_{p'}=0,\qquad
     \ell=-2\rho/(3K^2) .
 \end{gathered}
$$
Use the same sufficiently large positive odd $K$ in all groups, so that $|b|,|\ell|,|L_a u_a|,|L_a^2 v_a|\le1/2$ throughout. A polynomial in $n$ suffices. Include in $F$ the contribution
$$
 S\left[\sum_{j\ {\rm in\ group}} N_{m_j}(t-b_j,y_j,z_j)
         +\sum_{a=1}^3(L_a u_a y_{p_a}y_{p'_a}
                       +L_a^2 v_a z_{p_a}z_{p'_a})+\ell t\right].
                                                                    \tag{3}
$$
This includes the leading norm of $c$. Finally add to $F$ the positive linear form
$$
 \sum_{ij\in\mathcal E}\left(\frac{4J^2}{9S}\,z_{h_{ij}}\right)
             +\frac{2J^2}{9S}\sum_{i;jl} y_{k_{i;jl}} .           \tag{4}
$$
In particular (4) only uses slots from the third list.

### Checking the two stationary conditions

The two evaluations on the right side of each comparison in (2), including $q_{ij}$, agree at $\gamma_{ij}=\theta_{m_i}\theta_{m_j}$. The translations of norms contribute only quadratic polars. In (3) the two lists have sum zero and $\theta_{p_a}\theta_{p'_a}=\rho^{-1/3}/L_a$. Thus the total quadratic at the direction is zero.

For the coefficient of $t$ on the direction plus a transverse offset, each group (3) contributes minimum zero before (4), by the [two neutral equations](triple.md#1-a-neutral-end-with-three-representations) with $\kappa=1/\rho$. Indeed
$$
 b_p\cdot u=-2\|v\|^2/(9\rho),\qquad
 b_p\cdot v=-2\|u\|^2/9,\qquad
 \ell=2(u\cdot v)/(9\rho).
$$
On the vertex and edge blocks use the [completion of the binary quadratics](../opposite-products.md#2-the-two-opposing-equations). The rational translations in $z$ do not enter (2), and none of these norms has a translation in $t$. The only nonzero slot contributions are $P_i=J\sum_{j\sim i}\gamma_{ij}$ at each vertex and $-J\gamma_{ij}$ at each of the two edge blocks. The minimum before (4) is the negative sum of their squares divided by $9S$. Since $\gamma_{ij}^2=\theta_{h_{ij}}^2$ and $\gamma_{ij}\gamma_{il}=\theta_{k_{i;jl}}$, (4) contributes exactly that sum, independent of transverse offsets. The total minimum is zero.

Every quadratic cross term in (2) or (3) has nonzero coefficient. There are no others. Thus all blocks are touched, and the maximum number of neighbors is at most three.

## An elementary bound uniform in the translation

There is an integer $A\ge1$, polynomial in $n,W$ when $S,K$ are taken as above, independent of $B$, bounding the sum of absolute coefficient values of $F$. For example expand in $t$ and all original slots, treating the $c_i$ as formal parameters, and take one plus the ceiling of the sum of absolute coefficients in that expansion. All $c_i$ are at most one.

On $t\ge0$ and the real nonnegative slots we have
$$
                         F\ge-A(1+20A)^3 .                       \tag{5}
$$
Indeed let $D$ be the maximum distance from $t$ of the slots after division by their respective directional entries. The leading part is at least $\tfrac12\max(t,D)D^2$, by the [norm identity](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection). The quadratic on the direction vanishes, and the directional entries are at most one. Hence the lower terms have absolute value at most $2A(tD+D^2+t+D+1)$. If $F\le0$ this gives $D\le20A$. With $p$ the direction and $e$ the original transverse displacement, $\|e\|_\infty\le D$ and $F(tp+e)=t q(e)+F(e)$ with $q(e)\ge0$ by neutrality. This proves (5).

Choose $B$ odd with $B\ge5$ and $B^3>16 A(1+20A)^3$, of polynomial magnitude in $n,W$. Define
$$
              G(x,\ldots)=D_* \bigl[F(x-B,\ldots)-F(-B,0)\bigr],
                      \qquad D_*=3^6 K^3 S^2 B^2 .
$$
Translation in $t$ preserves the two stationary conditions. For example in the exact expansion on the end, replacing $t$ by $x-B$ simply translates the transverse offset by the fixed vector with nonshared entries $B p_j$. The odd factor $D_*$ clears all denominators. In the vertex blocks $c_i^3$ occurs only in the removed constant, while $3S m_i c_i$ and $3S m_i^2 c_i^2$ have denominators dividing $B$ and $3B^2S$ respectively. All other denominators in (3) and (4) divide $D_*$. Thus the actual integer coefficients have polynomial magnitude for polynomially bounded $W$, and polynomial bit length for binary $W$.

## Comparing every integer point

First suppose $0\le x<B$. In a block of (3) the cubic in the shared coordinate changes from $(-B-b_j)^3$ to $(x-B-b_j)^3$, an increase of at least $x(B-1/2)^2$. This follows from the factorization of the difference of cubes, since both base arguments are negative. The same holds on the other blocks with $b_j=0$. These increases dominate every possible loss from the $\ell t$ terms, strictly when $x>0$.

On an edge block and on all blocks in (3) the mixed term of the norm is nonnegative. The pure slot cubes strictly dominate any negative pair terms there whenever a slot is nonzero. Indeed $ab\le(a^3+b^3)/2$ for nonnegative integers, these slots interact in disjoint pairs for each kind of slot, and all mixed coefficients have magnitude at most $S/2$ by choice of $S,K$. The linear form (4) is nonnegative.

In a vertex block $z_i=0$ minimizes at fixed $y_i$ since the cube is increasing and the mixed term increases with $z_i$. Relative to both slots zero, the contribution at $z_i=0$ is
$$
      S m_i y_i^3-(S m_i+w_i)(1-x/B)y_i
                           \ \ge\ S m_i(y_i^3-y_i)-w_i y_i.
$$
Equality holds at $x=0$. Together with (2), the comparison reduces to minimizing
$$
               \sum_i\bigl[S m_i(y_i^3-y_i)-w_i y_i\bigr]
                              +J\sum_{ij\in\mathcal E}y_i y_j .
$$
Decreasing any $y_i\ge2$ to one strictly improves this expression. So does deleting one of two adjacent ones, since $J>W$. The remaining values are exactly the negatives of the independent set weights. They occur at $x=0$ and with every other slot zero.

Finally for $x\ge B$, (5) gives $F(x-B,\ldots)>-B^3/16$. At $(-B,0)$ each shared cube contributes at most $-S B^3/8$ and the translated $z$ cubes only decrease the value. The total from the $\ell t$ terms is at most $r S B/2$. Thus $F(-B,0)\le-r S B^3/16$ and all these points have strictly positive cost. This finishes (1), including the description of every optimizer. Both threshold conventions follow by an integer cutoff or a half-integer adjustment. The odd factor preserves the parity bit.
