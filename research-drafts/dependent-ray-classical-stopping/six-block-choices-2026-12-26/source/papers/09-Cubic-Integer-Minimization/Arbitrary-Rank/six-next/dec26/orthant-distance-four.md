# Hardness at distance four and arbitrarily close to extremal rank

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The integer orthant reduction](orthant-hardness.md#a-fixed-feasible-set-in-each-dimension) · [The rank bound](active-rank.md#the-sharp-bound) · [Exact checks](check_orthant_four.py)

## The theorem

All the [complexity conclusions on the ordinary integer orthant](orthant-hardness.md#a-fixed-feasible-set-in-each-dimension) hold at **minimum distance four**, with integer coefficients, equal leading weights, every block touched, and at most three neighbors per block. The two thresholds are strongly $\mathsf{NP}$-complete. Value and lexicographically least optimizer are $\mathsf{FP}^{\mathsf{NP}}$-complete, and parity of the minimum is $\mathsf P^{\mathsf{NP}}$-complete. The hardness reductions may impose
$$
        \frac{s}{r}\ \ge\ \frac12+\frac1{29},\qquad
                   0<2r-3s\le r^\epsilon
$$
for any fixed $\epsilon>0$, where $s$ is the ternary rank on $r$ blocks. In particular any fixed rank proportion strictly below $2/3$ can be imposed as a lower bound. The approach to $2/3$ uses polynomial padding by independent active groups. At equality the [extremal rank theorem](active-rank.md#the-sharp-bound) forces every cross-term component to have just two blocks, so the graph construction below does not reach equality.

The key is to cancel each edge square using two additional representations of its degree. Only products of incident edges require extra columns. Their signed patterns on a graph of girth at least five allow these columns without introducing three-term relations.

## Changing the graph and controlling all short dependencies

Start with the [graph of maximum degree three](orthant-hardness.md#a-graph-with-prescribed-weights), on $n_0$ vertices with $E_0$ edges, positive weights at most $W_0$ and no isolates. Replace each edge by a path of length three whose two new vertices have the same even weight $2(W_0+1)$. At fixed old vertices their best total on that path is this weight unless both endpoints are selected, when it is zero. Consequently deleting a vertex incident to a violated old edge strictly improves the best possible score. The optimum grows by $2(W_0+1)E_0$, an even known constant, and the old part of every optimum is optimal for the original graph.

Write $n,E,w_i,W$ for the parameters of the new graph, and $Q=\sum_i\binom{\deg i}{2}$. Its girth is at least nine. Use the following columns, with all independent vectors given distinct primes greater than three.

* The $n$ vertex columns $e_i$ with primes $\pi_i$.
* For each edge $ij$, two pairs $b_{ij,a},e_i+e_j-b_{ij,a}$ for $a=2,3$, with $b_{ij,a}$ independent new vectors of primes $q_{ij,a}$.
* For each two neighbors $j<l$ of $i$, one column $k_{i;jl}=-e_i+e_j+e_l$. Include the five additional columns of a [neutral group of three pairs](orthant-hardness.md#four-kinds-of-columns) with $p_1=k_{i;jl}$.

There is no column of degree $e_i+e_j$. Besides projective distinctness, no three columns are dependent. To see this first consider the vertices and the $k$ columns. A triple of vertices supporting a $k$ column has a unique center, since there is no triangle. Thus two $k$ columns have different supports, so their signed sum cannot equal a single vertex. A single $k$ column cannot be covered by two vertices either.

In a three-term relation among the $k$ columns, every index in their union occurs at least twice. Thus their union has size at most four, hence exactly four. The graph on these four vertices is a forest. For it to contain three distinct paths of length two it must be a star. The three pairs of leaves give the three possible $k$ columns. Cancellation at each leaf would require pairwise opposite coefficients on all three columns, impossible.

A short relation using any $b_{ij,a}$ direction must use both columns of its pair with equal coefficients. Their sum $e_i+e_j$ is not a column up to sign. In the additional groups each fresh $p_2$ or $p_3$ direction likewise requires a pair, whose sum is the private $h$, also absent. Without these two directions the only remaining column using that private $h$ is $h-p_1$, impossible in a relation. This proves distance at least four. Equality holds by the edge comparisons.

The counts are $r=n+4E+6Q$ and $s=n+2E+3Q=(r+n)/2$. Write $Q_0=\sum_i\binom{\deg_0 i}{2}$ on the old graph. Then
$$
        r=n_0+26E_0+6Q_0\le n_0+38E_0
                     \le \tfrac{29}{2}(n_0+2E_0)=\tfrac{29}{2}n
$$
since $Q_0\le2E_0$ and $E_0\le3n_0/2$. This gives the first rank inequality. Also $r>3n$ because $E>n/2$, giving $2r-3s>0$. If the stronger proximity is required, adjoin independent groups of three pairs, with all four generating directions fresh in each group. Each adds six to $r$ and four to $s$, leaves $2r-3s$ unchanged and preserves distance four. Taking the final number of blocks at least the original $r^{\lceil1/\epsilon\rceil}$ suffices.

## The two extra pairs for each edge

Use the [objective notation of the orthant proof](orthant-hardness.md#the-objective-before-shifting-the-shared-coordinate). Put
$$
          J=2W+1,\qquad P_{ij}=\pi_i\pi_j,\qquad C_{ij}=J P_{ij}.
$$
Use one odd $S>8\max_{ij,a} C_{ij}q_{ij,a}^2$. The vertex norms $S N_{\pi_i}(t,y_i,z_i-c_i)$ and $c_i=(1+w_i/(S\pi_i))/(3B)$ are unchanged. All groups of three pairs, including any padding, use [equation (3) there](orthant-hardness.md#the-objective-before-shifting-the-shared-coordinate), with $K$ chosen after the groups have been specified.

For edge $ij$ abbreviate $P=P_{ij}, C=C_{ij}, q_a=q_{ij,a}$. Use the two extra pairs, with slots $(Y_a,Z_a),(Y'_a,Z'_a)$ and radicands $q_a,P q_a^2$. Give the first block of each pair the translation $t-b_a$, the other no translation, with
$$
              b_2=\frac{4J}{9S},\qquad b_3=b_2+\frac{4C}{9S}.
$$
Include their four norms with weight $S$. In place of the previous mixed terms add
$$
      C\left(y_i y_j-q_2Y_2Y'_2+q_2^2 Z_2Z'_2-q_3^2 Z_3Z'_3\right)
                             -\frac{2JC}{9S}t .                  \tag{1}
$$
The only further linear correction in the entire objective is
$$
                 \sum_{i;jl}\frac{2C_{ij}C_{il}}{9S}\,y_{k_{i;jl}}.        \tag{2}
$$

### Checking neutrality

Set $\gamma=(\pi_i\pi_j)^{-1/3}$. The evaluations of the two signed lists on the three representations of the edge degree are $\gamma u,\gamma^2 v$ with
$$
                  u=(C,-C,0),\qquad v=(0,C,-C).
$$
Both have sum zero. In the part of the completed square coming from this edge alone, the vector of common translation sums is $b=(0,b_2,b_3)$. The $z$ translations on the vertices do not enter the mixed terms. The two single-edge equations and the constant contribution are
$$
 b\cdot u=-\frac{2\gamma^3}{9S}\|v\|^2,\qquad
 b\cdot v=-\frac2{9S}\|u\|^2,\qquad
 \frac{2\gamma^3}{9S}u\cdot v=-\frac{2JC}{9S} .
$$
These are exactly the terms from [completing the squares](../opposite-products.md#2-the-two-opposing-equations), each pair having two blocks of weight $S$. The last expression gives the linear coefficient in (1).

Each shared vertex has only the first slot occupied by the graph. Thus the missing cross contributions to the square are exactly the products of the readings of two incident edges, with multiplier $2/(9S)$. Their radicals multiply to $\theta_{k_{i;jl}}$, so (2) supplies them all. This proves neutrality without changing the separate groups. All blocks are active and none has more than three neighbors.

### Comparing all costs

Apply the [uniform real estimate and shared translation](orthant-hardness.md#an-elementary-bound-uniform-in-the-translation) to this $F$. The new translations have magnitude at most $1/2$, all mixed coefficients on private pairs at most $S/2$, and the extra linear terms of (1) have coefficient of magnitude at most $S/2$ each. There are at most $r$ such terms including those from groups. Thus the [comparison of all integer points](orthant-hardness.md#comparing-every-integer-point) holds unchanged. On the slice $x=0$ the graph penalty on edge $ij$ is $C_{ij}y_i y_j$. Every $C_{ij}>W$, as required. The same odd multiplier $3^6 K^3 S^2 B^2$ clears the new denominators too, since the translated cubes with denominators dividing $(9S)^3$ are multiplied by $S$. The use of $C=J P$ avoids a denominator from each separate edge prime in the shared coefficients.

The minimum is the negative of this odd multiplier times the new optimum weight, and every minimizing point records such a set on its vertex slots. The polynomial sizes, strong threshold reductions and output reductions follow as in the ordinary orthant theorem.
