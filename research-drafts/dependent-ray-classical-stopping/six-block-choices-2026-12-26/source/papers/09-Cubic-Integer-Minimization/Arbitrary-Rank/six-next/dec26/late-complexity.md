# Rare exceptional translates and exact bit complexity

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The list and its recovery](late-list.md) · [Earlier complexity classes](dependent-complexity.md) · [Checks](check_late_list.py)

## No restriction on the rank

Use a [neutral block objective](active-rank.md#the-sharp-bound) with at least two blocks on a rational subpolyhedron of the nonnegative orthant and a full-rank rational affine lattice. The columns are nonzero and projectively distinct. Let $L$ be total explicit binary length. Write $r$ for the number of blocks and $u=\min(s,r/t)$ as in the [list theorem](late-list.md#the-list-theorem).

**Theorem 1.** Threshold, exact minimum, empty status and the lexicographically least optimizer, with all coordinates written out, admit a deterministic bit algorithm in time
$$
            2^{O(r L)}+L^{O(1)}\exp\!\big((2+u)^C\big) .          \tag{1}
$$
The first term can be replaced by polynomial time with an ordinary $\mathsf{NP}$ oracle. The other term needs no oracle. In particular the neutral problem is in deterministic exponential time, including exact witness output, even at intermediate ranks.

**Proof.** For threshold include its length in $L$. For minimization use the [small feasible incumbent argument](dependent-complexity.md#from-a-local-height-to-the-optimizer). If feasible there is a point of $O(L)$ bits per coordinate and the absolute value there is at most $2^{O(L)}$. A product of input denominators gives a grid denominator of $O(L)$ bits. Thus $B=C_1 L$ with an absolute effective constant suffices in the [list theorem](late-list.md#the-list-theorem) to include all candidates needed. This also gives finiteness of the nonempty incumbent sublevel and attainment. The elementary part of the search considers only points with $O(L)$ bits per coordinate. Enumerate these, or use polynomially many ordinary $\mathsf{NP}$ queries, clearing the grid and binary searching on the value then on the coordinates. For strict thresholds use the same grid. All polynomial checks use rational arithmetic. One may take a sufficiently large short box even if it overlaps the list.

For the other part, compute the entire late list once and check the polyhedron and the lattice at each entry by linear algebra. Compare the best points of the two searches by exact value and then lexicographic order. Polynomial factors in the output bit costs are covered by enlarging $C$. This proves (1). The exponential dependence on $u$ is charged once to the list search, with a fixed number of integer variables per band. Enumerating a box of all points at the variable-rank height would give a much larger time bound.

## One perturbation in any lattice direction

Fix the objective and a full-rank rational lattice $\Lambda$ in the same dimension. Take any collection of **distinct cosets** $v_j+\Lambda$. The rational polyhedron in the orthant, the threshold and the descriptions of the cosets may all vary with $j$. Let $L$ bound the instance lengths, using separate instances, without charging for the collection.

**Theorem 2.** Outside at most $(2+u)^C$ indices, every point in the queried sublevel and every optimizer have $O(L)$ bits per coordinate. The same exceptional cosets work for **all** queries of the stated lengths at once.

Indeed the [single late list](late-list.md#the-list-theorem) for $B=C_1 L$ is shared across the collection. Each point belongs to at most one coset. The short assertion of the theorem there handles every other coset.

In particular take any primitive vector $w$ of $\Lambda$, for example any column of a lattice basis. Use
$$
                     v_j=v+(j/q)w,\qquad 0\le j<q .
$$
These are distinct modulo $\Lambda$ by primitivity. A uniform random $j$ gives a failure probability at most
$$
                       \min(1,(2+u)^C/q)                           \tag{2}
$$
for the short search to cover every optimizer and all queried sublevel points. One may make the perturbation as small as desired by replacing $q$ in the denominator with an integer $Q\ge q$, charging the bit length of $Q$. No change to the objective, weights or neutral identities is needed. More generally, pairwise disjoint affine lattices with different linear parts give the same count.

Thus for $q$ exponential in an input size parameter, with polynomial length descriptions, the short $\mathsf{NP}$ threshold test and $\mathsf{FP}^{\mathsf{NP}}$ optimizer algorithm fail on at most an exponentially small fraction of the perturbed instances. Here failure refers to the returned answer **on the perturbed input**. The theorem gives no random reduction to decide a fixed exceptional translate. The bounds apply even when the polyhedra are chosen after the cosets.

## Fixed data and short advice even for an exceptional translate

For each size bound $L$ fix an objective of length at most $L$ and an integer $c>0$ of polynomial bit length. Vary the rational polyhedron, threshold and rational affine lattice $v+\Lambda$ freely within length $L$, subject only to
$$
                              c\mathbb Z^n\subseteq\Lambda .
$$
In particular all translates of any one fixed rational lattice basis of length at most $L$ are allowed. To obtain $c$ in that case clear the denominators of the inverse basis.

**Theorem 3.** Polynomial advice depending only on $L,f,c$ suffices for $\mathsf{NP}$ threshold tests and $\mathsf{FP}^{\mathsf{NP}}$ exact minimum with empty status. In the latter bound one may return the lexicographically least optimizer either directly or by its index in the advice when it is late. The index allows exact comparisons against any supplied rational affine inequality of length at most $L$. The result for parity of a promised integer minimum is $\mathsf P^{\mathsf{NP}}$ with the same advice. The advice need not contain the full late coordinates.

**Proof.** Use the same shared list as in Theorem 2. Store its order by lexicographic comparison and for each late point $P$ store the following.

* Store $f(P)$ exactly. Its denominator has polynomially many bits by the coefficient and coordinate denominators. Its upper bound is $2^B$. For a lower bound use $P=xd+a+w$ and $f(P)=xq(w)+f(a+w)$ with $q\ge0$ and $a,w$ of magnitude $2^{O(B)}$ by [(2)](late-list.md#subtraction-before-the-arithmetic-estimate). Hence $f(P)\ge-2^{O(B)}$.
* For each coordinate store its fractional part and its integer part modulo $c$. These numbers give a rational vector congruent to $P$ modulo $c\mathbb Z^n$, enough for exact membership in every queried affine lattice.
* Store a short rational representative preserving the signs, including zeros, of all rational affine forms of length at most $C_2 L$ at $P$. Choose the absolute $C_2$ also to cover comparisons to individual coordinates from the short search.

To justify the last item, clear each such form to an integral one of $O(L)$ coefficient bits. For each nonzero sign require the corresponding signed form to be at least $\delta$, and keep every zero as an equality. Add $0\le\delta\le1$ and maximize $\delta$. There are finitely many forms, so the true point makes a strictly positive value feasible. Split variables into positive and negative parts. The resulting pointed polyhedron has an optimal vertex, whose bit cost is polynomial by the determinant bound on a basis of constraints. The number of constraints has no effect on that estimate. Its rational vector gives the desired representative.

Now check each advised point using these data and do the short search as in Theorem 1. A late point can be compared to a short one using the sign representative, and two late points by their stored order. An actual late coordinate of unknown bit length is not promised in this last polynomial bound. If the lattice is allowed arbitrary varying moduli with no common $c$ of polynomial bit length, the residue argument does not apply.

## Hardness surviving every perturbation

The short part already has the ordinary hardness even for a fixed objective and a fixed linear lattice at each number of Boolean variables. To see this with no effect from the rare translates, fix $a\ge1$, $q=2^a$ and $Q=4q+1$. Take $a+1$ blocks indexed from zero, radicands the first $a+1$ primes and
$$
       f=Q^3\sum_{i=0}^a (w_i/m_i) N_{m_i},\qquad
       w_0=1,\quad w_i=2^{a-i}\quad(1\le i\le a).
$$
Here $N_m=x^3+my^3+m^2z^3-3mxyz$. This is neutral with zero lower terms. Use $\Lambda=\mathbb Z^n$ and translate by $(2j/Q)e_{y_0}$ for **every** $0\le j<q$. The common coordinate and all $z_i$ are fixed to zero by the polyhedron. Put $0\le y_0\le1/2$ and $0\le y_i\le1$ for $i\ge1$. Then $y_0=2j/Q$ and the remaining $y_i$ are bits. Impose the linear inequalities for a CNF on the truth values $1-y_i$, each clause requiring a sum of literal values at least one. On this set
$$
                       f=8j^3+Q^3\sum_{i=1}^a 2^{a-i}y_i.
$$
The threshold $Q^3 2^a$ tests feasibility, with either strictness. On satisfiable formulas the unique optimizer gives the lexicographically greatest truth assignment, also read from the quotient of the value by $Q^3$. Its last complemented bit is the parity since $Q$ is odd. The [oracle transcript reduction](dependent-complexity.md#encoding-a-boolean-objective-by-parity-equations) places the desired output bit last and the maximizing transcript first. Thus threshold is $\mathsf{NP}$-hard, value and lexicographic optimizer are $\mathsf{FP}^{\mathsf{NP}}$-hard under polynomial-time metric reductions, and integer parity is $\mathsf P^{\mathsf{NP}}$-hard throughout this family. All points here are short, for all the translates. These are uniform lower bounds on explicit families. No separation of advice classes is being assumed.
