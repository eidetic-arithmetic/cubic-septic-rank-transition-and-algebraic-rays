# A polynomial rank cutoff for the weighted cubic

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Fourier reduction](fourier-weights.md#weights-with-few-fourier-coefficients) · [Original dimension argument](ternary-lines.md#a-finite-ternary-obstruction-in-characteristic-zero) · [Checks](check_sparse_fourier.py)

## The bound

In the notation of [the Fourier theorem](fourier-weights.md#weights-with-few-fourier-coefficients), one may take
$$
                               s_*(p)=O(p^{46}) .
$$
More explicitly, take the full projective system of $n=3^s$ conjugate coordinates, with positive rational weights and arbitrary rational neutral lower terms. If the weights outside a subspace $W$ agree with an even function having $p$ nonzero Fourier coefficients, then for absolute computable $C,c$
$$
            \operatorname{codim}W>Cp^{46}
                \quad\Longrightarrow\quad
            \|X\|_\infty\le H^{n^c}
$$
for every grid point in the specified orthant sublevel. Here $H$ has [the usual input bounds](ternary-lines.md#a-uniform-bound-at-every-neutral-shift), with no bound on the auxiliary function. In particular for $W=0$ this covers arbitrary positive weight rules on up to $(\log_3 s-O(1))/46$ linear readings of the block labels. It also covers a constant plus a weighted sum of up to a sufficiently small multiple of $s^{1/46}$ hyperplane indicators when positive, since each indicator needs only the zero frequency and one opposite pair.

The Fourier theorem gives a sufficient codimension exponential in $p^2$. We retain its recovery of functions with unknown poles. The change is in how many coordinates have to be controlled and how much dimension is lost at each step.

## A fractional dimension drop

Use the hypotheses of the [finite ternary lemma](ternary-lines.md#a-finite-ternary-obstruction-in-characteristic-zero). Over an algebraically closed field of characteristic zero take a finite set $S$ of tuples of length $m\ge1$. On $T=\mathbb F_3^3$ with basis $a,b,c$, let a union of at most $h$ locally closed conditions given by equations of degree at most $q\ge1$ and open conditions describe arrays of such tuples. Assume the tuple at zero is fixed, every ordered triple from $S^3$ occurs at $a,b,c$ in an array entirely in $S$, and in every allowed array over every algebraically closed extension each tuple on a line is algebraic over the ground field and the other two. Put
$$
                  K=h q^{27m},\qquad J=\lfloor\log_{12/11}m\rfloor+1.
$$
Then
$$
                     |S|\le K^{(6^J-1)/5}.                        \tag{1}
$$

**Six constraints.** Take a closed set of dimension $d>0$ containing $S$. Constrain just the tuples at
$$
                         a,\ b,\ c,\ a+b,\ b+c,\ c+a
$$
to lie in this set. At the generic point of each surviving component let $A_i$ be the span of the differentials of tuple $i$ over the ground field in the differentials of the function field. By separability and the fixed tuple at zero,
$$
          A_0=0,\quad A_{-i}=A_i,\qquad A_{i+j}\subseteq A_i+A_j.
$$
This follows using $-i-j$ as the third point on a line, with the case of coinciding indices automatic. The six listed spaces have dimension at most $d$. All the spaces are contained in $A_a+A_b+A_c$. Write
$$
                     f=3d-\dim(A_a+A_b+A_c).
$$
We claim $f\ge d/4$. This gives a dimension bound $11d/4$ on the projection to tuples $a,b,c$, since its dimension on each component is the dimension of the span of their differentials.

Let $N$ be the kernel of addition on the external direct sum of $A_a,A_b,A_c$. Let $N_a,N_b,N_c$ be its coordinate projections. Map the sum of the spaces onto
$$
               E=(A_a/N_a)\oplus(A_b/N_b)\oplus(A_c/N_c).
$$
This is well-defined since every relation is killed. Each slot has dimension at least $d-f$, since
$\dim N+\sum_{i=a,b,c}(d-\dim A_i)=f$. Write $B_i$ for the image of $A_i$ in $E$. All inclusions above persist. In particular $L=B_{a+b+c}$ projects onto each slot, since for example $B_a\subseteq L+B_b+B_c$.

**Signed sums.** Define a linear map from the external direct sum of $B_{a+b},B_{b+c},B_{c+a}$ to $E$. On the three summands respectively use
$$
   (x,y,0)\mapsto (x,-y,0),\qquad
   (0,y,z)\mapsto (0,y,-z),\qquad
   (x,0,z)\mapsto (-x,0,z).
$$
Each $(x,y,z)\in L$ projects to elements of all three summands since $L\subseteq B_{a+b}+B_c$ and cyclically. These three projections form a kernel vector, giving an injection of $L$ into the kernel.

The image contains $B_{a-b}$. Indeed this space lies in $B_{a+c}+B_{b+c}$ and in the first two slots. Thus each element is a sum $(x,0,z)+(0,y,-z)$. Take the negative of the first summand and the second unchanged as inputs to obtain $(x,y,0)$. Cyclically the image contains $B_{b-c}$. Since $a+b+c=(a-b)+(c-b)$ over $\mathbb F_3$, the image contains $L$. For $(x,y,z)\in L$ it now contains
$$
               (x,y,z)+2(x,-y,0)+(0,y,-z)=(3x,0,0)
$$
and the cyclic versions. In characteristic zero the map is onto, by surjectivity of the projections from $L$. Rank and nullity therefore give
$$
                   3d\ge \dim E+\dim L\ge4(d-f),
$$
proving the claim. This step requires no individual dimension bounds on the difference spaces or on $A_{a+b+c}$.

## Slicing finite products

**Lemma.** Let $S^\ell$ lie in an affine closed set $R$ of dimension $e$ and degree $M$, counting the sum of the degrees of all irreducible components. Then $S$ is contained in an affine closed set of dimension at most $f=\lfloor e/\ell\rfloor$ and degree at most $M$.

Induct on $\ell$, the case $\ell=1$ being immediate. If some fiber over a first tuple in $S$ has dimension below $e-f$, use that fiber. Its degree is at most $M$ by linear section and it contains $S^{\ell-1}$. The induction applies since $\lfloor(e-f-1)/(\ell-1)\rfloor\le f$. Otherwise take $e-f$ general affine hyperplanes in the remaining slots. These meet every one of the specified fibers simultaneously, since each has dimension at least $e-f$ and $S$ is finite. They cut the whole set to dimension at most $f$. Indeed on each current component a general such hyperplane either misses its projection or cuts dimension by one, and on each of the finitely many required fibers this is the usual affine linear section. The closure of the projection to the first tuple now contains $S$ and has the required bounds. Linear sections and projection with closure do not increase the degree in this convention.

**Iteration.** Start with the ambient affine space. At each step with current degree $D$ and dimension $d>0$, constrain the six indicated tuples to the current set. The closure of the projection to $a,b,c$ has degree at most $KD^6$ by the [same Bézout estimate](ternary-lines.md#a-finite-ternary-obstruction-in-characteristic-zero). Indeed the initial six cylinders cost $D^6$, then on each of the $h$ pieces at most $27m$ cuts that lower dimension are needed on any branch. Open conditions remove components upon taking closure. The projection contains $S^3$ by hypothesis. Slicing gives a new set containing $S$ of degree at most $KD^6$ and dimension at most $\lfloor11d/12\rfloor$. Since $(11/12)^J m<1$, iteration reaches dimension zero. This proves (1).

## Counting the packets

Apply (1) directly to the [cosets of functions with unknown poles](fourier-weights.md#recovering-the-poles-without-knowing-their-positions). In that notation take $t$ minimal with $L=3^t>4p$ and
$$
            m=L(3p+1),\qquad h=3^9\,2^{(27Lp)^2},\qquad q=8p+5 .
$$
Here $L$ is a packet size. The distinguished poles make the tuples distinct. The kernel construction gives all triples including repetitions, and recovery from $L$ evaluations gives the required algebraicity on all lines. These facts hold on the entire constructible set used there, with no requirement that additional poles of different functions be disjoint. Thus a point beyond the [common-curve cutoff](one-curve.md#the-simultaneous-conclusion) at $s\ge4$ forces
$$
  \operatorname{codim}W
       \le\lceil\log_3(p+1)\rceil+t+\frac{6^J-1}{5}\log_3 K .       \tag{2}
$$
Indeed the subspace of labels loses at most $\lceil\log_3(p+1)\rceil$ dimensions before taking the cosets, then $t$ more. The right side is $O(p^{46})$ since $L\le12p$, $m=O(p^2)$, $\log K=O(p^4)$ and $6<(12/11)^{21}$ gives $6^J\le6m^{21}$. This proves the weighted bound, using the [real estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) on the remaining coordinates. The threshold can be enlarged to absorb $s<4$.

The [checks](check_sparse_fourier.py) verify the signed sums, the integer inequalities and the Fourier comparison coefficient by coefficient on an example with exceptional weights. For arbitrary weights $p$ can be comparable with $n$. The current recovery needs more than $4p$ evaluations for each new function, which can already exceed the total number of marks. One way forward would be to use common poles across the entire collection instead of recovering the functions individually.
