# No pair of readings over a polynomial-degree field

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [The linear projection method](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) · [Full projective systems](dense-projections.md#a-simultaneous-obstruction-for-all-choices-of-rows) · [Checks](check_cartesian.py)

## An obstruction already at distance four

For even $N\ge900$ let $T=2N-1$ and use the $r=NT$ blocks with columns
$$
                         e_i+f_k,\qquad 1\le i\le N,\quad 1\le k\le T ,
$$
in the ternary space with the indicated independent basis. Use distinct primes $\pi_i,\rho_k>3$ for the basis elements, all leading weights one, and the ordinary [neutral block conditions](active-rank.md#the-sharp-bound). Write $d,a$ for the direction and minimizing shift in the original coordinates.

**Theorem.** There are rational neutral cubics on these blocks having all the following properties.

* Every block has exactly $N-1$ neighbors. All columns are projectively distinct, the minimum distance is four and the ternary rank is $N+T-1$.
* For **every two independent rational rows** $R,R'$ in all $2r+1$ coordinates put
  $$
                 m=\frac{R'd}{Rd},\qquad b=R'a-mRa .
  $$
  Then
  $$
            [\mathbb Q(m,b):\mathbb Q]>3^{\lfloor\sqrt N/30\rfloor}.           \tag{1}
  $$
* The input can be chosen with polynomially many bits in $r$, including the full expanded objective.

In particular the field needed by any such projection has degree at least $3^{\Omega(r^{1/4})}$ and exceeds every polynomial in the size of these inputs eventually. The conclusion holds also for affine readings, since translation changes $b$ by a rational linear combination of $1,m$. It applies after parametrizing by any of the readings themselves. This is an obstruction to fixed-dimensional arithmetic estimates requiring a small **joint field of the normalized directions and offsets**. It gives no lower bound on the height of actual integer visits.

There are no three-term dependencies since cancellation on the $e$ side alone would require all three indices equal, and likewise on the $f$ side. Rectangles give four-term dependencies. The differences within each side together with one column span a space of dimension $N+T-1$. The rest of the proof constructs the coefficients and proves (1).

## Choosing the lists for the mixed terms

We need $T-1$ rational column vectors in $\mathbb Q^T$ satisfying

1. they form an orthogonal basis of the coordinate-sum-zero hyperplane,
2. every square minor of their $T$ by $T-1$ matrix is nonzero.

Here is one construction. Start with the orthogonal columns having $j$ ones, then $-j$, then zeros for $j=1,\ldots,T-1$. Rotate by an orthogonal transformation of determinant one fixing the all-ones vector. For any prescribed minor of size $l\le T-1$, its selected columns can be sent to orthogonal vectors whose span projects isomorphically on the selected $l$ coordinates. Indeed the full hyperplane projects onto these coordinates, and one can extend an orthonormal basis of a suitable $l$-space, changing a sign to adjust the determinant. Thus each minor is generically nonzero. For rationality, use the Cayley transform $(I-Z)(I+Z)^{-1}$ of a skew matrix killing the all-ones vector. The transform covers the rotations without eigenvalue $-1$, dense by the real rotation normal form. Take a rational linear parametrization of $Z$, for instance freely prescribing the entries above the diagonal in the first $T-1$ rows and columns and using row sums zero. The product of all numerator minors is a nonzero polynomial of degree $\exp(O(T))$ by determinants and the count of minors. A grid of integers up to one more than this degree contains a nonzero value. This gives polynomial bit sizes by minors.

Color the edges of the complete graph on the $N$ row indices properly using $N-1$ colors. For example label one vertex $\infty$ and the others by $\mathbb Z/(N-1)$. In color $c$ use $\{\infty,c\}$ and the pairs $\{c+t,c-t\}$ for $1\le t\le (N-2)/2$. Assign two separate columns of the orthogonal basis to each color, using one for each ordering of its edges, with the order distinguished by the usual comparison of the indices. Denote the column for the ordered edge $ij$ by $u_{ij}$. At each vertex the incoming and outgoing lists together use the entire basis exactly once.

We use repeatedly the following consequence over **any** field extending the rationals. A nonzero vector $v$ of length $T$ with at most $l\le T-1$ nonzero entries can satisfy
$$
                             u_{ij}\cdot v=0
$$
for at most $l-1$ distinct columns of this basis. Restrict to its support and use the corresponding square minor.

## Cancellation for arbitrary edge scales

Put $E_i=\pi_i^{-1/3}$, $F_k=\rho_k^{-1/3}$, $\theta_{ik}=E_iF_k$ and $g_{ij}=E_i/E_j$. Take independent parameters $\xi_{ij}\in\mathbb Q^\times$ for all **ordered** edges. Define
$$
 \begin{aligned}
 f={}&\sum_{i,k}N_{\pi_i\rho_k}(x-c_{ik},y_{ik},z_{ik})+G,\\
 G={}&\sum_{i\ne j,k}\xi_{ij}u_{ij,k}\pi_j\rho_k\,y_{ik}z_{jk}.
 \end{aligned}                                                    \tag{2}
$$
Each displayed mixed term is nonzero. At $d$ its value is $\xi_{ij}u_{ij,k}g_{ij}$, so $G(d)=0$. The two slot contributions of the [square completion](../opposite-products.md#2-the-two-opposing-equations) in block $ik$ are
$$
           P_{ik}=\sum_{j\ne i}\xi_{ij}u_{ij,k}g_{ij},\qquad
           V_{ik}=\sum_{j\ne i}\xi_{ji}u_{ji,k}g_{ji}.
$$
On summing $P_{ik}^2+P_{ik}V_{ik}+V_{ik}^2$ over $k$ only individual squares survive, by orthogonality. Each ordered edge contributes twice, once in each of its two rows. As $g_{ji}^2=(\pi_i/\pi_j)g_{ij}$, the coefficient of $g_{ij}$ in the full completed correction is
$$
       \xi_{ij}(c_i+c_j)\cdot u_{ij}
                 +\frac29\,\xi_{ji}^2\|u_{ji}\|^2\,\frac{\pi_i}{\pi_j}.
$$
Choose the dot products of $c_i$ and $c_j$ with $u_{ij}$ equally so that this vanishes. At each vertex we have assigned one dot product with each member of the basis. Take the unique solution of sum zero. This makes the correction identically zero, including its constant component. Thus (2) is neutral. In particular the shifts satisfy
$$
 \frac{a_{y_{ik}}}{\theta_{ik}}=-c_{ik}-(2P_{ik}+V_{ik})/9,\qquad
 \frac{a_{z_{ik}}}{\theta_{ik}^2}=-c_{ik}-(P_{ik}+2V_{ik})/9.      \tag{3}
$$
It matters in what follows that each $c_{ik}$ contributes only to its own directional label.

## What a field of small degree would allow

Use the field $\mathcal K$ generated by all $E_i,F_k$. Its basis is indexed by the ternary vectors, with one radical line for each label. For a ternary subspace $U$ let $\mathcal K_U$ be the sum of the radical lines labelled by $U$. For $m,b\in\mathcal K$ take $U$ to be the span of all their nonzero labels in this basis. Then
$$
                    [\mathbb Q(m,b):\mathbb Q]=3^{\dim U}.
$$
Indeed over the field with the cube roots of unity the joint stabilizer consists of the characters killing these labels, by independence of the radical basis. Adjoining the nonreal root of unity does not change a relative degree between the real fields used here.

Suppose $\dim U\le\lfloor\sqrt N/30\rfloor$. Take a basis of the span of the vectors in $U$ of Hamming weight at most six, chosen among these vectors. Mark all row and column indices in their supports. The total number of marked indices is at most
$$
                        B=6\lfloor\sqrt N/30\rfloor\le\sqrt N/5 .
$$
Any two labels of weight at most three in the same coset of $U$ therefore agree on all unmarked indices. Multiplication by $m$ preserves the subspaces belonging to the separate cosets of $U$. Consequently in a relation
$$
                   A'-m A=b
$$
with $A,A'$ sums of terms of weight at most three, we can compare separately each pattern on the unmarked indices. For every **nonzero** pattern the right side is zero. This follows by taking the whole union of cosets meeting the pattern in the supports of $A,A'$. In particular no restriction on the Hamming weights in the expansion of $m$ or $b$ has been assumed. If $m$ lies in the field generated by the $F$'s alone, the comparison can further keep the entire $e$ label fixed, and conversely for the $E$'s.

Write the coefficients of $R$ as $r_0,r_{ik},s_{ik}$ on the shared, first and second slots respectively, with primes on the entries of $R'$. The directional entries are independent, so $Rd\ne0$ and $m\notin\mathbb Q$. Set
$$
       \alpha_{ik}=\theta_{ik}(r'_{ik}-m r_{ik}),\qquad
       \beta_{ik}=\theta_{ik}^2(s'_{ik}-m s_{ik}).
$$
Each is nonzero whenever at least one of its two rational coefficients is nonzero. The labels entering (3) are all of weight at most three. In addition to the directional labels $\pm(e_i+f_k)$ they are
$$
                     -e_i-e_j+f_k,\qquad e_i+e_j-f_k .           \tag{4}
$$
Specifically $P_{ik}$ gives the first label of (4) when multiplied by $\theta_{ik}$ and the directional label $-e_j-f_k$ when multiplied by $\theta_{ik}^2$. The $V_{ik}$ terms give $e_j+f_k$ and the second label of (4), respectively.

We show that $R'd=mRd$ and $R'a-mRa=b$ require more independent **linear equations on the edge parameters** than there are rational entries needed to specify these equations. We only use parts of the shift comparison for which no $c_{ik}$ terms enter. The three cases handle all supports of the two rows.

### An unmarked row index is used

If a slot with unmarked $i$ is used in either row, compare the direction relation on that $e_i$ sign. After canceling the common $E_i$ or $E_i^2$, we see that $m$ belongs to the field generated by the $F$'s. Thus we may compare the direction relation at every exact $e$ label. Any unmarked column $k$ could then contribute only its own slot, forcing a rational ratio. So all occupied columns are marked. Also both shared entries are zero.

Let $h$ be the number of occupied row indices, counting both readings and both kinds of slots together. There are at most $4Bh$ rational entries to specify, including those determining $m$. For each occupied $i$ with a first slot used, choose any unmarked $j\ne i$. Compare the shift at the exact $e$ label $-e_i-e_j$. This label excludes all translations. The equation involves only $\xi_{ij},\xi_{ji}$, and up to the nonzero factor $-2g_{ij}/9$ the coefficient of $\xi_{ij}$ is
$$
                         \sum_k u_{ij,k}\alpha_{ik} .
$$
It can vanish for at most $B-1$ choices of $j$ by the minor property. If instead a second slot is used, use the label $e_i+e_j$ and the coefficient $\sum_k u_{ji,k}\beta_{ik}$ up to a nonzero factor. Each occupied $i$ therefore supplies at least $N-2B$ nonzero equations. Retain one equation per unordered edge. They are independent since the parameter pairs are disjoint. There are at least $h(N-2B)/2>4Bh$ of them.

### Only marked row indices but an unmarked column is used

Fix such a column $k$ and one of its used signs. Comparing that sign of $f_k$ in the direction relation shows that $m$ belongs to the field generated by the $E$'s and is determined by at most $2B$ rational entries in the chosen column and sign. For every unmarked row $j$, compare the shift at this exact $f$ label and at $-e_j$ on the unmarked row indices. Only $P_{ik}$ terms from the marked rows $i$ in that column and sign can contribute. If the chosen sign is positive, the equation has coefficients proportional to
$$
                     E_i u_{ij,k}\alpha_{ik}
$$
on the separate $\xi_{ij}$ after removing a common factor. For the other sign use $E_i u_{ij,k}\beta_{ik}$. At least one is nonzero since every list entry is nonzero. These equations use only the stated $2B$ entries and are independent as $j$ varies. Their number is at least $N-B>2B$.

### All used indices are marked

There are at most $4B^2+2$ rational entries, including the shared ones. At least one nonshared slot is used. For each unmarked row $j$, comparison on $-e_j$ and $e_j$ on the unmarked indices gives
$$
\begin{aligned}
 0&=\sum_i \xi_{ij} E_i\sum_k u_{ij,k}(2\alpha_{ik}+\beta_{ik}),\\
 0&=\sum_i \xi_{ji} E_i^{-1}\sum_k u_{ji,k}(\alpha_{ik}+2\beta_{ik}),
\end{aligned}
$$
where $i,k$ run over marked indices. Choose an occupied $i$. At least one of its two vectors inside the parentheses is nonzero, since the two-by-two coefficient matrix is invertible. In that comparison the coefficient from $i$ is nonzero for all but at most $B-1$ choices of $j$. Hence at least $N-2B>4B^2+2$ independent equations result.

## Exclusion with polynomial input size

The counts imply a simultaneous obstruction for rational choices of $\xi$, even though the rows and the field were not prescribed. Here are details addressing the field of coefficients and sizes. Treat the indicated rational entries of the rows in each case as free parameters over $\mathcal K$. Express $m$ using the indicated direction ratio. The nonzero denominator is a linear form in those entries. In the second case use only the fixed column and sign, ignoring all the other entries. Clearing that denominator gives the required linear equations on the $\xi$ with coefficients of degree at most two in the row parameters.

Take all discrete choices above, including supports, retained equations and one nonzero coefficient to pivot on in each retained equation. Each set of equations uses disjoint sets of edge parameters. Solve for one parameter per equation. This writes all possible bad tuples in a finite union of images of rational maps over $\mathcal K$, each with fewer parameters than the number $q=N(N-1)$ of entries in $\xi$. After taking the product of pivot coefficients as denominator, both it and the numerators have degree at most $2q+1$. Treating the free row coordinates over the larger field for these maps only enlarges the images.

As in [the monomial count for the full basis](dense-projections.md#small-rational-data), each image lies on a nonzero polynomial of degree $\exp(O(q\log q))$. Indeed for degree bound $L\ge q$ one compares at least $L^q/q!$ monomials with a dimension at most $((2q+2)L)^{q-1}$ after substitution and clearing. The number of choices is at most $\exp(N^{O(1)})$, even by enumerating all ternary subspaces by bases and all subsets of the available equations. Multiply these polynomials and the coordinate functions of $\xi$. A nonzero polynomial over $\mathcal K$ cannot vanish on an integer grid with side greater than its degree. This gives positive integral parameters with polynomial bit sizes avoiding **all** the bad readings.

Taking the first $N+T$ permitted primes, the dot-product formulas for the translations use polynomially many entries of polynomial bit size and sums, products and quotients of the stated lengths. Expanding (2) preserves polynomial bit size. This proves the theorem. The construction is effective via the finite polynomial calculations and grid tests, with no claim of polynomial running time.
