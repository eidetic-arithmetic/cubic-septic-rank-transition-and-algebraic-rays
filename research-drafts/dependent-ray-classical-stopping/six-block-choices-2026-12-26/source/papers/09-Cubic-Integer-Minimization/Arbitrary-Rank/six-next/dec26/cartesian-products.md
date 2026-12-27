# Short integer combinations and one recovered product

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026 · [Real and arithmetic estimates](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) · [Obstruction for every pair of readings](cartesian-obstruction.md#an-obstruction-already-at-distance-four) · [Exact checks](check_cartesian_products.py)

## The array theorem

Both sides of a rectangular array may grow. Keep sixteen rows, all of the same width $T\ge2$. Suppose that for $x\ge2$ the two arrays satisfy
$$
 \begin{aligned}
 Y_{ik}&=F_k(xE_i+A_{ik})+O(H^{O(1)}x^{-1/2}),\\
 Z_{ik}&=F_k^2(xE_i^2+B_{ik})+O(H^{O(1)}x^{-1/2}).
 \end{aligned}                                                     \tag{1}
$$
The hypotheses are as follows.

* $MY,MZ$ are integral and $H\ge\max(2,M,T)$ with $M$ a positive integer. The $E_i$ belong to a real number field of bounded degree, with logarithmic heights $O(\log H)$. Both $E=(E_i)$ and $E^{(2)}=(E_i^2)$ have rationally independent entries.
* $F_k=\rho_k^{-1/3}$ for positive rationals $\rho_k$ of height at most $H$, with $\rho_1/\rho_2$ a noncube.
* All rows of $A,B$ are real vectors of size $H^{O(1)}$ in a common real linear space $\mathcal H\subset\mathbb R^T$ containing the all-ones vector. Assume that
  $$
        h_1 h'_2+h_2 h'_1=\sum_k b_k h_k h'_k
                         \qquad(h,h'\in\mathcal H) .             \tag{2}
  $$
  The $b_k$ are rational of height $H^{O(1)}$ and the $b_k\rho_k$ have common denominator at most $H^{O(1)}$.

**Theorem 1.** Under these hypotheses $x\le H^C$, with a computable constant depending only on the fixed bounds in the hypotheses. No arithmetic information about the entries of $A,B$ is needed. In particular a common number field for the offsets can have arbitrary degree.

The hypothesis (2) means that the indicated product can be recovered by a linear combination of squares on $\mathcal H$, by polarization. It can be tested by linear algebra for a given rational basis, with polynomial bit sizes by minors. All common denominators can be counted in $H$. For instance, for an array of rational inputs of total bit size $L$ one can include the product of their denominators at logarithmic cost $O(L)$.

### Short combinations in a fixed number of rows

For either $p=E$ or $p=E^{(2)}$, once $x\ge H^{C_0}$ there are sixteen independent integral vectors $w$ satisfying
$$
                     \|w\|,\ x|w\cdot p|\le x^{1/15}.           \tag{3}
$$
Indeed take the lattice of $(w,xw\cdot p)$ in its real span, of covolume
$\sqrt{1+x^2\|p\|^2}\le H^{O(1)}x$. For $0<\|w\|\le x$ the [uniform product estimate (5)](dependent-heights.md#uniformity-of-the-lower-bound) gives
$$
       |w\cdot p|\,\|w\|^{15}\ge H^{-C_1}x^{-\epsilon},
                         \qquad \epsilon=1/1000 .
$$
Use the row $p$ first and then fifteen coordinate rows forming an invertible matrix with it. On every nonzero rational space $p$ is retained by independence. The remaining selected rows have evaluations bounded by $\|w\|$, and $\|w\|\ge1$. Thus the first Euclidean minimum is at least $H^{-C_2}x^{(1-\epsilon)/16}$, also for vectors with $\|w\|>x$. Minkowski's second theorem bounds the last minimum by
$H^{C_3}x^{(1+15\epsilon)/16}$. The exponent is strictly less than $1/15$, giving (3).

### A cubic norm after taking the product

Assume $x\ge H^{C_0}$, increasing $C_0$ as needed. Take a vector $w$ in (3) for $E$ and a vector $v$ for $E^{(2)}$, and put
$$
                 U_k=M\sum_i w_iY_{ik},\qquad V_k=M\sum_i v_i Z_{ik}.
$$
Choose $w,v$ so that $U_1 V_2\ne0$. Indeed the indicated columns of $Y,Z$ are nonzero by (1), the lower bounds for $|E_i|$ from bounded degree and height, and the bounds for $F_k$. Both lists in (3) span.

The vectors $(U_k/F_k)_k$ and $(V_k/F_k^2)_k$ have maximum norm at most $H^{O(1)}x^{1/15}$, and are within $H^{O(1)}x^{-1/2+1/15}$ of $\mathcal H$ by (1) and (3). Use (2) and put $\gamma=(\rho_1/\rho_2)^{1/3}$. We get
$$
  S=\rho_2\gamma U_1V_2+\rho_2\gamma^2 U_2V_1
          -\sum_k b_k\rho_k U_k V_k
              =O(H^{O(1)}x^{-1/2+2/15}).                         \tag{4}
$$
Here $S\ne0$ since $1,\gamma,\gamma^2$ are independent and the first coefficient is nonzero. An integer $D\le H^{O(1)}$ clears $S$ to an algebraic integer. Take the common denominator in the hypothesis times the denominator of $\rho_2$ and the square of the denominator of $\gamma^3$. Each conjugate of $DS$ is bounded by $H^{O(1)}x^{2/15}$. Thus
$$
                 1\le |N_{\mathbb Q(\gamma)/\mathbb Q}(DS)|
                       \le H^{O(1)}x^{-1/2+6/15}.
$$
This proves Theorem 1.

## Expanding neutral systems beyond every small field projection

**Theorem 2.** For even $N\ge900$ take $T=4N+2$ and $r=NT$. There are rational neutral cubics with leading weights one on ternary labels $e_i+f_k$ for $1\le i\le N,1\le k\le T$ with the following properties.

1. The rank is $N+T-1$, the minimum distance is four and each block has $N-1$ neighbors. The input has polynomial bit size in $r$.
2. For every two independent rational readings the normalized slope and offset together generate a field of degree greater than $3^{\lfloor\sqrt N/30\rfloor}$, as in [the original obstruction (1)](cartesian-obstruction.md#an-obstruction-already-at-distance-four).
3. All integral points in the orthant on a given sublevel have $O(L)$ bits per coordinate, for $L$ the total input bit length including the threshold and block data. This height conclusion holds for all choices of the nonzero edge scales in the construction below, without any genericity assumption.

In particular the [passage from sublevel points to optimization](dependent-complexity.md#from-a-local-height-to-the-optimizer) applies to these families. We prove the three assertions simultaneously.

### A rational space with every required minor nonzero

Write $h=2N-2$. We seek $h$ Euclidean orthogonal, sum-zero rational vectors of length $T$ with every square minor of their column matrix nonzero. Their span $\mathcal H_0$ together with the all-ones vector $u$ must satisfy (2). Use the quadratic form
$$
              q(z)=2z_1z_2-\sum_{k\in I_-}z_k^2+\sum_{k\in I_+}z_k^2
$$
where $I_-,I_+$ partition the remaining indices with respective sizes $2N+1,2N-1$. Its symmetric matrix $J$ is an involution and $q(u)=0$. Put $v=Ju$ and take the Euclidean orthogonal complement $W=\langle u,v\rangle^\perp$. This space of dimension $n=4N$ is stable under $J$, so $q$ restricts nondegenerately. For every totally isotropic $\mathcal H_0\subset W$, the space $\mathcal H=\langle u,\mathcal H_0\rangle$ is totally isotropic as well. This gives (2) with $b_1=b_2=0$ and $b_k=1,-1$ on $I_-,I_+$ respectively.

A rational totally isotropic $h$-plane in $W$ is obtained by pairing each index of $I_+$ with a different index of $I_-$. Use the sum of the two coordinate vectors in each pair, and span the differences of these sums from the first. We move this plane by isometries of $q$ on $W$.

For each prescribed set of $h$ coordinates, $W$ projects onto that space. Indeed the remaining positions include both signs of $v$, occurring $2N+1$ times each in $v$. Thus the two orthogonality equations can be solved there. Let $K$ be the kernel, of dimension $n-h>n/2$. Over an algebraic closure some totally isotropic $h$-plane misses $K$ except for zero. To see this, the variety of totally isotropic $h$-planes has dimension
$$
                          h(n-h)-h(h+1)/2.
$$
In a Grassmannian chart the differential of the restriction of $q$ surjects onto the symmetric forms on the plane, by nondegeneracy of $q$, giving this count. Containing a fixed isotropic line has codimension $n-h-1$, by the same formula for $(h-1,n-2)$ in the perpendicular quotient. The isotropic lines in $K$ have dimension at most $n-h-2$ as $K$ is too large to be totally isotropic. Incidence proves the assertion.

By Witt extension, an isometry of $W$ sends the initial plane to this one. We may require determinant one by reflecting in a nonisotropic vector perpendicular to the image if necessary, since $h<n/2$. By Cartan–Dieudonné such isometries are products of at most $n$ reflections, hence exactly $n$ after padding by equal pairs. Use $n$ independent vector parameters in $W$ for the reflections
$$
                    z\longmapsto z-2\frac{z^tJw}{q(w)}w.
$$
A small rational basis of $W$ comes from differences of coordinates within each sign of $v$. Each prescribed maximal minor of the moved basis is a nonzero rational function of these parameters by the preceding argument. The product of the cleared numerator minors and all denominators has degree $\exp(O(N))$, by the quadratic formula for each factor, the determinant sizes and the number of index sets. Some choice of integers from zero through that degree gives a nonzero value. The resulting rational plane has a basis of polynomial bit size by matrix multiplication with the common denominators. Orthogonalize it for the Euclidean metric by solving the projection systems with minors, still with polynomial bit size.

Finally use Euclidean isometries of this plane to make all smaller minors nonzero. For any $l\le h$ chosen coordinates the projection has rank $l$, by the maximal minors. Over the reals one can send any $l$ specified orthogonal basis vectors to an orthogonal basis of the perpendicular complement of the kernel, scaling to their given lengths. Extend the isometry and adjust a sign for determinant one. Thus the indicated minor can be made nonzero. Use the same product of reflections argument, now with $h$ Euclidean reflections within the plane, and the same degree and bit bounds. This constructs all the required columns.

### Putting the columns into the objective

Use the [proper coloring and orientation](cartesian-obstruction.md#choosing-the-lists-for-the-mixed-terms) on the $N$ row indices, assigning two of the $h$ columns to each color. At each vertex every column occurs exactly once among incoming and outgoing edges. Take distinct primes $\pi_i,\rho_k>3$, the radicals $E_i=\pi_i^{-1/3}, F_k=\rho_k^{-1/3}$, and the [objective (2) and parameters](cartesian-obstruction.md#cancellation-for-arbitrary-edge-scales) with the new width $T$. For the translations $c_i$ take the unique solution **in $\mathcal H_0$** of the prescribed $h$ dot products at vertex $i$. Such a solution exists by the orthogonal basis. The proof of neutrality there uses just these dot products, orthogonality and zero column sums, hence gives the same shifts (3) there.

In particular, dividing the first shift row by $F_k$ gives the entries
$$
                     E_i\big(-c_{ik}-(2P_{ik}+V_{ik})/9\big).
$$
Dividing the second by $F_k^2$ gives $E_i^2(-c_{ik}-(P_{ik}+2V_{ik})/9)$. Both rows belong to $\mathcal H_0$ over the reals since $P_i,V_i$ are linear combinations of the assigned columns. The [sublevel estimate (3)](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) gives (1) in the original slots. Any sixteen rows work, with field degree at most $3^{16}$ and independence for both lists by the radical basis. The coefficients $b_k\rho_k$ are integers. Use $H$ bounded by $2^{O(L)}$ from the actual objective and block data, since the shifts have the required real bounds directly from that estimate. Theorem 1 and the same real estimate for the other coordinates prove assertion 3.

The [comparison for every pair](cartesian-obstruction.md#what-a-field-of-small-degree-would-allow) still applies. In detail $B=6\lfloor\sqrt N/30\rfloor$ bounds the total marked indices, and a nonzero vector supported on at most $B$ positions annihilates at most $B-1$ distinct assigned columns by the minors, since $B\le h$. With an unmarked row occupied, $a$ occupied rows give at least $a(N-2B)/2$ disjoint equations against at most $4Ba$ entries. With only marked rows and an unmarked column, the comparison at that column gives at least $N-B$ equations against $2B$ entries. With every occupied index marked there are at least $N-2B$ equations against $4B^2+2$ entries. These are exactly the three comparisons there. The width enters only through the choice of supports, and the translations still enter only their own directional labels. The [polynomial exclusion and grid](cartesian-obstruction.md#exclusion-with-polynomial-input-size) therefore give positive integral edge scales with polynomial bit size excluding every small field pair. Using the first $N+T$ permitted primes and computing each translation in the given orthogonal basis preserves the bit bound. The distance and rank computation is unchanged, and all mixed terms are nonzero. This proves assertions 1 and 2.
