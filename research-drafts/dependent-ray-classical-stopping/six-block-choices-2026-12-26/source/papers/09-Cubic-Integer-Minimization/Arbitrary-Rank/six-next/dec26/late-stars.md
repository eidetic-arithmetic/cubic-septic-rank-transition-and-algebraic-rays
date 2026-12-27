# Varying the edge scales on a fixed grid

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [The saturated construction](cartesian-obstruction.md#cancellation-for-arbitrary-edge-scales) · [Obstruction on the real tube](quadratic-tube.md) · [One objective across all grids](late-list.md) · [Exact checks](check_late_stars.py)

Now keep the grid fixed and vary the **objective**. In the saturated rectangle, even at the parameters for which all quadratic readings over fields of small degree fail, the choices of edge scales producing very large points satisfy simultaneous rational linear restrictions. At a given height band the entire input on the edges incident to one vertex can be erased and recovered from the others. In fact one can erase the edges incident to any fixed number of vertices. The equal division law then gives a quadratic equation for each remaining unknown scale.

## The count

Take the [equal division array](Equal-Division.tex#L69-L99) on $N$ vertices, $T=2N-1$ positions, with a fixed rational orthogonal frame of the sum-zero space. At each vertex the ordered edges in both orientations use the entire frame once. Use any matching and orientation having this property. The primes $\pi_i,\rho_k$ are distinct. No minor or genericity hypothesis on the frame is needed. Put
$$
    E_i=\pi_i^{-1/3},\quad F_k=\rho_k^{-1/3},\quad
    \theta_{ik}=E_iF_k,\quad g_{ij}=E_i/E_j .
$$
The ordered scales $\xi_{ij}$ can be any nonzero rationals. The translation $c_i$ of each row has sum zero and
$$
 c_i\cdot u_{ij}=c_j\cdot u_{ij}
    =-\frac19\|u_{ji}\|^2\frac{\pi_i}{\pi_j}
        \frac{\xi_{ji}^2}{\xi_{ij}} .                                \tag{1}
$$
Use the neutral objective
$$
 f_\xi=\sum_{i,k} N_{\pi_i\rho_k}(x-c_{ik},Y_{ik},Z_{ik})
      +\sum_{i\ne j,k}\xi_{ij}u_{ij,k}\pi_j\rho_k Y_{ik}Z_{jk},
 \qquad N_m(x,y,z)=x^3+my^3+m^2z^3-3mxyz .
$$

Let $b$ bound the numerator and denominator bit lengths of the individual scales. Let $B$ be at least $N^2 b$ and at least the total bits of the frame, primes and a common positive grid denominator $M$. Allow all points in the nonnegative orthant of $M^{-1}\mathbb Z^{1+2NT}$ with $f_\xi\le2^B$, regardless of further constraints.

**Theorem 1.** Fix an integer $a\ge1$, independent of $N$. Call a scale vector exceptional if some such point has $x\ge2^{C_a B}$. There are computable constants $C_a,C$ with the following properties, writing $h=\binom N2$ and $h_a=\binom{\max(0,N-a)}2$.

1. Prescribe both scales on all edges disjoint from any chosen set of at most $a$ vertices. There are at most $(2+N)^C$ exceptional completions, even with **both directions on every incident edge free**.
2. On every unordered edge fix just one of its scales, in either orientation. There are at most
   $$
                              (2+N)^C 2^{h_a}                         \tag{2}
   $$
   exceptional completions among all allowed rational values of the remaining scales.

The counts are simultaneous over any admissible polyhedra, translates in the stated grid and threshold choices. Outside the exceptional set every sublevel point has $O_a(B)$ bits per coordinate. For optimization enlarge $B$ to include the height of a feasible incumbent. As in [the incumbent proof](dependent-complexity.md#from-a-local-height-to-the-optimizer), a constant times the explicit input length suffices for the incumbent's value bits if the instance is feasible. For scales of comparable bit lengths the condition $B\ge N^2 b$ costs at most this order too.

For example, choose the remaining directed scales independently, each uniformly from **two** nonzero rational values. With $a=1$ the probability of any exception is at most $(2+N)^C 2^{-(N-1)}$. With $q\ge3$ distinct choices on each edge the bound is $(2+N)^C 2^{h_a}/q^h$. The choices may be arbitrarily close, with their precision counted in $b$. These statements do not put a height bound of $O(B)$ bits on a specified exceptional choice.

## The rational span in one band

For $R\ge 2^{C_a B}$ collect **all** tuples
$$
                  (\xi,c,x,Y,Z),\qquad R\le x\le R^{3/2}
$$
satisfying the conditions above, and take their rational linear span $W$. This step forgets the nonlinear equation (1) only temporarily. For $w\in W$, use the same letters for its components. At vertex $i$ call $j$ a neighbor of $w$ when $(\xi_{ij},\xi_{ji})\ne(0,0)$.

**Lemma 2.** If any vertex $i$ has at most $a$ neighbors in $w$, then
$$
 x=0,\qquad c_i=Y_i=Z_i=0,\qquad
                   \xi_{ij}=\xi_{ji}=0\quad(j\ne i).                 \tag{3}
$$
In particular, for each $i$ the entire row $(x,c_i,Y_i,Z_i)$ is a rational linear function on $W$ of the ordered scales incident to that vertex alone.

For the proof, the [real tube estimate](dependent-heights.md#the-real-estimate-and-the-arithmetic-projection) and [the displacement calculation](quadratic-tube.md#marking-the-radicals) give at a genuine tuple
$$
 \begin{aligned}
 Y_{ik}&=\theta_{ik}(x-c_{ik}-(2P_{ik}+V_{ik})/9)
                    +O(2^{O(B)}R^{-1/2}),\\
 Z_{ik}&=\theta_{ik}^2(x-c_{ik}-(P_{ik}+2V_{ik})/9)
                    +O(2^{O(B)}R^{-1/2}),\\
 P_i&=\sum_{j\ne i}\xi_{ij}g_{ij}u_{ij},\qquad
 V_i=\sum_{j\ne i}\xi_{ji}g_{ji}u_{ji}.
 \end{aligned}                                                     \tag{4}
$$
All terms on the right apart from the errors are linear in the listed components. The real constants follow directly from the individual coefficient bounds $2^{O(B)}$.

### Relations with short coefficients

Fix $i$ and a set of at most $a$ permitted neighbors. The subspace where the other incident scales vanish is generated by combinations of at most $2(N-1)+1$ genuine tuples with **integral coefficients of $O(B)$ bits**. Indeed, use as columns their incident scales outside the prescribed set. Choose independent columns and express each remaining column in this basis, including a zero column if present. Clear the relations by minors. Each column has $O(N)$ entries of $b$ bits, so clearing the denominators separately in each chosen column costs $O(Nb)$ bits and the determinant and column multipliers cost $O(N^2 b+N\log N)=O(B)$ bits. Lifting this generating family of kernel vectors back to the original tuples proves the assertion, including when all columns vanish.

For each such combination, all coordinates $Y,Z,x$ remain in the given grid and bounded by $2^{O(B)}R^{3/2}$. Equation (4) keeps its error bound. The rational coordinates of $c_i$ still have $O(B)$ bits. To check denominators, expand $c_i$ in the fixed orthogonal basis using (1) and division by the squared norm of each basis vector. The rational coefficients multiplying the scale ratios in these expansions have a common denominator of $O(B)$ bits for the fixed vertex. Indeed clear each frame column by the product of its entry denominators, and include its resulting squared integral norm, once to a fixed power. The sum of these bit costs is $O(B+N\log T)$ by the total frame length. The primes also cost $O(B)$ bits in a common denominator. The $O(N)$ scale ratios for this vertex across $O(N)$ tuples cost $O(N^2 b)$ bits altogether. The same bounds on magnitudes give the numerator estimate. This is why combining many tuples does not cost a factor $N$ in the threshold exponent.

### Exact equations after the cancellation

It suffices to prove (3) for each generating combination. At the chosen vertex all but at most $a$ neighbors have canceled. Keep any two different positions $k,l$. For these positions the four shifts on the right of (4) now belong to the field of $E_i,F_k,F_l$ and the at most $a$ remaining $E_j$. Its degree is at most $3^{a+3}$, and all those shifts have logarithmic height $O_a(B)$. Write $U$ for the four rational coordinates, $p$ for their directions and $v$ for the four shifts, including the factors $\theta$ or $\theta^2$.

Apply the [real-place theorem](../../transverse-rows/varying-places.md#the-sharp-cost-of-changing-the-places) to $M(x,U,1)$ with the six forms
$$
                   x,\quad 1,\quad U_j-p_jx-v_j\quad(1\le j\le4),
$$
where each $1$ denotes the last coordinate. Their product after scaling has absolute value at most $2^{O_a(B)}R^{-1/2}$, and the integer tuple has size at most $2^{O(B)}R^{3/2}$. As in [the subtraction argument](late-list.md#subtraction-before-the-arithmetic-estimate), tolerance $1/6$ forces a proper rational exception with a normal of $O_a(B)$ bits. The constant coordinate alone cannot vanish and $1,p_1,\ldots,p_4$ are rationally independent. Substitution therefore gives a nonzero coefficient of $x$ of absolute value at least $2^{-O_a(B)}$, and all other terms are at most $2^{O_a(B)}$. Hence $|x|\le2^{O_a(B)}$.

The four $U_j$ now have $O_a(B)$ bits by the grid bound. Each error in (4) is algebraic of bounded degree and logarithmic height $O_a(B)$. For $C_a$ sufficiently large, the error bound is strictly below the Liouville lower bound for a nonzero value. Thus all four equations are **exact**. Varying the two positions proves exactness throughout row $i$.

At position $k$ the right side for $Y_{ik}$ has a factor $F_k$ and everything else belongs to the field generated by row radicals. By independence of the column prime, rationality forces $Y_{ik}=0$. The same argument with $F_k^2$ gives $Z_{ik}=0$. Inside the first parenthesis the labels of $1,g_{ij},g_{ji}$ over all remaining $j$ are distinct. Hence $x=c_{ik}$ and $\xi_{ij}u_{ij,k}=\xi_{ji}u_{ji,k}=0$ for each $j$. The profiles are nonzero vectors. The sum of $c_{ik}$ over $k$ is zero, so $Tx=0$. This proves (3). The final assertion of the lemma follows by factoring the row map through the incident-scale projection, using the kernel inclusion. $\square$

## Erasing stars and solving the remaining squares

Any projection retaining the scales on the edges disjoint from a prescribed set $J$ of at most $a$ vertices is injective on $W$. For a vector in its kernel each vertex outside $J$ has at most $a$ neighbors. Lemma 2 kills all those incident scales. Each vertex inside $J$ now has at most $a-1$ neighbors and the lemma finishes the argument. In particular, no nonzero vector of $W$ can have its entire support on a graph from which all edges can be removed by peeling vertices of degree at most $a$. This proves the first count per band, including when $J$ contains all vertices.

For the second count, prescribe one scale $p_e$ on each edge $e$, leaving the reverse scale $q_e$ unknown. Slice $W$ by these prescriptions. On a nonempty slice, all coordinates are **affine linear functions** of the $q_e$ on edges disjoint from a set of $\min(a,N)$ vertices, by injectivity. Extend the functions off the affine image by linear algebra. In particular this holds for all the $c_i$. Now impose (1) on actual tuples. For each retained edge, use the orientation with $\xi_{ij}=p_e$ to obtain
$$
      q_e^2=-\frac{9 p_e\pi_j}{\|u_{ji}\|^2\pi_i}\,(c_i\cdot u_{ij}).
$$
The right side is affine linear in the $h_a$ retained unknowns. In the quotient by these equations every monomial is a combination of squarefree ones, since replacing a square reduces total degree strictly. The dimension is at most $2^{h_a}$, so there are at most this many distinct solutions even over an algebraic closure. Indeed evaluation on any finite set of distinct solutions is onto by interpolation. This proves (2) per band, without any estimates for the sizes of the affine map coefficients.

There are only $(2+N)^{O(1)}$ bands. For (4) at any **one** genuine tuple keep two positions in one row and use the [single-exponential estimate](../../complexity-next/arithmetic/sharp.md#1-the-estimate) exactly as in [the rank bound](signed-class-cost.md#applying-the-single-exponential-bound). The four shifts have logarithmic height $O(B)$ in a field of degree at most $3^{N+2}$. Clear the input denominators and radical denominators in the displayed sums to see this height bound, using each fixed prime to bounded power and the $O(N)$ incident scales in that row. The product is at most $2^{O(B)}x^{-1}$ on the six coordinates after clearing the grid. This gives $\log_2 x\le B\exp((2+N)^{O(1)})$, by solving on the resulting rational exception as before. Starting at log height $C_a B$ and multiplying it by $3/2$ proves the assertion, and the real estimate controls all coordinates below that height. This completes Theorem 1.

## Two extensions

**A growing set of vertices.** In Theorem 1 one may take $a$ all the way to $N-1$ on replacing the late threshold by
$$
                 \log_2 x\ \ge\ B\exp((2+a)^{C_3}) .                \tag{5}
$$
Use an absolute effective $C_3$. Indeed in the short relations the coefficient and denominator estimates are independent of $a$. In the six forms of Lemma 2 the coefficient heights are $O(B)$ by the same common denominator and conjugate bounds as for the last band. If $\log_2 R$ exceeds a sufficiently large multiple of $B$, the product is at most the inverse sixth root of the height of the scaled tuple. The single-exponential theorem now supplies a normal of bit length $B\exp((2+a)^{O(1)})$. The two Liouville comparisons cost factors of at most $3^{a+3}$ in logarithms, absorbed by increasing the exponent in (5). Nothing else in the proof changes. For $a\le(\log(2B))^\kappa$ with a sufficiently small absolute $\kappa>0$, the bit threshold in (5) is polynomial in $B$.

**Allowing arbitrary divisions and changing grids.** Retain the sum-zero condition, and prescribe only the sum of the two dot products in (1) to be twice its right side. This still gives neutrality by [the cancellation calculation](cartesian-obstruction.md#cancellation-for-arbitrary-edge-scales). Allow **any** such translations of individual rational bit lengths at most $B$ and any grid denominators at most $2^B$, varying even within one band. The same counts hold with $B$ replaced by $NB$ in the late threshold. In a generating combination use the product of the $O(N)$ grid denominators. Each coordinate of the combined $c_i$ likewise costs $O(NB)$ bits by adding its $O(N)$ rational values. The rest of Lemma 2 is unchanged. In the last square equation use $(c_i+c_j)\cdot u_{ij}/2$ instead of $c_i\cdot u_{ij}$. The last-band calculation still applies. Thus even allowing a different division for every attempted exceptional point cannot evade these counts at the polynomial bit threshold.

**Open case.** Linear recovery on $W$ might have very large coefficients. The square equations cut down the number of possible scale vectors, without ruling out a prescribed one. To force a uniform polynomial bound, it would suffice to bound the values of even one recovered first-coordinate functional on the actual vectors by $2^{\mathrm{poly}(B)}$. A short rational description of the *domain* of that functional alone gives no such bound.
