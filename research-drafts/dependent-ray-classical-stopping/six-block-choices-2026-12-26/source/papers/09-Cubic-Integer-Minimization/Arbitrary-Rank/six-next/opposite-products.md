# When zero drift removes the extra products

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

26 December 2026

A quadratic relation among four cubic blocks can obstruct completion by separate translations. At a neutral stationary end there is a second relation. The minimum of the transverse quadratic must be the evaluation of a **rational linear form**. Applying this condition at a product and its inverse removes both extra coefficients, even when the original blocks have different rational translations.

## 1. A distance-four theorem

Use [*Effective Optimization at Algebraic Rays*, §7, the code and the block cubics](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/a287a95250421e1b79b304c22e329e15a4915141/research-drafts/algebraic-ray-optimization/coded_blocks.tex#L101-L169). Take distinct primes $\pi_j\ne 3$, columns $a_1,\ldots,a_r$ spanning $G=\mathbb F_3^s$ with $r\ge2$, and
\[
 m_i=\prod_j\pi_j^{(a_i)_j},\quad \theta_i=m_i^{-1/3},
 \qquad d=(1,\theta_1,\theta_1^2,\ldots,\theta_r,\theta_r^2).
\]
Exponents have representatives in $\{0,1,2\}$. The code consists of the ternary linear relations among the columns. Assume minimum distance at least four, allowing the zero code. Thus every three or fewer distinct columns are independent.

The signed column $+a_i$ denotes $y_i$, and $-a_i$ denotes $z_i$. Form all sums of two signed columns from distinct blocks. A **collision** at $h$ means that $h$ has at least two distinct unordered representations of this kind. The set $\mathcal H$ consists of the projective points $[h]=\{h,-h\}$ with a collision. A cap is a set of projective points with no three collinear.

**Theorem 1.** Suppose $\mathcal H$ is a cap. On the nonnegative orthant take
\[
 C=\sum_{i=1}^r \lambda_i N_{m_i}(x,y_i,z_i),\qquad
 N_m=x^3+my^3+m^2z^3-3mxyz,\qquad f=C+Q+L+c
\]
with arbitrary positive rational weights and arbitrary rational homogeneous quadratic, linear and constant terms. If $Q(d)=0$ and the coefficient of $q$ in $f(qd+e)$ has minimum zero on $e_x=0$, every cross-block coefficient of $Q$ vanishes. At such an end $f$ is a sum of the separately translated weighted blocks plus a constant.

Every bounded-below instance has effectively finite lattice sublevels. Exact minimization, strict thresholds and weak thresholds are decidable, also on rational subpolyhedra of the orthant and rational affine lattices of full rank. Fixed rational translates of $f$ are permitted. The condition on the columns and the cap test take polynomial work in the ternary matrix, independently of the field degree. For the cap test it suffices to use the collisions actually appearing with nonzero coefficient in $Q$, provided every such product has only two representations among the columns.

The [earlier automatic completion condition](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/a287a95250421e1b79b304c22e329e15a4915141/research-drafts/algebraic-ray-optimization/coded_blocks.tex#L187-L253) is minimum distance at least five. It concerns *every* $Q$ vanishing at $d$. A single four-term relation gives a counterexample to that stronger completion statement, as shown there. The new implication uses the next coefficient as well.

## 2. The two opposing equations

Put $K_h=\mathbb Q\prod_j\pi_j^{-h_j/3}$ for $h\in G$. The radical basis gives a direct sum of these rational lines in the field, with $K_hK_k=K_{h+k}$. The space of rational linear evaluations at $d$ is
\[
 V=\bigoplus_{h\in S} K_h,\qquad S=\{0,\pm a_i:1\le i\le r\}.
\]
Each signed pair sum lies outside $S$ by minimum distance. Distinct representations of a fixed $h$ use disjoint blocks. A shared signed column would force the other two terms equal, and a shared index with opposite sign would give a relation on at most three columns.

If there are three representations, write $h=p_i+q_i$ for $i=1,2,3$, using six signed columns. The three differences $p_1-p_2,p_2-p_3,p_3-p_1$ all have second representations $q_2-q_1,q_3-q_2,q_1-q_3$. They sum to zero and are projectively distinct by independence of the three $p_i$. They yield a collinear triple in $\mathcal H$. Hence the cap hypothesis ensures that every collision has exactly two representations.

Let $G_2$ be the sum of all cross-block terms of $Q$. Since $Q(d)=0$, the contributions of these terms at each fixed $h$ sum to zero, independently of the within-block part. Thus the only surviving terms come from collisions. Order the two representations of $h$, then order those of $-h$ by reversing signs in the same order. If the values of the two terms at $d$ are $u_h,-u_h$, then $u_h\in K_h$. This notation includes zero coefficients, and $u_{-h}$ is a separate variable. The other quadrics belong to the span of the block polars. Indeed reduce $y_i^2,x y_i,y_i z_i$ using the three polar relations
\[
 y_i^2-xz_i,\qquad m_i z_i^2-xy_i,\qquad x^2-m_i y_i z_i .
\]
The remaining $x^2,xz_i,z_i^2$ have independent evaluations. The polar relations are rational multiples of the block derivatives. Therefore rational triples $b_i=(b_{i0},b_{iy},b_{iz})$ give
\[
 f=\sum_i\lambda_i N_{m_i}((x,y_i,z_i)-b_i)+G_2+L'+c'. \tag{1}
\]
Here $L',c'$ are rational and the $b_{i0}$ can differ.

Set
\[
 P_i=\theta_i\partial_{y_i}G_2(d),\qquad
 R_i=\theta_i^2\partial_{z_i}G_2(d).
\]
At a fixed $h$ each of its four blocks contributes exactly one of $u_h,-u_h$ to precisely one of $P_i,R_i$. The sign is positive for the first representation and negative for the second. For $-h$ the sign at the same block is unchanged, with $P_i,R_i$ interchanged.

In $f(qd+e)$ put $e_x=0$ and use the new independent variables
\[
 v_i=(e_{y_i}-b_{iy})/\theta_i+b_{i0},\qquad
 w_i=(e_{z_i}-b_{iz})/\theta_i^2+b_{i0}.
\]
The coefficient of $q$ is
\[
 L'(d)+dG_{2,d}(b')+
 \sum_i\left[3\lambda_i(v_i^2-v_i w_i+w_i^2)
       +P_i v_i+R_i w_i-b_{i0}(P_i+R_i)\right],
\]
where $b'$ has first coordinate zero and the indicated $b_{iy},b_{iz}$ in the other slots. The first two terms lie in $V$. Completing the squares, zero minimum therefore implies
\[
 W=\sum_i\left[b_{i0}(P_i+R_i)+
   \frac{P_i^2+P_i R_i+R_i^2}{9\lambda_i}\right]\in V. \tag{2}
\]
The linear summand matters even when the clocks are rational.

For each fixed projective collision $[h]$ no two distinct other projective collisions can add with either choice of signs to $h$ or $-h$, by the cap condition. In characteristic three, the only contributing product in (2) at $-h$ therefore has both factors of degree $h$. Write $I$ for the four indices of its two representations and $\epsilon_i=\pm1$ for their signs. The two components of (2) at $-h,h$, respectively, force
\[
 A u_h^2+D u_{-h}=0,\qquad A u_{-h}^2+D u_h=0,
 \quad A=\sum_{i\in I}\frac1{9\lambda_i}>0,\quad
 D=\sum_{i\in I}\epsilon_i b_{i0}. \tag{3}
\]
Multiply the first by $u_h$ and the second by $u_{-h}$. Subtraction gives $u_h^3=u_{-h}^3$. The two numbers are real, so equality holds already before cubing. But $K_h\cap K_{-h}=0$, hence both vanish. This proves $G_2=0$. The same calculation proves the support-dependent assertion by retaining only the nonzero projective collisions throughout (2)–(3).

Now zero minimum implies $L'(d)=0$ in (1), so independence implies $L'=0$. This proves the structural conclusion.

## 3. Decision and scope

Test lattice feasibility and membership of $d$ in the recession cone first. This is the unique zero ray of $C$ on the orthant. Every nonzero rational wall opens strictly if it contains this ray as a recession direction. The sign and growth argument of [Corollary 4](unit-phase.md#6-thresholds-and-minima) applies unchanged with $r$ positively weighted blocks. A negative quadratic value or a negative transverse minimum at quadratic value zero gives unboundedness, a positive first nonzero coefficient gives effective finite sublevels, and only the neutral case requires (3). In the neutral case an upper bound on the value in (1) gives
\[
 (y_i-b_{iy},z_i-b_{iz})=(x-b_{i0})(\theta_i,\theta_i^2)
                             +O(x^{-1/2})
\]
on the late end. This follows either from the completed quadratic estimate or by using that its minimum occurs at $v_i=w_i=0$.

Use any two blocks. Their cubic fields are distinct by independence. After clearing the fixed denominators the trace-dual readings in either block have real embedding $Mx+O(1)$ for the same positive integer $M$ and complex conjugates of order $O(x^{-1/2})$. Their bounded nonzero norms give finitely many representatives times powers of one unit per field. The ratio of the two real numbers differs from one since a common value would lie in $\mathbb Q$ and have the same size at the small embeddings. It differs by $O(1/x)$. The [two-unit argument in §2 of the ray paper](https://github.com/eidetic-arithmetic/cubic-septic-rank-transition-and-algebraic-rays/blob/a287a95250421e1b79b304c22e329e15a4915141/research-drafts/algebraic-ray-optimization/blocks.tex#L157-L235) gives an effective upper bound by Matveev. Clearing denominators for a full-rank affine lattice only passes to a larger grid. Retain the original membership tests on enumeration. Taking a feasible incumbent completes the optimization argument.

This also permits a partial test when $\mathcal H$ has lines. An occupied $[h]$ with two representations must lie in a collinear triple of occupied points. In that triple a representation at each of the two other points must touch a common block for its product in (2) to occur. Hence one may repeatedly delete any doubly represented point without such a triple, recomputing the remaining list. If just two block indices lie outside all the remaining representations, those two already recover clocks. Indeed for each untouched index the gradient contributions $P_i,R_i$ vanish. Even if other indices remain, the transverse quadratic is a sum of separate positive definite forms after recentering, so at total minimum zero the two untouched pairs obey the displayed tube estimate. This supplies the same effective conclusion.

## 4. Overlapping four-term relations in arbitrary rank

Start with one nonzero column. At each step choose any old column $p$, take $a,b$ independent modulo the entire old span and adjoin
\[
                      a,\quad b,\quad p+a+b .
\]
With $m\ge1$ steps the code has length $3m+1$, rank of the column space $2m+1$, and minimum distance four. These are optimization families of recession rank $6m+3$ on the full orthant.

To check this, a relation involving a new column must use all three new columns, by projection modulo the old span. If it has weight at most four it then uses exactly the old column $p$, up to scaling the relation. Thus all four-term relations are precisely those made at individual steps. A collision is a partition of such a relation into two pairs. The three new projective sums have representatives $p+a,p+b,a+b$. Their images modulo the old span are nonzero and pairwise nonproportional. The three themselves are independent because the corresponding matrix in $p,a,b$ has determinant $-2$. This proves by induction that the collision set is a cap. The proof allows a single old column to be used at every step.

The cap condition also covers every distance-at-least-four input with at most five blocks. If the column rank is at most three then at most four columns are possible. Indeed in dimension three choose a basis, normalize any fourth column to $(1,1,1)$ by diagonal changes, and a fifth would need all entries nonzero and pairwise distinct, impossible over $\mathbb F_3$. Smaller ranks are immediate. For five columns the rank is therefore at least four, so there is at most one independent relation. A single relation of weight four yields the same three independent pair sums as one construction step.

The cap assumption can first fail with six blocks. With the four standard basis columns followed by $(1,1,1,0)$ and $(1,2,0,1)$ the collision set has six points on two collinear triples. Replacing the last column by $(1,1,0,1)$ gives seven collision points including one with three representations. The unqualified cancellation in (3) would discard products of different degrees in these cases. [The exact checks](check_collisions.py#L20-L84) enumerate both examples and 21 instances of the construction. The argument for arbitrary length is the induction above.
