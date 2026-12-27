# A bit bound in the reciprocal rank density

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme.**

27 December 2026 · [Signed classes](signed-classes.md#the-height-theorem) · [Arithmetic bound](../../complexity-next/arithmetic/sharp.md#1-the-estimate)

Use the neutral blocks, explicit input length $L$ and formal quotient
$V$ of [Theorem 1 on signed classes](signed-classes.md#the-height-theorem).
Write $s$ for the actual ternary rank and $t=\dim V\ge s$.
Allow the ranks to vary freely.

**Theorem.** There is an absolute computable $C$ such that every
optimizer and every point in a supplied sublevel have at most
$$
             L\exp\!\big((2+\min(s,r/t))^C\big)
$$
bits per coordinate. Include a supplied threshold in $L$.
Inside the minimum one can add any $|B|/t_B$ where
$t_B=\dim(V/\langle e_i:i\notin B\rangle)\ge4$.

In particular there is an absolute effective $\kappa>0$ such that
polynomial optimizer bits hold whenever
$$
                  t\ge r/(\log(2L))^\kappa .
$$
This allows the fraction of independent columns to tend to zero even
if the only lower bound on $t$ comes from $s$. The same conclusion
holds when $s\le(\log(2L))^\kappa$. The estimate leaves a range of
intermediate ranks, including $s$ of order $\sqrt r$ for comparable
side lengths in a rectangle with many comparisons.

## Keeping track of the coefficients

First take $u=|B|/t_B$ with $t_B\ge4$, and use
$\delta=1/u$ in [Lemma 3](signed-classes.md#finding-the-classes).
One can take $K=O(u)$, $m=O(u^3\log(2u))$ and
$D=O(u^6\log^2(2u))$ by $1-z\le e^{-z}$.
Thus the two classes used for
[the four forms](signed-classes.md#four-small-linear-forms)
have $O(u)$ slots altogether, and the number of readings left by
Lemma 2 is $(2+u)^{O(1)}$. Their field has degree
$$
             d\le 3^{(2+u)^{O(1)}}
$$
since each reading adds at most two cube roots. The height argument
there gives absolute logarithmic heights at most
$(2+u)^{O(1)}L$ for the form coefficients by addition and
multiplication of this many algebraic numbers of height $O(L)$.
Clearing the selected grid denominators costs at most
$(2+u)^{O(1)}L$ bits as well.

Alternatively take $u=s$ and keep any two blocks. Use the four
individual slot equations, each as in the first display for
$D_{i,s}$ in the same proof, subtracting the actual shift.
The field has degree $3^s$. The four shift heights are $O(L)$.
Indeed at one fixed slot each neighbor slot can occur only once.
All cross-term contributions have a common integer denominator of
$O(L)$ bits making them algebraic integers, using the product of
the input coefficient denominators and fixed powers of the
numerators and denominators of all radicands. A fixed power clears
the factor from the selected slot even if repeated in many summands.
Reference terms use the same estimate as in the signed-classes proof.
At all embeddings the magnitudes of the sums are bounded by $2^{O(L)}$
by the triangle inequality. These bounds prove the stated heights.
This case also covers the choice $r/t$ up to an absolute factor
when $t<4$, since $s\le t$.

## Applying the single-exponential bound

In both constructions write $A$ for the resulting matrix of
$n=O(1+u)$ independent forms and $Z$ for the nonzero integral
tuple after clearing denominators. The product, tuple and coefficient
bounds above take the form
$$
       \prod_i |(AZ)_i|\le e^{b}x^{-1},\qquad
       \max(2,\|Z\|_\infty)\le e^{b}x,\qquad
       b=(2+u)^{O(1)}L,
$$
with coefficient heights at most $b$. The number $x\ge2$ is the
shared coordinate. We may assume $\log x>3b$. Apply
[Theorem 1 of the single-exponential estimate](../../complexity-next/arithmetic/sharp.md#1-the-estimate),
using the arithmetic of Alpöge, Anonymous and Claude, with
$\tau=1/2$. Its hypothesis holds since
$e^b x^{-1}\le(e^b x)^{-1/2}$. We obtain a nonzero integer
equation on $Z$ of coefficient bits at most
$$
             b\exp\!\big((n+2+\log(2d))^{O(1)}\big)
                         \le L\exp\!\big((2+u)^{O(1)}\big).
$$
Only the last coordinate of $Z$ represents a constant. By independence
of the directional entries the equation has nonzero slope on the ray.
Its slope has logarithmic height at most the last bound with an enlarged
absolute exponent, by addition and multiplication. The lower estimate
for its real magnitude costs a further factor $d$ in logarithms,
absorbed by the same enlargement. The terms from bounded displacements
and the constant have logarithms bounded in the same way. This bounds
$\log x$ and then every coordinate as claimed. Use the
[small feasible incumbent](dependent-complexity.md#from-a-local-height-to-the-optimizer)
for an optimizer without a supplied threshold. Choosing
$\kappa<1/(2C)$ suffices for the polynomial assertions.
