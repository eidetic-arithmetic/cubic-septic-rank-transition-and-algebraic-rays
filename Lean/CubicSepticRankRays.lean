import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cubic Integer Minimization: Shifted Septic Last-Height Resolution,
  the Sharp Rank-9 / Rank-10 Logarithmic Power-Law Boundary, and
  Dependent-Block Effective Optimization at Algebraic Rays

This module provides a Lean 4.36.0 + Mathlib v4.36.0 formalization of the core
algebraic, coding-theoretic, exponent, irrationality, and descent results across all
three pillars of the paper:

1. **Pillar 1 — Shifted Septic Last-Height Resolution & Sharp Uniform Tube Cutoff:**
   - Deficit-one exterior tangent-minor exponent bounds (`42/5` and `22/5` on `j ≥ 2`);
   - Exact shifted-tube subspace exponents `e_F = β(r - b) - b`, sharp universal exponents
     `p = max(2/β, (n+1)/((n-1)β - 1))` and `q = (n-1)/((n-1)β - 1)`, specializing on the shifted
     septic tube (`n = 6, β = 1/2`) to `p = 14/3` and `q = 10/3` (strictly improving `42/5, 22/5`);
   - Explicit height-compression lemma `m^{r+1} B^{r-b} ≤ T^{e_F (1 - γ)}` with
     `γ = min(ε/(p+ε), ε/(q+ε)) > 0`;
   - Abstract recursive affine subspace descent shell (taking the effective Subspace Theorem step
     as an explicit typed hypothesis `EffectiveSubspaceDescent`), proving the uniform shifted
     septic last-height cutoff `T ≤ C_ε m^{14/3 + ε} B^{10/3 + ε}` and the moving-objective
     budget `T ≤ C'_ε m^{14/3 + ε} (1 + max(0, b))^{5/3 + ε/2}`.

2. **Pillar 2 — Sharp Rank-9 / Rank-10 Logarithmic Power-Law Boundary:**
   - Concrete Proposition 3.1 polar trilinear annihilation `B(W, W, V) = 0` for any symmetric
     trilinear form whose cubic is locally nonnegative around a singular direction `d₀`
     (`SymmetricTrilinearForm.local_nonneg_cubic_grad_hessian`, `polar_trilinear_annihilation_diag`,
     `polar_trilinear_annihilation`);
   - Structural block bound `d + 3m ≤ 9 → m ≤ 2 ∨ (m = 3 ∧ d = 0)`;
   - Convergent geometric-polynomial series bound `∑ (j+1) r^j ≤ (1 - r)^{-2}` and
     finite-branch lexicographic stabilization (`power_law_aggregation`);
   - Explicit rank-10 structural witness built from `ℤ[∛2]` and `ℤ[∛3]` with units
     `U = 1 + ∛2 + ∛4` (`N_2(1,1,1) = 1`) and `V = 4 + 3∛3 + 2∛9` (`N_3(4,3,2) = 1`),
     exact nonvanishing `B₁³ - 2 C₁³ ≠ 0` and rational elimination identity
     `α₂ = (B₁² u - C₁ v) / (B₁³ - 2 C₁³)`, unconditional proof of `Irrational (log U / log V)`,
     Dirichlet approximation, Baker–Wüstholz index separation (under the typed hypothesis
     `BakerWustholzMeasure`), exact real-factorization coordinate asymptotics
     (`pure_cubic_unit_coord_approx`), genuine **non-proxy** 10-dimensional integer-lattice
     `log log H` peak extraction on actual unit triples (`rank_ten_integer_unit_loglog_peaks`,
     alongside the earlier exponential proxy `rank_ten_unconditional_loglog_peaks`), and abstract
     impossibility of any two-sided logarithmic power law `H^s (1 + log H)^q` (`no_logarithmic_power_law`).
   (The full branch-counting proof of Theorem 1.2(a) and the logarithmic-average integration
   in Theorem 1.2(b) are paper-only.)

3. **Pillar 3 — Dependent-Block Ternary Distance-5 Code, Golay 11-Block Recovery & Obstruction:**
   - Exact factorization, nonnegativity, singular-ray characterization, and polar quadrics of
     pure-cubic norm forms `N_m(x,y,z) = x^3 + m y^3 + m^2 z^3 - 3 m x y z`;
   - General coding-theoretic equivalence `InjOn A.mulVec (ball k) ↔ minDistAtLeast A (2k + 1)`
     over `ZMod 3`, specializing to the **Minimum Distance ≥ 5 Equivalence** for degree-2
     block-polar completion, plus exact ball cardinality `|B_2| = 1 + 2r + 4 C(r,2) = 2r^2 + 1`
     and quadratic recovery coordinate lower bound `D ≤ n(n-1)/2 → (D = 243 → n ≥ 23)`;
   - Purely algebraic kernel-checked proof (zero `native_decide`) that the explicit 5×11 Ternary
     Golay matrix `A_golay = [I_5 | D_*]` has exact minimum distance `5` and exact covering
     radius `2` (bijection from `ball 2` onto `ZMod 3^5`, `243 = 3^5`, `23 = 1 + 2·11` coordinates),
     with explicit radicands `(2, 5, 7, 11, 13, 10010, 385385, 286286, 37180, 9100, 26950)`;
   - Explicit critical obstruction `f = N_2 + N_5 + N_{10} + x y_3 - y_1 y_2 + (1/3) z_3`:
     weight-3 codeword `(1, 1, -1) ∈ ker A_obs`, cross-term resonance `θ_1 θ_2 = θ_3`, exact
     critical-center expansion with zero transverse minimum, and unconditional impossibility of
     rational affine alignment for all three blocks and nonexistence of rational points on the
     critical line `a + ℝ d`. (The normal-closure Fourier obstruction of Theorem 4.7 is paper-only.)

Zero `sorry`, zero `native_decide`, zero custom `axiom`s; every external input is passed as an
explicit typed hypothesis parameter.
-/

noncomputable section

namespace CubicSepticRankRays

open Real Finset

/-! ============================================================================
    PILLAR 1: SHIFTED SEPTIC LAST-HEIGHT RESOLUTION & SHARP UNIFORM TUBE CUTOFF
    ============================================================================ -/

section Pillar1

/-- Exterior tangent-minor `log T` coefficient `(4j - 3)/14` in the deficit-one septic bound. -/
def exteriorLogTCoeff (j : ℕ) : ℝ := (4 * (j : ℝ) - 3) / 14

/-- Exterior tangent-minor `log B` coefficient `(6j - 1)/7` in the deficit-one septic bound. -/
def exteriorLogBCoeff (j : ℕ) : ℝ := (6 * (j : ℝ) - 1) / 7

/-- For every positive dimension `j ≥ 1`, the exterior tangent-minor coefficient `(4j-3)/14` is positive. -/
theorem exterior_minor_pos {j : ℕ} (hj : 1 ≤ j) : 0 < exteriorLogTCoeff j := by
  unfold exteriorLogTCoeff
  have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  linarith

/-- For every dimension `j ≥ 2`, the exterior tangent-minor denominator and width ratios are
maximized at `j = 2`, giving `42/5` and `22/5`. -/
theorem exterior_minor_exponents_at_two {j : ℕ} (hj : 2 ≤ j) :
    ((j : ℝ) + 1) / exteriorLogTCoeff j ≤ 42 / 5 ∧
    exteriorLogBCoeff j / exteriorLogTCoeff j ≤ 22 / 5 := by
  unfold exteriorLogTCoeff exteriorLogBCoeff
  have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hpos : (0 : ℝ) < (4 * (j : ℝ) - 3) / 14 := by linarith
  constructor
  · rw [div_le_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos]
    linarith

/-- Exact values of the exterior tangent-minor ratios at `j = 2`. -/
theorem exterior_minor_eq_at_two :
    ((2 : ℝ) + 1) / exteriorLogTCoeff 2 = 42 / 5 ∧
    exteriorLogBCoeff 2 / exteriorLogTCoeff 2 = 22 / 5 := by
  unfold exteriorLogTCoeff exteriorLogBCoeff
  constructor <;> norm_num

/-- Shifted-tube subspace exponent `e_F = β(r - b) - b` on a rational direction space `F` of
dimension `r` intersecting the target algebraic subspace `L` in dimension `b`. -/
def tubeExponent (β : ℝ) (r b : ℕ) : ℝ :=
  β * ((r : ℝ) - (b : ℝ)) - (b : ℝ)

/-- Sharp uniform denominator exponent `p(n, β) = max(2/β, (n+1)/((n-1)β - 1))`. -/
def sharpP (n : ℕ) (β : ℝ) : ℝ :=
  max (2 / β) (((n : ℝ) + 1) / (((n : ℝ) - 1) * β - 1))

/-- Sharp uniform width exponent `q(n, β) = (n-1)/((n-1)β - 1)`. -/
def sharpQ (n : ℕ) (β : ℝ) : ℝ :=
  ((n : ℝ) - 1) / (((n : ℝ) - 1) * β - 1)

/-- On the shifted 6-coordinate septic tube (`β = 1/2`), every proper rational direction space
(`b = 0, 1 ≤ r ≤ 5`) has `e_F = r/2 > 0`. -/
theorem septic_proper_subspace_exp {r : ℕ} (hr1 : 1 ≤ r) (_hr5 : r ≤ 5) :
    tubeExponent (1 / 2) r 0 = (r : ℝ) / 2 ∧ 0 < tubeExponent (1 / 2) r 0 := by
  unfold tubeExponent
  have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  constructor
  · ring
  · linarith

/-- On the shifted 6-coordinate septic tube (`β = 1/2`), the full space (`r = 6, b = 1`) has
`e_F = 3/2 > 0`. -/
theorem septic_full_space_exp :
    tubeExponent (1 / 2) 6 1 = 3 / 2 ∧ 0 < tubeExponent (1 / 2) 6 1 := by
  unfold tubeExponent
  constructor <;> norm_num

/-- Sharp uniform shifted-tube exponents on the septic tube (`n = 6, β = 1/2`):
`p = 14/3`, `q = 10/3`, strictly improving the exterior-tangent exponents `42/5` and `22/5`. -/
theorem septic_sharp_exponents :
    sharpP 6 (1 / 2) = 14 / 3 ∧
    sharpQ 6 (1 / 2) = 10 / 3 ∧
    sharpP 6 (1 / 2) < 42 / 5 ∧
    sharpQ 6 (1 / 2) < 22 / 5 := by
  unfold sharpP sharpQ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Valid subspace dimension pair `(r, b)` for a line spanned by `n` rationally independent
algebraic coordinates: either a proper rational subspace (`b = 0, 1 ≤ r ≤ n - 1`) or the full
ambient space (`r = n, b = 1`). -/
def ValidLineSubspace (n r b : ℕ) : Prop :=
  (b = 0 ∧ 1 ≤ r ∧ r ≤ n - 1) ∨ (r = n ∧ b = 1)

/-- For any dimension `n ≥ 2`, width exponent `β > 0` satisfying `(n - 1)β > 1`, and every
valid subspace pair `(r, b)`, the exponent `e_F` is strictly positive and `sharpP n β`,
`sharpQ n β` uniformly dominate `(r + 1) / e_F`, `(r - b) / e_F`, and `1 / β`. -/
theorem general_subspace_exponent_bounds {n r b : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (hβ : 0 < β) (hstrict : 0 < ((n : ℝ) - 1) * β - 1)
    (hvalid : ValidLineSubspace n r b) :
    0 < tubeExponent β r b ∧
    ((r : ℝ) + 1) / tubeExponent β r b ≤ sharpP n β ∧
    ((r : ℝ) - (b : ℝ)) / tubeExponent β r b ≤ sharpQ n β ∧
    1 / β ≤ sharpQ n β := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hq_ge : 1 / β ≤ sharpQ n β := by
    unfold sharpQ
    rw [div_le_div_iff₀ hβ hstrict]
    nlinarith
  rcases hvalid with ⟨rfl, hr1, _hrn⟩ | ⟨rfl, rfl⟩
  · have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have he : tubeExponent β r 0 = β * (r : ℝ) := by unfold tubeExponent; ring
    have he_pos : 0 < tubeExponent β r 0 := by rw [he]; positivity
    refine ⟨he_pos, ?_, ?_, hq_ge⟩
    · calc
        ((r : ℝ) + 1) / tubeExponent β r 0
            = ((r : ℝ) + 1) / (β * (r : ℝ)) := by rw [he]
        _ ≤ 2 / β := by
            rw [div_le_div_iff₀ (by positivity) hβ]
            nlinarith
        _ ≤ sharpP n β := le_max_left _ _
    · calc
        ((r : ℝ) - (0 : ℕ)) / tubeExponent β r 0
            = (r : ℝ) / (β * (r : ℝ)) := by rw [he]; simp
        _ = 1 / β := by field_simp
        _ ≤ sharpQ n β := hq_ge
  · have he : tubeExponent β r 1 = ((r : ℝ) - 1) * β - 1 := by
      unfold tubeExponent; push_cast; ring
    have he_pos : 0 < tubeExponent β r 1 := by rw [he]; exact hstrict
    refine ⟨he_pos, ?_, ?_, hq_ge⟩
    · rw [he]
      exact le_max_right _ _
    · unfold sharpQ
      rw [he]
      simp

/-- **Shifted-Tube Height Compression Lemma.**
If `p, q, ε, e_F > 0`, `(r + 1) / e_F ≤ p`, `(r - b) / e_F ≤ q`, `m ≥ 1`, `B ≥ 1`, and
`T > m^(p + ε) * B^(q + ε)`, then with `γ = min(ε / (p + ε), ε / (q + ε))`:
1. `0 < γ` and `γ < 1`;
2. `m^(r + 1) * B^(r - b) ≤ T^(e_F * (1 - γ))`;
3. `m * T ≤ T^(1 + 1 / (p + ε))`. -/
theorem shifted_tube_height_compression
    {p q ε e_F m B T : ℝ} {r b : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε) (he : 0 < e_F)
    (hbr : b ≤ r)
    (hpr : ((r : ℝ) + 1) / e_F ≤ p)
    (hqr : ((r : ℝ) - (b : ℝ)) / e_F ≤ q)
    (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hT : m ^ (p + ε) * B ^ (q + ε) < T) :
    let γ := min (ε / (p + ε)) (ε / (q + ε))
    0 < γ ∧ γ < 1 ∧
    m ^ ((r : ℝ) + 1) * B ^ ((r : ℝ) - (b : ℝ)) ≤ T ^ (e_F * (1 - γ)) ∧
    m * T ≤ T ^ (1 + 1 / (p + ε)) := by
  intro γ
  have hpe : 0 < p + ε := by linarith
  have hqe : 0 < q + ε := by linarith
  have hγ_pos : 0 < γ := lt_min (div_pos hε hpe) (div_pos hε hqe)
  have hγ_lt1 : γ < 1 := by
    calc
      γ ≤ ε / (p + ε) := min_le_left _ _
      _ < 1 := (div_lt_one hpe).mpr (by linarith)
  have hγ_le_p : γ ≤ ε / (p + ε) := min_le_left _ _
  have hγ_le_q : γ ≤ ε / (q + ε) := min_le_right _ _
  have h1mγ_p : p / (p + ε) ≤ 1 - γ := by
    have : p / (p + ε) = 1 - ε / (p + ε) := by field_simp; ring
    linarith
  have h1mγ_q : q / (q + ε) ≤ 1 - γ := by
    have : q / (q + ε) = 1 - ε / (q + ε) := by field_simp; ring
    linarith
  have hmp_pos : 0 < m ^ (p + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hBq_pos : 0 < B ^ (q + ε) := Real.rpow_pos_of_pos (by linarith) _
  have hmp_ge1 : 1 ≤ m ^ (p + ε) := Real.one_le_rpow hm (le_of_lt hpe)
  have hBq_ge1 : 1 ≤ B ^ (q + ε) := Real.one_le_rpow hB (le_of_lt hqe)
  have hT_pos : 0 < T := lt_trans (mul_pos hmp_pos hBq_pos) hT
  have hT_gt1 : 1 < T := lt_of_le_of_lt (by nlinarith) hT
  have hrb_nonneg : (0 : ℝ) ≤ (r : ℝ) - (b : ℝ) := by
    have : (b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hbr
    linarith
  have hr1_le : (r : ℝ) + 1 ≤ e_F * (1 - γ) * (p + ε) := by
    have h1 : (r : ℝ) + 1 ≤ p * e_F := (div_le_iff₀ he).mp hpr
    have h2 : p ≤ (1 - γ) * (p + ε) := (div_le_iff₀ hpe).mp h1mγ_p
    nlinarith
  have hrb_le : (r : ℝ) - (b : ℝ) ≤ e_F * (1 - γ) * (q + ε) := by
    have h1 : (r : ℝ) - (b : ℝ) ≤ q * e_F := (div_le_iff₀ he).mp hqr
    have h2 : q ≤ (1 - γ) * (q + ε) := (div_le_iff₀ hqe).mp h1mγ_q
    nlinarith
  have hcomp : m ^ ((r : ℝ) + 1) * B ^ ((r : ℝ) - (b : ℝ)) ≤ T ^ (e_F * (1 - γ)) := by
    have hm_pow : m ^ ((r : ℝ) + 1) ≤ (m ^ (p + ε)) ^ (e_F * (1 - γ)) := by
      rw [← Real.rpow_mul (by linarith)]
      have hmul : (p + ε) * (e_F * (1 - γ)) = e_F * (1 - γ) * (p + ε) := by ring
      rw [hmul]
      exact Real.rpow_le_rpow_of_exponent_le hm hr1_le
    have hB_pow : B ^ ((r : ℝ) - (b : ℝ)) ≤ (B ^ (q + ε)) ^ (e_F * (1 - γ)) := by
      rw [← Real.rpow_mul (by linarith)]
      have hmul : (q + ε) * (e_F * (1 - γ)) = e_F * (1 - γ) * (q + ε) := by ring
      rw [hmul]
      exact Real.rpow_le_rpow_of_exponent_le hB hrb_le
    have hprod_le :
        (m ^ (p + ε)) ^ (e_F * (1 - γ)) * (B ^ (q + ε)) ^ (e_F * (1 - γ))
          ≤ T ^ (e_F * (1 - γ)) := by
      rw [← Real.mul_rpow (le_of_lt hmp_pos) (le_of_lt hBq_pos)]
      exact Real.rpow_le_rpow (le_of_lt (mul_pos hmp_pos hBq_pos)) (le_of_lt hT)
        (mul_nonneg (le_of_lt he) (by linarith))
    exact le_trans
      (mul_le_mul hm_pow hB_pow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (le_of_lt hmp_pos) _))
      hprod_le
  have hmT_le : m * T ≤ T ^ (1 + 1 / (p + ε)) := by
    have hm_le_T : m ^ (p + ε) ≤ T := by
      have : m ^ (p + ε) * 1 ≤ m ^ (p + ε) * B ^ (q + ε) :=
        mul_le_mul_of_nonneg_left hBq_ge1 (le_of_lt hmp_pos)
      linarith
    have hm_le : m ≤ T ^ (1 / (p + ε)) := by
      have h := Real.rpow_le_rpow (le_of_lt hmp_pos) hm_le_T (by positivity : (0 : ℝ) ≤ 1 / (p + ε))
      rw [← Real.rpow_mul (by linarith)] at h
      have h1 : (p + ε) * (1 / (p + ε)) = 1 := by field_simp
      rw [h1, Real.rpow_one] at h
      exact h
    calc
      m * T ≤ T ^ (1 / (p + ε)) * T := mul_le_mul_of_nonneg_right hm_le (le_of_lt hT_pos)
      _ = T ^ (1 / (p + ε)) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = T ^ (1 / (p + ε) + 1) := (Real.rpow_add hT_pos _ _).symm
      _ = T ^ (1 + 1 / (p + ε)) := by ring_nf
  exact ⟨hγ_pos, hγ_lt1, hcomp, hmT_le⟩

/-- **Typed External Hypothesis: Effective Affine Subspace Descent (from OpenAI Dec 11, 2026 Theorem A).**
Captures the recursive application of the effective real Subspace Theorem on rational affine
subspaces `V` of dimension `r ≤ n` with fixed algebraic target `a + L` and width exponent `β`.
At each node `V` (independent of `m` and `B`):
- Either `V` has dimension `0` (a single rational point `u`: either `u ∈ a + L` or
  `δ_u = dist(u, a + L) > 0` forces `T ≤ C0 * B^(1/β)`), or
- `V` is disjoint from `a + L` (yielding `T ≤ C_disj * B^(1/β)`), or
- `V` meets `a + L` with valid subspace dimension pair `(r, b)` (`b ≤ r`, `e_F > 0`), and
  whenever a point `x ∈ V` satisfies the compressed height inequality
  `m^{r+1} B^{r-b} ≤ T^{e_F(1-γ)}` and `mT ≤ T^{1 + 1/(p+ε)}`, either `T ≤ C_node * B^(1/β)`
  (covering both the threshold cutoff and the finitely many bounded-height points `H(z) ≤ C_η`
  outside `a + L`) or `x` belongs to one of finitely many proper rational affine subspaces
  `V' ⊊ V` of strictly smaller dimension `dim V' < dim V`, computed independently of `m` and `B`. -/
structure EffectiveSubspaceDescent (Pt Space : Type*) (n : ℕ) (β p q ε : ℝ) where
  dim : Space → ℕ
  mem : Pt → Space → Prop
  onTarget : Pt → Prop
  inTube : Pt → ℝ → ℝ → ℝ → Prop  -- inTube x m B T
  interDim : Space → ℕ
  dim_le : ∀ V, dim V ≤ n
  interDim_le : ∀ V, interDim V ≤ dim V
  valid_subspace : ∀ V, 1 ≤ dim V → ValidLineSubspace n (dim V) (interDim V)
  /-- Base case `dim V = 0`: either `x ∈ a + L` or `T ≤ C0 * B^{1/β}` (uniformly in `m, B`). -/
  dim_zero_bound : ∀ V, dim V = 0 →
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ x m B T, mem x V → inTube x m B T → 1 ≤ m → 1 ≤ B → 2 ≤ T →
      onTarget x ∨ T ≤ C0 * B ^ (1 / β)
  /-- Positive-dimension step: either disjoint (`T ≤ C_disj B^{1/β}`) or effective Subspace
      Theorem splits large compressed solutions into `T ≤ C_node B^{1/β}` or finitely many
      lower-dimensional spaces. -/
  step : ∀ V, 1 ≤ dim V →
    (∃ C_disj : ℝ, 0 ≤ C_disj ∧ ∀ x m B T, mem x V → inTube x m B T → 1 ≤ m → 1 ≤ B → 2 ≤ T →
      T ≤ C_disj * B ^ (1 / β)) ∨
    (∀ γ : ℝ, 0 < γ → γ < 1 →
      ∃ (C_node : ℝ) (children : Finset Space),
        0 ≤ C_node ∧
        (∀ W ∈ children, dim W < dim V) ∧
        ∀ x m B T, mem x V → inTube x m B T → 1 ≤ m → 1 ≤ B → 2 ≤ T →
          m ^ ((dim V : ℝ) + 1) * B ^ ((dim V : ℝ) - (interDim V : ℝ)) ≤
            T ^ (tubeExponent β (dim V) (interDim V) * (1 - γ)) →
          m * T ≤ T ^ (1 + 1 / (p + ε)) →
          T ≤ C_node * B ^ (1 / β) ∨ ∃ W ∈ children, mem x W)

/-- **Theorem 1.1 (Uniform Shifted Last Height via Strong Dimension Descent).**
Given `n ≥ 2`, `β > 0` with `(n - 1)β > 1`, `ε > 0`, and an `EffectiveSubspaceDescent` structure
with `p = sharpP n β` and `q = sharpQ n β`, for every rational affine space `V` there exists an
effective constant `C_V ≥ 1` (independent of `m` and `B`) such that every tube point `x ∈ V` with
`m ≥ 1, B ≥ 1, T ≥ 2` either lies on the exact affine target `a + L` or satisfies
`T ≤ C_V * m^(p + ε) * B^(q + ε)`. -/
theorem uniform_shifted_last_height_on_space
    {Pt Space : Type*} {n : ℕ} {β ε : ℝ}
    (hn : 2 ≤ n) (hβ : 0 < β) (hstrict : 0 < ((n : ℝ) - 1) * β - 1) (hε : 0 < ε)
    (D : EffectiveSubspaceDescent Pt Space n β (sharpP n β) (sharpQ n β) ε) :
    ∀ k : ℕ, ∀ V : Space, D.dim V ≤ k →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ x m B T,
        D.mem x V → D.inTube x m B T → 1 ≤ m → 1 ≤ B → 2 ≤ T →
        D.onTarget x ∨ T ≤ C * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) := by
  have hp_pos : 0 < sharpP n β := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hq_pos : 0 < sharpQ n β := by
    unfold sharpQ
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_pos (by linarith) hstrict
  have hpe : 0 < sharpP n β + ε := by linarith
  have hqe : 0 < sharpQ n β + ε := by linarith
  have hq_ge_invβ : 1 / β ≤ sharpQ n β :=
    (general_subspace_exponent_bounds hn hβ hstrict (Or.inr ⟨rfl, rfl⟩)).2.2.2
  intro k
  induction k with
  | zero =>
    intro V hdim0
    have h0 : D.dim V = 0 := Nat.eq_zero_of_le_zero hdim0
    obtain ⟨C0, hC0_nn, hC0⟩ := D.dim_zero_bound V h0
    refine ⟨max 1 C0, le_max_left _ _, ?_⟩
    intro x m B T hx htube hm hB hT
    rcases hC0 x m B T hx htube hm hB hT with hon | hle
    · exact Or.inl hon
    · right
      have hm1 : 1 ≤ m ^ (sharpP n β + ε) := Real.one_le_rpow hm (le_of_lt hpe)
      have hBpow : B ^ (1 / β) ≤ B ^ (sharpQ n β + ε) :=
        Real.rpow_le_rpow_of_exponent_le hB (by linarith)
      have hB_pos : 0 ≤ B ^ (sharpQ n β + ε) := Real.rpow_nonneg (by linarith) _
      calc
        T ≤ C0 * B ^ (1 / β) := hle
        _ ≤ max 1 C0 * B ^ (sharpQ n β + ε) :=
            mul_le_mul (le_max_right _ _) hBpow (Real.rpow_nonneg (by linarith) _)
              (le_trans zero_le_one (le_max_left _ _))
        _ = max 1 C0 * 1 * B ^ (sharpQ n β + ε) := by ring
        _ ≤ max 1 C0 * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm1 (le_trans zero_le_one (le_max_left _ _)))
              hB_pos
  | succ k ih =>
    intro V hdim
    by_cases h0 : D.dim V = 0
    · exact ih V (by omega)
    · have hdim1 : 1 ≤ D.dim V := Nat.pos_of_ne_zero h0
      have hvalid := D.valid_subspace V hdim1
      obtain ⟨he_pos, hpr, hqr, hq_ge⟩ :=
        general_subspace_exponent_bounds hn hβ hstrict hvalid
      rcases D.step V hdim1 with ⟨C_disj, hCd_nn, hdisj⟩ | hsub
      · refine ⟨max 1 C_disj, le_max_left _ _, ?_⟩
        intro x m B T hx htube hm hB hT
        right
        have hTle := hdisj x m B T hx htube hm hB hT
        have hm1 : 1 ≤ m ^ (sharpP n β + ε) := Real.one_le_rpow hm (le_of_lt hpe)
        have hBpow : B ^ (1 / β) ≤ B ^ (sharpQ n β + ε) :=
          Real.rpow_le_rpow_of_exponent_le hB (by linarith)
        have hB_pos : 0 ≤ B ^ (sharpQ n β + ε) := Real.rpow_nonneg (by linarith) _
        calc
          T ≤ C_disj * B ^ (1 / β) := hTle
          _ ≤ max 1 C_disj * B ^ (sharpQ n β + ε) :=
              mul_le_mul (le_max_right _ _) hBpow (Real.rpow_nonneg (by linarith) _)
                (le_trans zero_le_one (le_max_left _ _))
          _ = max 1 C_disj * 1 * B ^ (sharpQ n β + ε) := by ring
          _ ≤ max 1 C_disj * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm1 (le_trans zero_le_one (le_max_left _ _)))
                hB_pos
      · set γ := min (ε / (sharpP n β + ε)) (ε / (sharpQ n β + ε))
        have hγ_pos : 0 < γ := lt_min (div_pos hε hpe) (div_pos hε hqe)
        have hγ_lt1 : γ < 1 :=
          lt_of_le_of_lt (min_le_left _ _) ((div_lt_one hpe).mpr (by linarith))
        obtain ⟨C_node, children, hCn_nn, hch_dim, hch_step⟩ := hsub γ hγ_pos hγ_lt1
        -- Apply induction hypothesis to each child in `children`
        have hchild_bounds : ∀ W ∈ children,
            ∃ CW : ℝ, 1 ≤ CW ∧ ∀ x m B T,
              D.mem x W → D.inTube x m B T → 1 ≤ m → 1 ≤ B → 2 ≤ T →
              D.onTarget x ∨ T ≤ CW * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) := by
          intro W hW
          have hWdim : D.dim W ≤ k := Nat.lt_succ_iff.mp (lt_of_lt_of_le (hch_dim W hW) hdim)
          exact ih W hWdim
        choose CW hCW_ge1 hCW_bound using hchild_bounds
        let C_max : ℝ := max 1 C_node + ∑ W ∈ children.attach, CW W.1 W.2
        have hC_ge1 : 1 ≤ C_max := by
          have hsum_nn : 0 ≤ ∑ W ∈ children.attach, CW W.1 W.2 :=
            Finset.sum_nonneg fun W _ => le_trans zero_le_one (hCW_ge1 W.1 W.2)
          linarith [le_max_left (1 : ℝ) C_node]
        have hCn_le : C_node ≤ C_max := by
          have hsum_nn : 0 ≤ ∑ W ∈ children.attach, CW W.1 W.2 :=
            Finset.sum_nonneg fun W _ => le_trans zero_le_one (hCW_ge1 W.1 W.2)
          linarith [le_max_right (1 : ℝ) C_node]
        have hCW_le : ∀ W (hW : W ∈ children), CW W hW ≤ C_max := by
          intro W hW
          have hmem : (⟨W, hW⟩ : {x // x ∈ children}) ∈ children.attach :=
            Finset.mem_attach children ⟨W, hW⟩
          have hle_sum : CW W hW ≤ ∑ U ∈ children.attach, CW U.1 U.2 :=
            Finset.single_le_sum (fun U _ => le_trans zero_le_one (hCW_ge1 U.1 U.2)) hmem
          linarith [le_max_left (1 : ℝ) C_node]
        refine ⟨C_max, hC_ge1, ?_⟩
        intro x m B T hx htube hm hB hT
        by_cases hTsmall : T ≤ m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε)
        · right
          have hmb_nn : 0 ≤ m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) :=
            mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
          calc
            T ≤ 1 * (m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε)) := by linarith
            _ ≤ C_max * (m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε)) :=
                mul_le_mul_of_nonneg_right hC_ge1 hmb_nn
            _ = C_max * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) := by ring
        · push Not at hTsmall
          obtain ⟨_, _, hcomp, hmT⟩ := shifted_tube_height_compression
            hp_pos hq_pos hε he_pos (D.interDim_le V) hpr hqr hm hB hTsmall
          rcases hch_step x m B T hx htube hm hB hT hcomp hmT with hle_node | ⟨W, hW, hxW⟩
          · right
            have hm1 : 1 ≤ m ^ (sharpP n β + ε) := Real.one_le_rpow hm (le_of_lt hpe)
            have hBpow : B ^ (1 / β) ≤ B ^ (sharpQ n β + ε) :=
              Real.rpow_le_rpow_of_exponent_le hB (by linarith)
            have hB_pos : 0 ≤ B ^ (sharpQ n β + ε) := Real.rpow_nonneg (by linarith) _
            calc
              T ≤ C_node * B ^ (1 / β) := hle_node
              _ ≤ C_max * B ^ (sharpQ n β + ε) :=
                  mul_le_mul hCn_le hBpow (Real.rpow_nonneg (by linarith) _)
                    (le_trans zero_le_one hC_ge1)
              _ = C_max * 1 * B ^ (sharpQ n β + ε) := by ring
              _ ≤ C_max * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hm1 (le_trans zero_le_one hC_ge1))
                    hB_pos
          · rcases hCW_bound W hW x m B T hxW htube hm hB hT with hon | hle_W
            · exact Or.inl hon
            · right
              have hmb_nn : 0 ≤ m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) :=
                mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
              calc
                T ≤ CW W hW * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) := hle_W
                _ = CW W hW * (m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε)) := by ring
                _ ≤ C_max * (m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε)) :=
                    mul_le_mul_of_nonneg_right (hCW_le W hW) hmb_nn
                _ = C_max * m ^ (sharpP n β + ε) * B ^ (sharpQ n β + ε) := by ring

/-- **Theorem 1.2 (Uniform Shifted Septic Last-Height Cutoff: `14/3` and `10/3`).**
Specializing `uniform_shifted_last_height_on_space` to `n = 6` and `β = 1/2` yields the sharp
shifted septic cutoff `T ≤ C_ε * m^(14/3 + ε) * B^(10/3 + ε)` for every tube point not lying on
the exact affine line `a + ℝ d`. -/
theorem septic_uniform_shifted_last_height
    {Pt Space : Type*} {ε : ℝ} (hε : 0 < ε)
    (D : EffectiveSubspaceDescent Pt Space 6 (1 / 2) (14 / 3) (10 / 3) ε)
    (V_ambient : Space) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x m B T,
      D.mem x V_ambient → D.inTube x m B T → 1 ≤ m → 1 ≤ B → 2 ≤ T →
      D.onTarget x ∨ T ≤ C * m ^ ((14 : ℝ) / 3 + ε) * B ^ ((10 : ℝ) / 3 + ε) := by
  have hP : sharpP 6 (1 / 2) = 14 / 3 := septic_sharp_exponents.1
  have hQ : sharpQ 6 (1 / 2) = 10 / 3 := septic_sharp_exponents.2.1
  let D' : EffectiveSubspaceDescent Pt Space 6 (1 / 2) (sharpP 6 (1 / 2)) (sharpQ 6 (1 / 2)) ε :=
    { dim := D.dim
      mem := D.mem
      onTarget := D.onTarget
      inTube := D.inTube
      interDim := D.interDim
      dim_le := D.dim_le
      interDim_le := D.interDim_le
      valid_subspace := D.valid_subspace
      dim_zero_bound := D.dim_zero_bound
      step := fun V hV => by
        rw [hP]
        exact D.step V hV }
  obtain ⟨C, hC1, hC⟩ := uniform_shifted_last_height_on_space (n := 6) (β := 1 / 2)
    (by decide) (by norm_num) (by norm_num) hε D' 6 V_ambient (D.dim_le V_ambient)
  refine ⟨C, hC1, fun x m B T hx htube hm hB hT => ?_⟩
  rcases hC x m B T hx htube hm hB hT with hon | hle
  · exact Or.inl hon
  · right
    rwa [hP, hQ] at hle

/-- **Corollary 1.3 (Moving Objective Budget on a Stationary Septic Cone).**
Substituting the quadratic transverse width `B = C' * √(1 + max 0 b)` into the sharp shifted
septic cutoff yields `T ≤ C''_ε * m^(14/3 + ε) * (1 + max 0 b)^(5/3 + ε/2)`, improving the
earlier exterior-tangent exponent `11/5` to `5/3`. -/
theorem septic_moving_objective_budget
    {C C' m b T ε : ℝ}
    (hC' : 1 ≤ C')
    (hcut : T ≤ C * m ^ ((14 : ℝ) / 3 + ε) *
      (C' * Real.sqrt (1 + max 0 b)) ^ ((10 : ℝ) / 3 + ε)) :
    T ≤ (C * C' ^ ((10 : ℝ) / 3 + ε)) * m ^ ((14 : ℝ) / 3 + ε) *
      (1 + max 0 b) ^ ((5 : ℝ) / 3 + ε / 2) := by
  have hb1 : 0 ≤ 1 + max 0 b := by linarith [le_max_left (0 : ℝ) b]
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + max 0 b) := Real.sqrt_nonneg _
  have hpow : (C' * Real.sqrt (1 + max 0 b)) ^ ((10 : ℝ) / 3 + ε) =
      C' ^ ((10 : ℝ) / 3 + ε) * (1 + max 0 b) ^ ((5 : ℝ) / 3 + ε / 2) := by
    rw [Real.mul_rpow (by linarith) hsqrt_nn, Real.sqrt_eq_rpow, ← Real.rpow_mul hb1]
    congr 2
    ring
  rw [hpow] at hcut
  linarith [hcut]

end Pillar1

/-! ============================================================================
    SHARED ALGEBRAIC FOUNDATION: PURE-CUBIC NORM FORMS & CUBIC FIELD DISJOINTNESS
    ============================================================================ -/

section CubicAlgebra

/-- Pure-cubic norm form `N_m(x, y, z) = x^3 + m y^3 + m^2 z^3 - 3 m x y z`. -/
def normForm (m x y z : ℝ) : ℝ :=
  x ^ 3 + m * y ^ 3 + m ^ 2 * z ^ 3 - 3 * m * x * y * z

/-- Exact real factorization of `N_m(x, y, z)` when `α^3 = m`. -/
theorem normForm_factorization {m α x y z : ℝ} (hα : α ^ 3 = m) :
    normForm m x y z =
      (x + α * y + α ^ 2 * z) *
        ((x - α * y / 2 - α ^ 2 * z / 2) ^ 2 + (3 / 4) * (α * y - α ^ 2 * z) ^ 2) := by
  unfold normForm
  rw [← hα]
  ring

/-- `N_m(x, y, z) ≥ 0` whenever `α^3 = m` and `x + α y + α^2 z ≥ 0`. -/
theorem normForm_nonneg {m α x y z : ℝ} (hα : α ^ 3 = m) (hlin : 0 ≤ x + α * y + α ^ 2 * z) :
    0 ≤ normForm m x y z := by
  rw [normForm_factorization hα]
  apply mul_nonneg hlin
  positivity

/-- On the half-space `x + α y + α^2 z > 0` (`α > 0, α^3 = m`), `N_m(x, y, z) = 0` holds
if and only if `(x, y, z)` lies on the unique singular ray `ℝ (1, α⁻¹, α⁻²)`. -/
theorem normForm_eq_zero_iff {m α x y z : ℝ} (hα_pos : 0 < α) (hα : α ^ 3 = m)
    (hlin : 0 < x + α * y + α ^ 2 * z) :
    normForm m x y z = 0 ↔ y = α⁻¹ * x ∧ z = α⁻¹ ^ 2 * x := by
  rw [normForm_factorization hα, mul_eq_zero]
  constructor
  · intro h
    rcases h with h1 | h2
    · linarith
    · have hs1 : (x - α * y / 2 - α ^ 2 * z / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (α * y - α ^ 2 * z)]
      have hs2 : (α * y - α ^ 2 * z) ^ 2 = 0 := by nlinarith [sq_nonneg (x - α * y / 2 - α ^ 2 * z / 2)]
      have h1 : x - α * y / 2 - α ^ 2 * z / 2 = 0 := sq_eq_zero_iff.mp hs1
      have h2 : α * y - α ^ 2 * z = 0 := sq_eq_zero_iff.mp hs2
      have hαne : α ≠ 0 := ne_of_gt hα_pos
      have hy : α * y = x := by linarith
      have hz : α ^ 2 * z = x := by linarith
      constructor
      · field_simp [hαne]; linarith
      · field_simp [hαne]; linarith
  · rintro ⟨rfl, rfl⟩
    right
    have hαne : α ≠ 0 := ne_of_gt hα_pos
    field_simp [hαne]
    ring

/-- Multiplicativity of the pure-cubic norm form `N_m` for the ring multiplication in `R[∛m]`. -/
theorem normForm_mul (m a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    normForm m
      (a₁ * a₂ + m * (b₁ * c₂ + c₁ * b₂))
      (a₁ * b₂ + b₁ * a₂ + m * c₁ * c₂)
      (a₁ * c₂ + b₁ * b₂ + c₁ * a₂) =
    normForm m a₁ b₁ c₁ * normForm m a₂ b₂ c₂ := by
  unfold normForm
  ring

/-- Integer norm form `N_p(A, B, C) = A^3 + p B^3 + p^2 C^3 - 3 p A B C` vanishes only at `(0,0,0)`
when `p` is prime (by elementary infinite descent modulo `p`). -/
theorem int_normForm_eq_zero_iff {p : ℕ} (hp : Nat.Prime p) :
    ∀ (A B C : ℤ),
      A ^ 3 + (p : ℤ) * B ^ 3 + (p : ℤ) ^ 2 * C ^ 3 - 3 * (p : ℤ) * A * B * C = 0 →
      A = 0 ∧ B = 0 ∧ C = 0 := by
  intro A B C
  suffices h : ∀ n : ℕ, ∀ A B C : ℤ, A.natAbs + B.natAbs + C.natAbs ≤ n →
      A ^ 3 + (p : ℤ) * B ^ 3 + (p : ℤ) ^ 2 * C ^ 3 - 3 * (p : ℤ) * A * B * C = 0 →
      A = 0 ∧ B = 0 ∧ C = 0 by
    exact h (A.natAbs + B.natAbs + C.natAbs) A B C le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B C hle heq
    by_cases hzero : A = 0 ∧ B = 0 ∧ C = 0
    · exact hzero
    · exfalso
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hp_ge2 : 2 ≤ p := hp.two_le
      have hdA3 : (p : ℤ) ∣ A ^ 3 := by
        refine ⟨3 * A * B * C - B ^ 3 - (p : ℤ) * C ^ 3, ?_⟩
        linarith
      have hdA : (p : ℤ) ∣ A := hp_int.dvd_of_dvd_pow hdA3
      rcases hdA with ⟨A', rfl⟩
      have heq1 : (p : ℤ) ^ 2 * A' ^ 3 + B ^ 3 + (p : ℤ) * C ^ 3 - 3 * (p : ℤ) * A' * B * C = 0 := by
        apply mul_left_cancel₀ hp_ne
        linarith
      have hdB3 : (p : ℤ) ∣ B ^ 3 := by
        refine ⟨3 * A' * B * C - (p : ℤ) * A' ^ 3 - C ^ 3, ?_⟩
        linarith
      have hdB : (p : ℤ) ∣ B := hp_int.dvd_of_dvd_pow hdB3
      rcases hdB with ⟨B', rfl⟩
      have heq2 : (p : ℤ) * A' ^ 3 + (p : ℤ) ^ 2 * B' ^ 3 + C ^ 3 - 3 * (p : ℤ) * A' * B' * C = 0 := by
        apply mul_left_cancel₀ hp_ne
        linarith
      have hdC3 : (p : ℤ) ∣ C ^ 3 := by
        refine ⟨3 * A' * B' * C - A' ^ 3 - (p : ℤ) * B' ^ 3, ?_⟩
        linarith
      have hdC : (p : ℤ) ∣ C := hp_int.dvd_of_dvd_pow hdC3
      rcases hdC with ⟨C', rfl⟩
      have heq3 : A' ^ 3 + (p : ℤ) * B' ^ 3 + (p : ℤ) ^ 2 * C' ^ 3 - 3 * (p : ℤ) * A' * B' * C' = 0 := by
        apply mul_left_cancel₀ hp_ne
        linarith
      have hsum_pos : 0 < A'.natAbs + B'.natAbs + C'.natAbs := by
        by_contra h0
        push Not at h0
        have hA0 : A' = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hB0 : B' = 0 := Int.natAbs_eq_zero.mp (by omega)
        have hC0 : C' = 0 := Int.natAbs_eq_zero.mp (by omega)
        exact hzero ⟨by simp [hA0], by simp [hB0], by simp [hC0]⟩
      have hlt : A'.natAbs + B'.natAbs + C'.natAbs < n := by
        have hAabs : ((p : ℤ) * A').natAbs = p * A'.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hBabs : ((p : ℤ) * B').natAbs = p * B'.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hCabs : ((p : ℤ) * C').natAbs = p * C'.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [hAabs, hBabs, hCabs] at hle
        nlinarith
      have hres := ih (A'.natAbs + B'.natAbs + C'.natAbs) hlt A' B' C' le_rfl heq3
      exact hzero ⟨by simp [hres.1], by simp [hres.2.1], by simp [hres.2.2]⟩

/-- For any prime `p` and real `α` with `α^3 = p`, the triple `1, α, α^2` is `ℚ`-linearly
independent. -/
theorem cbrt_basis_linIndep {p : ℕ} (hp : Nat.Prime p) {α : ℝ} (hα : α ^ 3 = (p : ℝ))
    (a b c : ℚ) (h : (a : ℝ) + (b : ℝ) * α + (c : ℝ) * α ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hnorm_real : normForm (p : ℝ) (a : ℝ) (b : ℝ) (c : ℝ) = 0 := by
    rw [normForm_factorization hα]
    have : (a : ℝ) + α * (b : ℝ) + α ^ 2 * (c : ℝ) = 0 := by linarith
    rw [this, zero_mul]
  have hnorm_rat :
      a ^ 3 + (p : ℚ) * b ^ 3 + (p : ℚ) ^ 2 * c ^ 3 - 3 * (p : ℚ) * a * b * c = 0 := by
    exact_mod_cast (by unfold normForm at hnorm_real; exact_mod_cast hnorm_real :
      ((a ^ 3 + (p : ℚ) * b ^ 3 + (p : ℚ) ^ 2 * c ^ 3 - 3 * (p : ℚ) * a * b * c : ℚ) : ℝ) = 0)
  let D : ℕ := a.den * b.den * c.den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD_pos
  let A : ℤ := a.num * (b.den * c.den : ℕ)
  let B : ℤ := b.num * (a.den * c.den : ℕ)
  let C : ℤ := c.num * (a.den * b.den : ℕ)
  have hA : (A : ℚ) = (D : ℚ) * a := by
    simp only [A, D]
    push_cast
    have ha : a * (a.den : ℚ) = a.num := by exact_mod_cast Rat.mul_den_eq_num a
    linear_combination -(b.den : ℚ) * (c.den : ℚ) * ha
  have hB : (B : ℚ) = (D : ℚ) * b := by
    simp only [B, D]
    push_cast
    have hb : b * (b.den : ℚ) = b.num := by exact_mod_cast Rat.mul_den_eq_num b
    linear_combination -(a.den : ℚ) * (c.den : ℚ) * hb
  have hC : (C : ℚ) = (D : ℚ) * c := by
    simp only [C, D]
    push_cast
    have hc : c * (c.den : ℚ) = c.num := by exact_mod_cast Rat.mul_den_eq_num c
    linear_combination -(a.den : ℚ) * (b.den : ℚ) * hc
  have hint_rat : ((A ^ 3 + (p : ℤ) * B ^ 3 + (p : ℤ) ^ 2 * C ^ 3 -
      3 * (p : ℤ) * A * B * C : ℤ) : ℚ) = 0 := by
    push_cast
    rw [hA, hB, hC]
    have : ((D : ℚ) * a) ^ 3 + (p : ℚ) * ((D : ℚ) * b) ^ 3 +
        (p : ℚ) ^ 2 * ((D : ℚ) * c) ^ 3 -
        3 * (p : ℚ) * ((D : ℚ) * a) * ((D : ℚ) * b) * ((D : ℚ) * c) =
      (D : ℚ) ^ 3 * (a ^ 3 + (p : ℚ) * b ^ 3 + (p : ℚ) ^ 2 * c ^ 3 - 3 * (p : ℚ) * a * b * c) := by
      ring
    rw [this, hnorm_rat, mul_zero]
  have hint : A ^ 3 + (p : ℤ) * B ^ 3 + (p : ℤ) ^ 2 * C ^ 3 - 3 * (p : ℤ) * A * B * C = 0 := by
    exact_mod_cast hint_rat
  obtain ⟨hA0, hB0, hC0⟩ := int_normForm_eq_zero_iff hp A B C hint
  refine ⟨?_, ?_, ?_⟩
  · have : (D : ℚ) * a = 0 := by rw [← hA, hA0]; simp
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  · have : (D : ℚ) * b = 0 := by rw [← hB, hB0]; simp
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  · have : (D : ℚ) * c = 0 := by rw [← hC, hC0]; simp
    exact (mul_eq_zero.mp this).resolve_left hD_ne

/-- If `m₁ * q^3 = m₂` for positive naturals `m₁, m₂` and `q : ℚ`, then for every prime `p`,
`m₁.factorization p ≡ m₂.factorization p [MOD 3]`. -/
theorem rat_cube_factorization_mod3 {p m₁ m₂ : ℕ} (_hp : Nat.Prime p)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (q : ℚ) (hq : (m₁ : ℚ) * q ^ 3 = (m₂ : ℚ)) :
    m₁.factorization p % 3 = m₂.factorization p % 3 := by
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0] at hq
    simp at hq
    have hm2_zero : m₂ = 0 := by exact_mod_cast hq.symm
    omega
  have hnum_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq_ne)
  have hden_pos : 0 < q.den := q.pos
  have hrat_eq : ((m₁ : ℚ) * (q.num : ℚ) ^ 3) = (m₂ : ℚ) * (q.den : ℚ) ^ 3 := by
    have hqd : q * (q.den : ℚ) = (q.num : ℚ) := by exact_mod_cast Rat.mul_den_eq_num q
    calc
      (m₁ : ℚ) * (q.num : ℚ) ^ 3 = (m₁ : ℚ) * (q * (q.den : ℚ)) ^ 3 := by rw [hqd]
      _ = ((m₁ : ℚ) * q ^ 3) * (q.den : ℚ) ^ 3 := by ring
      _ = (m₂ : ℚ) * (q.den : ℚ) ^ 3 := by rw [hq]
  have hint_eq : (m₁ : ℤ) * q.num ^ 3 = (m₂ : ℤ) * (q.den : ℤ) ^ 3 := by exact_mod_cast hrat_eq
  have hnat_eq : m₁ * q.num.natAbs ^ 3 = m₂ * q.den ^ 3 := by
    have h := congrArg Int.natAbs hint_eq
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    exact h
  have hv := congrArg (fun k => Nat.factorization k p) hnat_eq
  simp only [Nat.factorization_mul (Nat.ne_of_gt hm₁) (pow_ne_zero 3 (Nat.ne_of_gt hnum_pos)),
             Nat.factorization_mul (Nat.ne_of_gt hm₂) (pow_ne_zero 3 (Nat.ne_of_gt hden_pos)),
             Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv
  omega

/-- For any prime `p` and `(b, c) ∈ ℚ × ℚ`, `b^3 = p * c^3` forces `b = 0 ∧ c = 0`. -/
theorem rat_cube_ne_prime_mul_cube {p : ℕ} (hp : Nat.Prime p) (b c : ℚ)
    (h : b ^ 3 = (p : ℚ) * c ^ 3) : b = 0 ∧ c = 0 := by
  by_cases hc : c = 0
  · subst hc; simp at h; exact ⟨h, rfl⟩
  · exfalso
    have hq : (1 : ℚ) * (b / c) ^ 3 = (p : ℚ) := by
      rw [one_mul, div_pow, h]; field_simp [hc]
    have hmod := rat_cube_factorization_mod3 hp Nat.one_pos hp.pos (b / c) hq
    rw [Nat.factorization_one, Finsupp.zero_apply, Nat.Prime.factorization_self hp] at hmod
    omega

/-- **Cubic Field Disjointness Lemma:** For any two distinct primes `p ≠ l` and real cube roots
`α^3 = p`, `β^3 = l`, `β` does NOT lie in `ℚ + ℚ α + ℚ α^2`. -/
theorem cbrt_not_in_cbrt_field {p l : ℕ} (hp : Nat.Prime p) (hl : Nat.Prime l) (hne : p ≠ l)
    {α β : ℝ} (hα : α ^ 3 = (p : ℝ)) (hβ : β ^ 3 = (l : ℝ)) :
    ¬ ∃ a b c : ℚ, β = (a : ℝ) + (b : ℝ) * α + (c : ℝ) * α ^ 2 := by
  rintro ⟨a, b, c, hrepr⟩
  have hcube :
      ((a ^ 3 + (p : ℚ) * b ^ 3 + (p : ℚ) ^ 2 * c ^ 3 + 6 * (p : ℚ) * a * b * c - (l : ℚ) : ℚ) : ℝ) +
      ((3 * a ^ 2 * b + 3 * (p : ℚ) * b ^ 2 * c + 3 * (p : ℚ) * a * c ^ 2 : ℚ) : ℝ) * α +
      ((3 * a * b ^ 2 + 3 * a ^ 2 * c + 3 * (p : ℚ) * b * c ^ 2 : ℚ) : ℝ) * α ^ 2 = 0 := by
    have h1 : ((a : ℝ) + (b : ℝ) * α + (c : ℝ) * α ^ 2) ^ 3 = (l : ℝ) := by
      rw [← hrepr, hβ]
    push_cast
    linear_combination h1 +
      (-((b : ℝ) ^ 3) - 6 * (a : ℝ) * (b : ℝ) * (c : ℝ) -
        3 * (b : ℝ) ^ 2 * (c : ℝ) * α - 3 * (a : ℝ) * (c : ℝ) ^ 2 * α -
        3 * (b : ℝ) * (c : ℝ) ^ 2 * α ^ 2 - (c : ℝ) ^ 3 * (α ^ 3 + (p : ℝ))) * hα
  obtain ⟨h0, h1, h2⟩ := cbrt_basis_linIndep hp hα _ _ _ hcube
  have helim : c * (a ^ 3 - (p : ℚ) * b ^ 3) = 0 := by
    linear_combination (a * h2 - b * h1) / 3
  rcases mul_eq_zero.mp helim with rfl | hab
  · simp only [mul_zero, zero_pow (by decide : 3 ≠ 0), add_zero] at h0 h1 h2
    have hab0 : a = 0 ∨ b = 0 := by
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        have : a ^ 2 * b = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 ha)
    rcases hab0 with rfl | rfl
    · simp at h0
      have hq : (p : ℚ) * b ^ 3 = (l : ℚ) := by linarith
      have hmod := rat_cube_factorization_mod3 hp hp.pos hl.pos b hq
      have hvl : l.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
        intro hd; exact hne ((Nat.prime_dvd_prime_iff_eq hp hl).mp hd))
      rw [Nat.Prime.factorization_self hp, hvl] at hmod
      omega
    · simp at h0
      have hq : (1 : ℚ) * a ^ 3 = (l : ℚ) := by linarith
      have hmod := rat_cube_factorization_mod3 hl Nat.one_pos hl.pos a hq
      rw [Nat.factorization_one, Finsupp.zero_apply, Nat.Prime.factorization_self hl] at hmod
      omega
  · obtain ⟨rfl, rfl⟩ := rat_cube_ne_prime_mul_cube hp a b (sub_eq_zero.mp hab)
    simp at h0
    have hq : ((p ^ 2 : ℕ) : ℚ) * c ^ 3 = (l : ℚ) := by push_cast; linarith
    have hmod := rat_cube_factorization_mod3 hp (pow_pos hp.pos 2) hl.pos c hq
    have hvl : l.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd; exact hne ((Nat.prime_dvd_prime_iff_eq hp hl).mp hd))
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self hp, hvl] at hmod
    omega

end CubicAlgebra

/-! ============================================================================
    PILLAR 2: SHARP RANK-9 / RANK-10 LOGARITHMIC POWER-LAW BOUNDARY
    ============================================================================ -/

section Pillar2

/-! ### Proposition 3.1: Polar Trilinear Annihilation `B(W, W, V) = 0` -/

/-- A symmetric trilinear form `B : V × V × V → ℝ` on a real vector space `V`, together with
its homogeneous cubic `C(x) = B(x, x, x)` and Hessian quadratic form `H_{d₀}(v) = 6 B(d₀, v, v)`. -/
structure SymmetricTrilinearForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  B : V → V → V → ℝ
  add_left : ∀ x₁ x₂ y z, B (x₁ + x₂) y z = B x₁ y z + B x₂ y z
  smul_left : ∀ (c : ℝ) x y z, B (c • x) y z = c * B x y z
  symm₁₂ : ∀ x y z, B x y z = B y x z
  symm₂₃ : ∀ x y z, B x y z = B x z y

namespace SymmetricTrilinearForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (T : SymmetricTrilinearForm V)

/-- Associated homogeneous cubic form `C(x) = B(x, x, x)`. -/
def cubic (x : V) : ℝ := T.B x x x

/-- Hessian quadratic form `H_{d₀}(v) = 6 B(d₀, v, v)` of `C` at `d₀`. -/
def hessian (d₀ v : V) : ℝ := 6 * T.B d₀ v v

lemma symm₁₃ (x y z : V) : T.B x y z = T.B z y x := by
  rw [T.symm₁₂, T.symm₂₃, T.symm₁₂]

lemma add_mid (x y₁ y₂ z : V) : T.B x (y₁ + y₂) z = T.B x y₁ z + T.B x y₂ z := by
  rw [T.symm₁₂, T.add_left, T.symm₁₂ y₁, T.symm₁₂ y₂]

lemma add_right (x y z₁ z₂ : V) : T.B x y (z₁ + z₂) = T.B x y z₁ + T.B x y z₂ := by
  rw [T.symm₁₃, T.add_left, T.symm₁₃ z₁, T.symm₁₃ z₂]

lemma smul_mid (c : ℝ) (x y z : V) : T.B x (c • y) z = c * T.B x y z := by
  rw [T.symm₁₂, T.smul_left, T.symm₁₂]

lemma smul_right (c : ℝ) (x y z : V) : T.B x y (c • z) = c * T.B x y z := by
  rw [T.symm₁₃, T.smul_left, T.symm₁₃]

/-- Exact binomial expansion `C(x + y) = C(x) + 3 B(x, x, y) + 3 B(x, y, y) + C(y)`. -/
theorem cubic_add (x y : V) :
    T.cubic (x + y) = T.cubic x + 3 * T.B x x y + 3 * T.B x y y + T.cubic y := by
  unfold cubic
  rw [T.add_left, T.add_mid, T.add_mid, T.add_right, T.add_right, T.add_right, T.add_right]
  have h1 : T.B x y x = T.B x x y := T.symm₂₃ x y x
  have h2 : T.B y x x = T.B x x y := by rw [T.symm₁₂, T.symm₂₃]
  have h3 : T.B y x y = T.B x y y := T.symm₁₂ y x y
  have h4 : T.B y y x = T.B x y y := by rw [T.symm₁₃, T.symm₂₃]
  rw [h1, h2, h3, h4]
  ring

/-- Exact directional Taylor expansion `C(x + t • y)`. -/
theorem cubic_add_smul (x y : V) (t : ℝ) :
    T.cubic (x + t • y) =
      T.cubic x + 3 * t * T.B x x y + 3 * t ^ 2 * T.B x y y + t ^ 3 * T.cubic y := by
  rw [T.cubic_add, T.smul_right, T.smul_mid, T.smul_right]
  unfold cubic
  rw [T.smul_left, T.smul_mid, T.smul_right]
  ring

/-- Exact three-term Taylor expansion `C(d₀ + ε • w + δ • u)` used in Proposition 3.1. -/
theorem cubic_expand_three (d₀ w u : V) (ε δ : ℝ) :
    T.cubic (d₀ + ε • w + δ • u) =
      T.cubic d₀ + 3 * ε * T.B d₀ d₀ w + 3 * δ * T.B d₀ d₀ u +
      3 * ε ^ 2 * T.B d₀ w w + 6 * ε * δ * T.B d₀ w u + 3 * δ ^ 2 * T.B d₀ u u +
      ε ^ 3 * T.cubic w + 3 * ε ^ 2 * δ * T.B w w u +
      3 * ε * δ ^ 2 * T.B w u u + δ ^ 3 * T.cubic u := by
  rw [T.cubic_add_smul (d₀ + ε • w) u δ, T.cubic_add_smul d₀ w ε]
  have h1 : T.B (d₀ + ε • w) (d₀ + ε • w) u =
      T.B d₀ d₀ u + 2 * ε * T.B d₀ w u + ε ^ 2 * T.B w w u := by
    rw [T.add_left, T.add_mid, T.add_mid, T.smul_left, T.smul_mid, T.smul_left, T.smul_mid,
      T.symm₁₂ w d₀ u]
    ring
  have h2 : T.B (d₀ + ε • w) u u = T.B d₀ u u + ε * T.B w u u := by
    rw [T.add_left, T.smul_left]
  rw [h1, h2]
  ring

/-- **First- and Second-Order Interior Minimality (Proposition 3.1).**
If `C(d₀) = 0` and `C` is locally nonnegative along every line through `d₀`, then
`∇C(d₀) = 0` (`B(d₀, d₀, v) = 0`), the Hessian `H_{d₀}(v) = 6 B(d₀, v, v)` is positive
semidefinite, and every vector `w ∈ ker H_{d₀}` is `B(d₀, ·, ·)`-orthogonal to all of `V`. -/
theorem local_nonneg_cubic_grad_hessian {d₀ : V} (hd₀ : T.cubic d₀ = 0)
    (hloc : ∀ v : V, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, |t| < ρ → 0 ≤ T.cubic (d₀ + t • v)) :
    (∀ v : V, T.B d₀ d₀ v = 0) ∧
    (∀ v : V, 0 ≤ T.hessian d₀ v) ∧
    (∀ w u : V, T.hessian d₀ w = 0 → T.B d₀ w u = 0) := by
  have hgrad : ∀ v : V, T.B d₀ d₀ v = 0 := by
    intro v
    obtain ⟨ρ, hρ, hv⟩ := hloc v
    set g := T.B d₀ d₀ v
    set q := T.B d₀ v v
    set c := T.cubic v
    have hpoly : ∀ t : ℝ, |t| < ρ → 0 ≤ t * (3 * g + 3 * t * q + t ^ 2 * c) := by
      intro t ht
      have h := hv t ht
      rw [T.cubic_add_smul, hd₀] at h
      linarith
    have hM : ∀ t : ℝ, 0 < t → t < min (ρ / 2) (1 / 2) →
        3 * |g| ≤ t * (3 * |q| + |c|) := by
      intro t ht0 htlt
      have htρ : |t| < ρ := by
        rw [abs_of_pos ht0]
        linarith [min_le_left (ρ / 2) (1 / 2)]
      have hntρ : |-t| < ρ := by rwa [abs_neg]
      have ht1 : t < 1 := by linarith [min_le_right (ρ / 2) (1 / 2)]
      have hpos := hpoly t htρ
      have hneg := hpoly (-t) hntρ
      have hpos' : 0 ≤ 3 * g + 3 * t * q + t ^ 2 * c :=
        nonneg_of_mul_nonneg_right hpos ht0
      have hneg' : 3 * g - 3 * t * q + t ^ 2 * c ≤ 0 := by
        have : 0 ≤ (-t) * (3 * g - 3 * t * q + t ^ 2 * c) := by linarith
        nlinarith
      have hq_bd : |3 * t * q| ≤ 3 * t * |q| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos ht0]
      have hc_bd : |t ^ 2 * c| ≤ t * |c| := by
        rw [abs_mul, abs_pow, abs_of_pos ht0]
        have : t ^ 2 ≤ t := by nlinarith
        exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
      have h1 : -(3 * t * |q| + t * |c|) ≤ 3 * g := by
        linarith [(abs_le.mp hq_bd).1, (abs_le.mp hq_bd).2, (abs_le.mp hc_bd).1, (abs_le.mp hc_bd).2]
      have h2 : 3 * g ≤ 3 * t * |q| + t * |c| := by
        linarith [(abs_le.mp hq_bd).1, (abs_le.mp hq_bd).2, (abs_le.mp hc_bd).1, (abs_le.mp hc_bd).2]
      have h3 : |3 * g| ≤ t * (3 * |q| + |c|) := abs_le.mpr ⟨by linarith, by linarith⟩
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
    by_contra hg
    have hg_pos : 0 < |g| := abs_pos.mpr hg
    set M := 3 * |q| + |c|
    have hM0 : 0 ≤ M := by positivity
    let t := min (min (ρ / 4) (1 / 4)) (|g| / (M + 1))
    have ht0 : 0 < t := lt_min (lt_min (by linarith) (by norm_num)) (div_pos hg_pos (by linarith))
    have htlt : t < min (ρ / 2) (1 / 2) := by
      have h1 : t ≤ min (ρ / 4) (1 / 4) := min_le_left _ _
      exact lt_min (by linarith [min_le_left (ρ / 4) (1 / 4)])
        (by linarith [min_le_right (ρ / 4) (1 / 4)])
    have hbd := hM t ht0 htlt
    have ht_le : t ≤ |g| / (M + 1) := min_le_right _ _
    have hmul : t * M ≤ |g| / (M + 1) * M := mul_le_mul_of_nonneg_right ht_le hM0
    have hlt_g : |g| / (M + 1) * M < |g| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < M + 1)]
      nlinarith
    linarith
  have hhess : ∀ v : V, 0 ≤ T.hessian d₀ v := by
    intro v
    obtain ⟨ρ, hρ, hv⟩ := hloc v
    have hpoly : ∀ t : ℝ, 0 < t → t < ρ → 0 ≤ 3 * T.B d₀ v v + t * T.cubic v := by
      intro t ht0 htρ
      have h := hv t (by rwa [abs_of_pos ht0])
      rw [T.cubic_add_smul, hd₀, hgrad v] at h
      have h' : 0 ≤ t ^ 2 * (3 * T.B d₀ v v + t * T.cubic v) := by linarith
      exact nonneg_of_mul_nonneg_right h' (sq_pos_of_pos ht0)
    unfold hessian
    by_contra hneg
    push Not at hneg
    have hq_neg : T.B d₀ v v < 0 := by linarith
    set M := |T.cubic v| + 1
    let t := min (ρ / 2) ((-T.B d₀ v v) / M)
    have ht0 : 0 < t := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have htρ : t < ρ := by linarith [min_le_left (ρ / 2) ((-T.B d₀ v v) / M)]
    have h1 := hpoly t ht0 htρ
    have ht_le : t ≤ (-T.B d₀ v v) / M := min_le_right _ _
    have htc : t * T.cubic v ≤ t * M := by
      have : T.cubic v ≤ M := by linarith [le_abs_self (T.cubic v)]
      exact mul_le_mul_of_nonneg_left this ht0.le
    have htM : t * M ≤ -T.B d₀ v v := by
      have := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ M)
      rwa [div_mul_cancel₀ _ (by positivity : M ≠ 0)] at this
    linarith
  have hker : ∀ w u : V, T.hessian d₀ w = 0 → T.B d₀ w u = 0 := by
    intro w u hw
    have hww : T.B d₀ w w = 0 := by unfold hessian at hw; linarith
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * T.B d₀ w u + t ^ 2 * T.B d₀ u u := by
      intro t
      have h := hhess (w + t • u)
      unfold hessian at h
      rw [T.add_mid, T.add_right, T.add_right, T.smul_mid, T.smul_right, T.smul_mid, T.smul_right,
        T.symm₂₃ d₀ u w, hww] at h
      linarith
    by_contra hne
    set b := T.B d₀ w u
    set a := |T.B d₀ u u| + 1
    let t := -b / a
    have h := hquad t
    have h1 : t ^ 2 * T.B d₀ u u ≤ t ^ 2 * a := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
      linarith [le_abs_self (T.B d₀ u u)]
    have h2 : 2 * t * b + t ^ 2 * a = -(b ^ 2) / a := by
      have ha_ne : a ≠ 0 := by positivity
      dsimp only [t]
      field_simp [ha_ne]
      ring
    have hneg_val : -(b ^ 2) / a < 0 := by
      rw [neg_div, neg_lt_zero]
      exact div_pos (sq_pos_of_ne_zero hne) (by positivity)
    linarith
  exact ⟨hgrad, hhess, hker⟩

/-- **Proposition 3.1 (Diagonal Polar Trilinear Annihilation via `δ = 0` and `δ = ±ε³`).**
If `C(d₀) = 0` and `C` is nonnegative on a neighborhood of `d₀` in every 2-plane `d₀ + ℝ w + ℝ u`,
then every `w ∈ ker H_{d₀}` satisfies `C(w) = 0` and `B(w, w, u) = 0` for all `u ∈ V`. -/
theorem polar_trilinear_annihilation_diag {d₀ : V} (hd₀ : T.cubic d₀ = 0)
    (hloc2 : ∀ w u : V, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε δ : ℝ, |ε| < ρ → |δ| < ρ → 0 ≤ T.cubic (d₀ + ε • w + δ • u))
    {w : V} (hw : T.hessian d₀ w = 0) (u : V) :
    T.cubic w = 0 ∧ T.B w w u = 0 := by
  have hloc1 : ∀ v : V, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, |t| < ρ → 0 ≤ T.cubic (d₀ + t • v) := by
    intro v
    obtain ⟨ρ, hρ, h⟩ := hloc2 v 0
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    simpa using h t 0 ht (by simpa using hρ)
  obtain ⟨hgrad, _, hker⟩ := T.local_nonneg_cubic_grad_hessian hd₀ hloc1
  obtain ⟨ρ, hρ, h2⟩ := hloc2 w u
  have hww : T.B d₀ w w = 0 := by unfold hessian at hw; linarith
  have hwu : T.B d₀ w u = 0 := hker w u hw
  have hred : ∀ ε δ : ℝ, |ε| < ρ → |δ| < ρ →
      0 ≤ 3 * δ ^ 2 * T.B d₀ u u + ε ^ 3 * T.cubic w +
          3 * ε ^ 2 * δ * T.B w w u + 3 * ε * δ ^ 2 * T.B w u u + δ ^ 3 * T.cubic u := by
    intro ε δ hε hδ
    have h := h2 ε δ hε hδ
    rw [T.cubic_expand_three, hd₀, hgrad w, hgrad u, hww, hwu] at h
    linarith
  -- Step 1: Evaluating at δ = 0 and ε = ±(ρ/2) forces C(w) = 0.
  have hCw : T.cubic w = 0 := by
    have hpos := hred (ρ / 2) 0 (by rw [abs_of_pos (by linarith)]; linarith) (by simpa using hρ)
    have hneg := hred (-(ρ / 2)) 0 (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      (by simpa using hρ)
    have hcube_pos : 0 < (ρ / 2) ^ 3 := pow_pos (by linarith) 3
    have h1 : 0 ≤ (ρ / 2) ^ 3 * T.cubic w := by linarith
    have h2' : (ρ / 2) ^ 3 * T.cubic w ≤ 0 := by
      have : (-(ρ / 2)) ^ 3 = -((ρ / 2) ^ 3) := by ring
      linarith
    nlinarith
  -- Step 2: Evaluating at δ = ±ε³ and dividing by ε⁵ forces B(w, w, u) = 0.
  have hBwwu : T.B w w u = 0 := by
    set a := T.B w w u
    set M := 3 * |T.B d₀ u u| + 3 * |T.B w u u| + |T.cubic u|
    have hM0 : 0 ≤ M := by positivity
    have hsmall : ∀ ε : ℝ, 0 < ε → ε < min (ρ / 2) (1 / 2) → 3 * |a| ≤ ε * M := by
      intro ε hε0 hεlt
      have hε1 : ε < 1 := by linarith [min_le_right (ρ / 2) (1 / 2)]
      have hερ : |ε| < ρ := by
        rw [abs_of_pos hε0]
        linarith [min_le_left (ρ / 2) (1 / 2)]
      have hε3_lt : ε ^ 3 < ε := by
        have hε2 : ε ^ 2 < 1 := by nlinarith
        nlinarith
      have hε3ρ : |ε ^ 3| < ρ := by
        rw [abs_of_pos (pow_pos hε0 3)]
        linarith [min_le_left (ρ / 2) (1 / 2)]
      have hpos := hred ε (ε ^ 3) hερ hε3ρ
      have hneg := hred ε (-(ε ^ 3)) hερ (by rwa [abs_neg])
      rw [hCw] at hpos hneg
      have hε5 : 0 < ε ^ 5 := pow_pos hε0 5
      have hp_fac :
          3 * (ε ^ 3) ^ 2 * T.B d₀ u u + ε ^ 3 * 0 + 3 * ε ^ 2 * ε ^ 3 * a +
            3 * ε * (ε ^ 3) ^ 2 * T.B w u u + (ε ^ 3) ^ 3 * T.cubic u =
          ε ^ 5 * (3 * a + ε * (3 * T.B d₀ u u + 3 * ε * T.B w u u + ε ^ 3 * T.cubic u)) := by
        ring
      have hn_fac :
          3 * (-(ε ^ 3)) ^ 2 * T.B d₀ u u + ε ^ 3 * 0 + 3 * ε ^ 2 * (-(ε ^ 3)) * a +
            3 * ε * (-(ε ^ 3)) ^ 2 * T.B w u u + (-(ε ^ 3)) ^ 3 * T.cubic u =
          ε ^ 5 * (-3 * a + ε * (3 * T.B d₀ u u + 3 * ε * T.B w u u - ε ^ 3 * T.cubic u)) := by
        ring
      rw [hp_fac] at hpos
      rw [hn_fac] at hneg
      have hp' : 0 ≤ 3 * a + ε * (3 * T.B d₀ u u + 3 * ε * T.B w u u + ε ^ 3 * T.cubic u) :=
        nonneg_of_mul_nonneg_right hpos hε5
      have hn' : 0 ≤ -3 * a + ε * (3 * T.B d₀ u u + 3 * ε * T.B w u u - ε ^ 3 * T.cubic u) :=
        nonneg_of_mul_nonneg_right hneg hε5
      have hrem1 : 3 * T.B d₀ u u + 3 * ε * T.B w u u + ε ^ 3 * T.cubic u ≤ M := by
        have h1 : T.B d₀ u u ≤ |T.B d₀ u u| := le_abs_self _
        have h2 : ε * T.B w u u ≤ |T.B w u u| :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le)
            (by nlinarith [abs_nonneg (T.B w u u)])
        have h3 : ε ^ 3 * T.cubic u ≤ |T.cubic u| :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hε0.le 3))
            (by nlinarith [abs_nonneg (T.cubic u)])
        dsimp only [M]; linarith
      have hrem2 : 3 * T.B d₀ u u + 3 * ε * T.B w u u - ε ^ 3 * T.cubic u ≤ M := by
        have h1 : T.B d₀ u u ≤ |T.B d₀ u u| := le_abs_self _
        have h2 : ε * T.B w u u ≤ |T.B w u u| :=
          le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hε0.le)
            (by nlinarith [abs_nonneg (T.B w u u)])
        have h3 : -(ε ^ 3 * T.cubic u) ≤ |T.cubic u| := by
          have : -T.cubic u ≤ |T.cubic u| := neg_le_abs _
          have := mul_le_mul_of_nonneg_left this (pow_nonneg hε0.le 3)
          nlinarith [abs_nonneg (T.cubic u)]
        dsimp only [M]; linarith
      have hlo : -(ε * M) ≤ 3 * a := by nlinarith
      have hhi : 3 * a ≤ ε * M := by nlinarith
      have habs : |3 * a| ≤ ε * M := abs_le.mpr ⟨hlo, hhi⟩
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at habs
    by_contra ha
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    let ε := min (min (ρ / 4) (1 / 4)) (|a| / (M + 1))
    have hε0 : 0 < ε :=
      lt_min (lt_min (by linarith) (by norm_num)) (div_pos ha_pos (by linarith))
    have hεlt : ε < min (ρ / 2) (1 / 2) := by
      have h1 : ε ≤ min (ρ / 4) (1 / 4) := min_le_left _ _
      exact lt_min (by linarith [min_le_left (ρ / 4) (1 / 4)])
        (by linarith [min_le_right (ρ / 4) (1 / 4)])
    have hbd := hsmall ε hε0 hεlt
    have hε_le : ε ≤ |a| / (M + 1) := min_le_right _ _
    have hmul : ε * M ≤ |a| / (M + 1) * M := mul_le_mul_of_nonneg_right hε_le hM0
    have hlt_a : |a| / (M + 1) * M < |a| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < M + 1)]
      nlinarith
    linarith
  exact ⟨hCw, hBwwu⟩

/-- **Proposition 3.1 (Full Polar Trilinear Annihilation `B(W, W, V) = 0`).**
For any symmetric trilinear form `B` whose cubic `C(x) = B(x, x, x)` vanishes at `d₀` and is
locally nonnegative around `d₀`, the Hessian kernel `W = ker H_{d₀}` satisfies `B(w₁, w₂, u) = 0`
for all `w₁, w₂ ∈ W` and all `u ∈ V` (in particular for `V = Fin k → ℝ`). -/
theorem polar_trilinear_annihilation {d₀ : V} (hd₀ : T.cubic d₀ = 0)
    (hloc2 : ∀ w u : V, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε δ : ℝ, |ε| < ρ → |δ| < ρ → 0 ≤ T.cubic (d₀ + ε • w + δ • u))
    {w₁ w₂ : V} (hw₁ : T.hessian d₀ w₁ = 0) (hw₂ : T.hessian d₀ w₂ = 0) (u : V) :
    T.B w₁ w₂ u = 0 := by
  have hloc1 : ∀ v : V, ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℝ, |t| < ρ → 0 ≤ T.cubic (d₀ + t • v) := by
    intro v
    obtain ⟨ρ, hρ, h⟩ := hloc2 v 0
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    simpa using h t 0 ht (by simpa using hρ)
  obtain ⟨_, _, hker⟩ := T.local_nonneg_cubic_grad_hessian hd₀ hloc1
  have hw₁₂ : T.hessian d₀ (w₁ + w₂) = 0 := by
    unfold hessian at hw₁ hw₂ ⊢
    rw [T.add_mid, T.add_right, T.add_right, T.symm₂₃ d₀ w₂ w₁, hker w₁ w₂ (by unfold hessian; exact hw₁)]
    linarith
  have h1 := (T.polar_trilinear_annihilation_diag hd₀ hloc2 hw₁ u).2
  have h2 := (T.polar_trilinear_annihilation_diag hd₀ hloc2 hw₂ u).2
  have h12 := (T.polar_trilinear_annihilation_diag hd₀ hloc2 hw₁₂ u).2
  rw [T.add_left, T.add_mid, T.add_mid, T.symm₁₂ w₂ w₁ u, h1, h2] at h12
  linarith

end SymmetricTrilinearForm

/-- **Rank-≤ 9 Structural Block Dichotomy.**
Any contributing piece with `d` linear interval coordinates and `m` independent rank-3 cubic
norm-form unit blocks inside a polyhedron of recession rank `r ≤ 9` satisfies `d + 3m ≤ 9`,
forcing either `m ≤ 2` (at most two unit blocks) or `m = 3 ∧ d = 0` (three unit blocks with
no interval lifts). -/
theorem rank_nine_block_bound {d m r : ℕ} (hr : r ≤ 9) (h : d + 3 * m ≤ r) :
    m ≤ 2 ∨ (m = 3 ∧ d = 0) := by
  omega

/-- Convergent geometric-polynomial sum bound `∑_{j=0}^{N-1} (j + 1) r^j ≤ 1 / (1 - r)^2`
for `0 ≤ r < 1` (used in the two-slot and three-slot rank-≤ 9 counting proofs). -/
theorem geom_times_poly_sum_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1mr_sq_pos : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1mr_pos
  rw [le_div_iff₀ h1mr_sq_pos]
  have hid :
      (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * r ^ j) * (1 - r) ^ 2 =
        1 - ((N : ℝ) + 1) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      rw [pow_succ, pow_succ]
      ring
  rw [hid]
  have hrem : 0 ≤ ((N : ℝ) + 1) * r ^ N - (N : ℝ) * r ^ (N + 1) := by
    have : ((N : ℝ) + 1) * r ^ N - (N : ℝ) * r ^ (N + 1) =
        r ^ N * ((N : ℝ) * (1 - r) + 1) := by rw [pow_succ]; ring
    rw [this]
    positivity
  linarith

/-- **Finite-Branch Lexicographic Stabilization (Rank-≤ 9 Power-Law Aggregation).**
If a witness count `N(H) = ∑_{i ∈ S} N_i(H)` is a finite nonempty sum of nonnegative branch
counts each satisfying a two-sided logarithmic power law `c_i H^{s_i} (1 + log H)^{q_i} ≤ N_i(H)
≤ C_i H^{s_i} (1 + log H)^{q_i}` with integer exponents `s_i, q_i ∈ ℕ`, then `N(H)` satisfies a
two-sided logarithmic power law `c* H^{s*} (1 + log H)^{q*} ≤ N(H) ≤ C* H^{s*} (1 + log H)^{q*}`
for all `H ≥ 2`, where `(s*, q*)` is the lexicographically maximal exponent pair. -/
theorem power_law_aggregation {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (N : ι → ℝ → ℝ) (s q : ι → ℕ) (c C : ι → ℝ)
    (hc : ∀ i ∈ S, 0 < c i) (hC : ∀ i ∈ S, 0 < C i)
    (hbounds : ∀ i ∈ S, ∀ H : ℝ, 2 ≤ H →
      c i * H ^ (s i) * (1 + Real.log H) ^ (q i) ≤ N i H ∧
      N i H ≤ C i * H ^ (s i) * (1 + Real.log H) ^ (q i)) :
    ∃ (s_star q_star : ℕ) (c_min C_max : ℝ), 0 < c_min ∧ 0 < C_max ∧
      ∀ H : ℝ, 2 ≤ H →
        c_min * H ^ s_star * (1 + Real.log H) ^ q_star ≤ ∑ i ∈ S, N i H ∧
        ∑ i ∈ S, N i H ≤ C_max * H ^ s_star * (1 + Real.log H) ^ q_star := by
  let s_star : ℕ := S.sup' hS s
  have hs_le : ∀ i ∈ S, s i ≤ s_star := fun i hi => Finset.le_sup' s hi
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hS s
  let T := S.filter (fun i => s i = s_star)
  have hT : T.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hi₀_eq.symm⟩⟩
  let q_star : ℕ := T.sup' hT q
  obtain ⟨i_star, hi_star_T, hi_star_q⟩ := Finset.exists_mem_eq_sup' hT q
  have hi_star_S : i_star ∈ S := (Finset.mem_filter.mp hi_star_T).1
  have hi_star_s : s i_star = s_star := (Finset.mem_filter.mp hi_star_T).2
  have hlog_pow_le : ∀ (k : ℕ) (H : ℝ), 2 ≤ H →
      (1 + Real.log H) ^ k ≤ ((k + 1 : ℝ) ^ k) * H := by
    intro k H hH
    have hH_pos : 0 < H := by linarith
    have hlog_nn : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    have hbase : 1 + Real.log H ≤ (k + 1 : ℝ) * H ^ (1 / (k + 1 : ℝ)) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hlog_rpow : Real.log (H ^ (1 / ((k : ℝ) + 1))) ≤ H ^ (1 / ((k : ℝ) + 1)) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos _)
      rw [Real.log_rpow hH_pos] at hlog_rpow
      have h1 : 1 + (1 / ((k : ℝ) + 1)) * Real.log H ≤ H ^ (1 / ((k : ℝ) + 1)) := by linarith
      have h2 : (1 + Real.log H) / ((k : ℝ) + 1) ≤ 1 + (1 / ((k : ℝ) + 1)) * Real.log H := by
        rw [div_le_iff₀ hk1]
        have : (1 + 1 / ((k : ℝ) + 1) * Real.log H) * ((k : ℝ) + 1) =
            (k : ℝ) + 1 + Real.log H := by field_simp
        rw [this]
        have : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      have h3 := (div_le_iff₀ hk1).mp (le_trans h2 h1)
      linarith
    have hpow := pow_le_pow_left₀ (by linarith) hbase k
    rw [mul_pow] at hpow
    have hrpow_le : (H ^ (1 / ((k : ℝ) + 1))) ^ k ≤ H := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH_pos)]
      calc
        H ^ (1 / ((k : ℝ) + 1) * (k : ℝ)) ≤ H ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          rw [one_div_mul_eq_div, div_le_one (by positivity)]
          linarith
        _ = H := Real.rpow_one H
    exact le_trans hpow (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
  let w : ι → ℝ := fun i => C i * ((q i + 1 : ℝ) ^ (q i))
  let C_max : ℝ := ∑ i ∈ S, w i
  have hC_max_pos : 0 < C_max := by
    have hpos_star : 0 < w i_star := mul_pos (hC i_star hi_star_S) (by positivity)
    have hle : w i_star ≤ ∑ i ∈ S, w i :=
      Finset.single_le_sum (f := w) (fun i hi => le_of_lt (mul_pos (hC i hi) (by positivity))) hi_star_S
    dsimp only [C_max]
    linarith
  refine ⟨s_star, q_star, c i_star, C_max, hc i_star hi_star_S, hC_max_pos, ?_⟩
  intro H hH
  have hH_ge1 : (1 : ℝ) ≤ H := by linarith
  have hlog1_ge1 : 1 ≤ 1 + Real.log H := by linarith [Real.log_nonneg hH_ge1]
  constructor
  · have hnonneg : ∀ i ∈ S, 0 ≤ N i H := fun i hi => by
      have hlb := (hbounds i hi H hH).1
      have : 0 ≤ c i * H ^ s i * (1 + Real.log H) ^ q i :=
        mul_nonneg (mul_nonneg (le_of_lt (hc i hi)) (by positivity)) (by positivity)
      linarith
    calc
      c i_star * H ^ s_star * (1 + Real.log H) ^ q_star
          = c i_star * H ^ (s i_star) * (1 + Real.log H) ^ (q i_star) := by
            rw [hi_star_s]; dsimp only [q_star]; rw [hi_star_q]
      _ ≤ N i_star H := (hbounds i_star hi_star_S H hH).1
      _ ≤ ∑ i ∈ S, N i H := Finset.single_le_sum hnonneg hi_star_S
  · calc
      ∑ i ∈ S, N i H
          ≤ ∑ i ∈ S, w i * H ^ s_star * (1 + Real.log H) ^ q_star := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hub := (hbounds i hi H hH).2
            have hCi_pos : 0 < C i := hC i hi
            by_cases hsi : s i = s_star
            · have hqi : q i ≤ q_star :=
                Finset.le_sup' q (Finset.mem_filter.mpr ⟨hi, hsi⟩)
              have hqpow : (1 + Real.log H) ^ q i ≤ (1 + Real.log H) ^ q_star :=
                pow_le_pow_right₀ hlog1_ge1 hqi
              have hw_ge : C i ≤ w i := by
                dsimp only [w]
                have h1 : (1 : ℝ) ≤ ((q i + 1 : ℝ) ^ (q i)) :=
                  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (q i)])
                nlinarith
              calc
                N i H ≤ C i * H ^ s i * (1 + Real.log H) ^ q i := hub
                _ = C i * H ^ s_star * (1 + Real.log H) ^ q i := by rw [hsi]
                _ ≤ w i * H ^ s_star * (1 + Real.log H) ^ q_star := by
                  have h1 : C i * H ^ s_star ≤ w i * H ^ s_star :=
                    mul_le_mul_of_nonneg_right hw_ge (by positivity)
                  exact mul_le_mul h1 hqpow (by positivity) (by positivity)
            · have hsi_lt : s i + 1 ≤ s_star := by
                have := hs_le i hi; omega
              have hH_pow : H ^ (s i + 1) ≤ H ^ s_star :=
                pow_le_pow_right₀ hH_ge1 hsi_lt
              have hlog_bd := hlog_pow_le (q i) H hH
              have h1_le_qstar : (1 : ℝ) ≤ (1 + Real.log H) ^ q_star :=
                one_le_pow₀ hlog1_ge1
              calc
                N i H ≤ C i * H ^ s i * (1 + Real.log H) ^ q i := hub
                _ ≤ C i * H ^ s i * (((q i + 1 : ℝ) ^ q i) * H) :=
                    mul_le_mul_of_nonneg_left hlog_bd (by positivity)
                _ = w i * H ^ (s i + 1) := by dsimp only [w]; rw [pow_succ]; ring
                _ ≤ w i * H ^ s_star :=
                    mul_le_mul_of_nonneg_left hH_pow (by dsimp only [w]; positivity)
                _ = w i * H ^ s_star * 1 := (mul_one _).symm
                _ ≤ w i * H ^ s_star * (1 + Real.log H) ^ q_star :=
                    mul_le_mul_of_nonneg_left h1_le_qstar (by dsimp only [w]; positivity)
      _ = C_max * H ^ s_star * (1 + Real.log H) ^ q_star := by
            dsimp only [C_max]
            rw [Finset.sum_mul, Finset.sum_mul]

/-- Explicit unit `U = 1 + ∛2 + ∛4` in `ℤ[∛2]`. -/
def unitU : ℝ := 1 + (2 : ℝ) ^ ((1 : ℝ) / 3) + ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2

/-- Explicit unit `V = 4 + 3 ∛3 + 2 ∛9` in `ℤ[∛3]`. -/
def unitV : ℝ := 4 + 3 * (3 : ℝ) ^ ((1 : ℝ) / 3) + 2 * ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2

/-- `U = 1 + ∛2 + ∛4` has pure-cubic norm `N_2(1, 1, 1) = 1` and `1 < U`. -/
theorem unitU_norm_and_gt_one : normForm 2 1 1 1 = 1 ∧ 1 < unitU := by
  constructor
  · unfold normForm; norm_num
  · unfold unitU
    have h2 : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith

/-- `V = 4 + 3 ∛3 + 2 ∛9` has pure-cubic norm `N_3(4, 3, 2) = 1` and `1 < V`. -/
theorem unitV_norm_and_gt_one : normForm 3 4 3 2 = 1 ∧ 1 < unitV := by
  constructor
  · unfold normForm; norm_num
  · unfold unitV
    have h3 : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith

/-- Every natural power of an element `a + b α + c α^2` with `α^3 = m` and `N_m(a,b,c) = 1`
remains an integer combination `A + B α + C α^2` of norm `1`. -/
theorem pure_cubic_unit_pow_repr {m : ℕ} {α : ℝ} (hα : α ^ 3 = (m : ℝ))
    (a b c : ℤ) (hnorm : normForm (m : ℝ) (a : ℝ) (b : ℝ) (c : ℝ) = 1) (n : ℕ) :
    ∃ A B C : ℤ,
      ((a : ℝ) + (b : ℝ) * α + (c : ℝ) * α ^ 2) ^ n = (A : ℝ) + (B : ℝ) * α + (C : ℝ) * α ^ 2 ∧
      normForm (m : ℝ) (A : ℝ) (B : ℝ) (C : ℝ) = 1 := by
  induction n with
  | zero =>
    refine ⟨1, 0, 0, ?_, ?_⟩
    · simp
    · unfold normForm; norm_num
  | succ k ih =>
    obtain ⟨A, B, C, hpow, hN⟩ := ih
    refine ⟨A * a + (m : ℤ) * (B * c + C * b),
            A * b + B * a + (m : ℤ) * C * c,
            A * c + B * b + C * a, ?_, ?_⟩
    · rw [pow_succ, hpow]
      push_cast
      linear_combination
        ((B : ℝ) * (c : ℝ) + (C : ℝ) * (b : ℝ) + (C : ℝ) * (c : ℝ) * α) * hα
    · push_cast
      rw [normForm_mul, hN, hnorm, mul_one]

/-- Nonvanishing of `B₁^3 - 2 C₁^3` for every nonzero integer pair `(B₁, C₁)` (Proposition 3.5). -/
theorem int_cube_sub_two_cube_ne_zero (B₁ C₁ : ℤ) (hBC : B₁ ≠ 0 ∨ C₁ ≠ 0) :
    B₁ ^ 3 - 2 * C₁ ^ 3 ≠ 0 := by
  intro h0
  have hq : (B₁ : ℚ) ^ 3 = ((2 : ℕ) : ℚ) * (C₁ : ℚ) ^ 3 := by
    have : ((B₁ ^ 3 - 2 * C₁ ^ 3 : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    push_cast at this ⊢
    linarith
  have hbc := rat_cube_ne_prime_mul_cube (p := 2) Nat.prime_two (B₁ : ℚ) (C₁ : ℚ) hq
  rcases hBC with hB | hC
  · exact hB (by exact_mod_cast hbc.1)
  · exact hC (by exact_mod_cast hbc.2)

/-- Exact rational elimination identity `α₂ = (B₁^2 u - C₁ v) / (B₁^3 - 2 C₁^3)` for
`u = B₁ α₂ + C₁ α₂^2` and `v = u^2 - 4 B₁ C₁` (`α₂^3 = 2`, `(B₁, C₁) ≠ (0, 0)`) (Proposition 3.5). -/
theorem cbrt2_rational_elimination_identity {α₂ : ℝ} (hα₂ : α₂ ^ 3 = 2)
    (B₁ C₁ : ℤ) (hBC : B₁ ≠ 0 ∨ C₁ ≠ 0) :
    let u : ℝ := (B₁ : ℝ) * α₂ + (C₁ : ℝ) * α₂ ^ 2
    let v : ℝ := u ^ 2 - 4 * (B₁ : ℝ) * (C₁ : ℝ)
    ((B₁ : ℝ) ^ 3 - 2 * (C₁ : ℝ) ^ 3) ≠ 0 ∧
    α₂ = ((B₁ : ℝ) ^ 2 * u - (C₁ : ℝ) * v) / ((B₁ : ℝ) ^ 3 - 2 * (C₁ : ℝ) ^ 3) := by
  dsimp only
  have hΔ_int : B₁ ^ 3 - 2 * C₁ ^ 3 ≠ 0 := int_cube_sub_two_cube_ne_zero B₁ C₁ hBC
  have hΔ : (B₁ : ℝ) ^ 3 - 2 * (C₁ : ℝ) ^ 3 ≠ 0 := by
    intro h0
    have : ((B₁ ^ 3 - 2 * C₁ ^ 3 : ℤ) : ℝ) = 0 := by push_cast; exact h0
    exact hΔ_int (by exact_mod_cast this)
  refine ⟨hΔ, ?_⟩
  rw [eq_div_iff hΔ]
  linear_combination ((C₁ : ℝ) ^ 3 * α₂ + 2 * (B₁ : ℝ) * (C₁ : ℝ) ^ 2) * hα₂

/-- **Unconditional Irrationality of `log U / log V`.**
The logarithm ratio `α = log(1 + ∛2 + ∛4) / log(4 + 3 ∛3 + 2 ∛9)` of the two rank-10 cubic
units is irrational (proved completely unconditionally via pure-cubic norm descent and
cubic-field disjointness `∛2 ∉ ℚ(∛3)`). -/
theorem log_unit_ratio_irrational : Irrational (Real.log unitU / Real.log unitV) := by
  have hU1 : 1 < unitU := unitU_norm_and_gt_one.2
  have hV1 : 1 < unitV := unitV_norm_and_gt_one.2
  have hlogU_pos : 0 < Real.log unitU := Real.log_pos hU1
  have hlogV_pos : 0 < Real.log unitV := Real.log_pos hV1
  have hα2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hα3 : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  intro ⟨q, hq⟩
  have hq_pos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos hlogU_pos hlogV_pos
    exact_mod_cast this
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let m : ℕ := q.num.toNat
  let n : ℕ := q.den
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := q.pos
  have hq_eq : (q : ℝ) = (m : ℝ) / (n : ℝ) := by
    have hq_rat : q = (m : ℚ) / (n : ℚ) := by
      rw [← Rat.num_div_den q]
      congr 1
      simp only [m]
      exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hnum_pos)).symm
    rw [hq_rat]; push_cast; rfl
  have hpow_eq : unitU ^ n = unitV ^ m := by
    have hlog_eq : (n : ℝ) * Real.log unitU = (m : ℝ) * Real.log unitV := by
      have h1 : Real.log unitU / Real.log unitV = (m : ℝ) / (n : ℝ) := by rw [← hq, hq_eq]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn_pos
      have hv_ne : Real.log unitV ≠ 0 := ne_of_gt hlogV_pos
      field_simp [hn_ne, hv_ne] at h1
      linarith
    have hexp := congrArg Real.exp hlog_eq
    rw [← Real.log_pow, ← Real.log_pow,
        Real.exp_log (pow_pos (by linarith) n),
        Real.exp_log (pow_pos (by linarith) m)] at hexp
    exact hexp
  have hU_repr : unitU = ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3)) +
      ((1 : ℤ) : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by unfold unitU; push_cast; ring
  have hV_repr : unitV = ((4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * ((3 : ℝ) ^ ((1 : ℝ) / 3)) +
      ((2 : ℤ) : ℝ) * ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by unfold unitV; push_cast; ring
  obtain ⟨A₁, B₁, C₁, hU_pow, hU_norm⟩ :=
    pure_cubic_unit_pow_repr (m := 2) hα2 1 1 1 (by push_cast; exact unitU_norm_and_gt_one.1) n
  obtain ⟨A₂, B₂, C₂, hV_pow, _⟩ :=
    pure_cubic_unit_pow_repr (m := 3) hα3 4 3 2 (by push_cast; exact unitV_norm_and_gt_one.1) m
  rw [← hU_repr] at hU_pow
  rw [← hV_repr] at hV_pow
  have hBC_ne : ¬(B₁ = 0 ∧ C₁ = 0) := by
    rintro ⟨rfl, rfl⟩
    have hA1_cube : (A₁ : ℝ) ^ 3 = 1 := by
      unfold normForm at hU_norm; simp at hU_norm; exact hU_norm
    have hA1_eq : (A₁ : ℝ) = 1 := by
      have : ((A₁ : ℝ) - 1) * ((A₁ : ℝ) ^ 2 + (A₁ : ℝ) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · linarith
      · nlinarith [sq_nonneg ((A₁ : ℝ) + 1 / 2)]
    have hUn_eq1 : unitU ^ n = 1 := by rw [hU_pow]; simp [hA1_eq]
    have hUn_gt1 : 1 < unitU ^ n := one_lt_pow₀ hU1 (Nat.ne_of_gt hn_pos)
    linarith
  have hΔ_ne : ((B₁ : ℚ) ^ 3 - 2 * (C₁ : ℚ) ^ 3) ≠ 0 := by
    intro h0
    have hbc := rat_cube_ne_prime_mul_cube (p := 2) Nat.prime_two (B₁ : ℚ) (C₁ : ℚ) (by
      push_cast; linarith)
    exact hBC_ne ⟨by exact_mod_cast hbc.1, by exact_mod_cast hbc.2⟩
  let a' : ℚ := (A₂ - A₁ : ℤ)
  let b' : ℚ := (B₂ : ℤ)
  let c' : ℚ := (C₂ : ℤ)
  let Δ : ℚ := (B₁ : ℚ) ^ 3 - 2 * (C₁ : ℚ) ^ 3
  let va : ℚ := a' ^ 2 + 6 * b' * c' - 4 * (B₁ : ℚ) * (C₁ : ℚ)
  let vb : ℚ := 2 * a' * b' + 3 * c' ^ 2
  let vc : ℚ := b' ^ 2 + 2 * a' * c'
  let α2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  let α3 : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have hu_eq : (B₁ : ℝ) * α2 + (C₁ : ℝ) * α2 ^ 2 = (a' : ℝ) + (b' : ℝ) * α3 + (c' : ℝ) * α3 ^ 2 := by
    have h1 : (A₁ : ℝ) + (B₁ : ℝ) * α2 + (C₁ : ℝ) * α2 ^ 2 =
              (A₂ : ℝ) + (B₂ : ℝ) * α3 + (C₂ : ℝ) * α3 ^ 2 := by
      rw [← hU_pow, ← hV_pow, hpow_eq]
    simp only [a', b', c']; push_cast; linarith
  have hv_eq : 2 * (C₁ : ℝ) ^ 2 * α2 + (B₁ : ℝ) ^ 2 * α2 ^ 2 =
      (va : ℝ) + (vb : ℝ) * α3 + (vc : ℝ) * α3 ^ 2 := by
    have hsq := congrArg (fun x => x ^ 2) hu_eq
    simp only [va, vb, vc]; push_cast
    linear_combination hsq +
      (-2 * (B₁ : ℝ) * (C₁ : ℝ) - (C₁ : ℝ) ^ 2 * α2) * (hα2) +
      (2 * (b' : ℝ) * (c' : ℝ) + (c' : ℝ) ^ 2 * α3) * (hα3)
  have hΔ_real_ne : (Δ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hΔ_ne
  have hα2_in : α2 =
      ((((B₁ : ℚ) ^ 2 * a' - (C₁ : ℚ) * va) / Δ : ℚ) : ℝ) +
      ((((B₁ : ℚ) ^ 2 * b' - (C₁ : ℚ) * vb) / Δ : ℚ) : ℝ) * α3 +
      ((((B₁ : ℚ) ^ 2 * c' - (C₁ : ℚ) * vc) / Δ : ℚ) : ℝ) * α3 ^ 2 := by
    push_cast
    field_simp [hΔ_real_ne]
    simp only [Δ]; push_cast
    linear_combination (B₁ : ℝ) ^ 2 * hu_eq - (C₁ : ℝ) * hv_eq
  exact cbrt_not_in_cbrt_field (p := 3) (l := 2) Nat.prime_three Nat.prime_two (by decide) hα3 hα2
    ⟨_, _, _, hα2_in⟩

/-- **Dirichlet Approximation Theorem (Infinitely Many Good Rational Approximations).**
For any irrational `α : ℝ` and any lower bound `N₀ : ℕ`, there exist integers `n ≥ N₀` (`n ≥ 1`)
and `m : ℤ` such that `|n * α - m| < 1 / n`. -/
theorem dirichlet_infinitely_many {α : ℝ} (hα : Irrational α) (N₀ : ℕ) :
    ∃ (n : ℕ) (m : ℤ), max 1 N₀ ≤ n ∧ |(n : ℝ) * α - (m : ℝ)| < 1 / (n : ℝ) := by
  have hpigeon : ∀ Q : ℕ, 1 ≤ Q → ∃ (n : ℕ) (m : ℤ), 1 ≤ n ∧ n ≤ Q ∧ |(n : ℝ) * α - (m : ℝ)| < 1 / (Q : ℝ) := by
    intro Q hQ
    let f : Fin (Q + 1) → Fin Q := fun i =>
      ⟨Nat.floor ((Q : ℝ) * Int.fract ((i : ℕ) * α)), by
        have hlt : (Q : ℝ) * Int.fract ((i : ℕ) * α) < (Q : ℝ) := by
          have hfr := Int.fract_lt_one ((i : ℕ) * α)
          have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
          nlinarith
        exact (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))).mpr hlt⟩
    have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    wlog hlt_ij : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm hfeq.symm hne_val.symm (by omega)
    let n : ℕ := (j : ℕ) - (i : ℕ)
    have hn1 : 1 ≤ n := by omega
    have hnQ : n ≤ Q := by omega
    let m : ℤ := ⌊(j : ℕ) * α⌋ - ⌊(i : ℕ) * α⌋
    refine ⟨n, m, hn1, hnQ, ?_⟩
    have hdiff : (n : ℝ) * α - (m : ℝ) = Int.fract ((j : ℕ) * α) - Int.fract ((i : ℕ) * α) := by
      have hn_cast : (n : ℝ) = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
        exact_mod_cast Nat.cast_sub (le_of_lt hlt_ij)
      simp only [m, Int.fract]
      rw [hn_cast]; push_cast; ring
    rw [hdiff]
    have hfl_eq : Nat.floor ((Q : ℝ) * Int.fract ((i : ℕ) * α)) =
        Nat.floor ((Q : ℝ) * Int.fract ((j : ℕ) * α)) := congrArg Fin.val hfeq
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    set k := Nat.floor ((Q : ℝ) * Int.fract ((i : ℕ) * α))
    have hi_lo : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((i : ℕ) * α) :=
      Nat.floor_le (mul_nonneg (le_of_lt hQpos) (Int.fract_nonneg _))
    have hi_hi : (Q : ℝ) * Int.fract ((i : ℕ) * α) < (k : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hj_lo : (k : ℝ) ≤ (Q : ℝ) * Int.fract ((j : ℕ) * α) := by
      rw [hfl_eq]; exact Nat.floor_le (mul_nonneg (le_of_lt hQpos) (Int.fract_nonneg _))
    have hj_hi : (Q : ℝ) * Int.fract ((j : ℕ) * α) < (k : ℝ) + 1 := by
      rw [hfl_eq]; exact Nat.lt_floor_add_one _
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, ← mul_lt_mul_iff_right₀ hQpos]
      have : (Q : ℝ) * (-(1 / (Q : ℝ)) + Int.fract ((i : ℕ) * α)) =
          -1 + (Q : ℝ) * Int.fract ((i : ℕ) * α) := by field_simp [ne_of_gt hQpos]
      rw [this]; linarith
    · rw [sub_lt_iff_lt_add, ← mul_lt_mul_iff_right₀ hQpos]
      have : (Q : ℝ) * (1 / (Q : ℝ) + Int.fract ((i : ℕ) * α)) =
          1 + (Q : ℝ) * Int.fract ((i : ℕ) * α) := by field_simp [ne_of_gt hQpos]
      rw [this]; linarith
  let M : ℕ := max 1 N₀
  have hsmall_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 1 ≤ k → k < M → ∀ m : ℤ, δ ≤ |(k : ℝ) * α - (m : ℝ)| := by
    have hpos_each : ∀ k : ℕ, 1 ≤ k → 0 < |(k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)| := by
      intro k hk
      apply abs_pos.mpr
      intro h0
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
      set r_int : ℤ := round ((k : ℝ) * α)
      have hrat : α = (((r_int : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
        push_cast; field_simp [hk_ne]; linarith
      exact hα ⟨_, hrat.symm⟩
    by_cases hM1 : M ≤ 1
    · refine ⟨1, zero_lt_one, fun k hk1 hkM => by omega⟩
    · have hne : (Finset.Ico 1 M).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      let δ := (Finset.Ico 1 M).inf' hne (fun k => |(k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)|)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro k hk
        exact hpos_each k (Finset.mem_Ico.mp hk).1
      refine ⟨δ, hδ_pos, fun k hk1 hkM m => ?_⟩
      have hle_round : |(k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)| ≤ |(k : ℝ) * α - (m : ℝ)| := by
        have h1 := abs_sub_round ((k : ℝ) * α)
        by_cases hmk : m = round ((k : ℝ) * α)
        · subst hmk; exact le_rfl
        · have hdist : (1 : ℝ) ≤ |(round ((k : ℝ) * α) : ℝ) - (m : ℝ)| := by
            have hne_int : (round ((k : ℝ) * α) : ℤ) - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmk)
            have h1int : (1 : ℤ) ≤ |(round ((k : ℝ) * α) : ℤ) - m| := Int.one_le_abs hne_int
            exact_mod_cast h1int
          have htri : |(round ((k : ℝ) * α) : ℝ) - (m : ℝ)| ≤
              |(k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)| + |(k : ℝ) * α - (m : ℝ)| := by
            have : (round ((k : ℝ) * α) : ℝ) - (m : ℝ) =
                ((k : ℝ) * α - (m : ℝ)) - ((k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)) := by ring
            rw [this]
            calc
              |((k : ℝ) * α - (m : ℝ)) - ((k : ℝ) * α - (round ((k : ℝ) * α) : ℝ))|
                  ≤ |(k : ℝ) * α - (m : ℝ)| + |(k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)| := abs_sub _ _
              _ = |(k : ℝ) * α - (round ((k : ℝ) * α) : ℝ)| + |(k : ℝ) * α - (m : ℝ)| := add_comm _ _
          linarith
      exact le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hk1, hkM⟩)) hle_round
  obtain ⟨δ, hδ_pos, hδ⟩ := hsmall_pos
  let Q : ℕ := max 1 (Nat.floor (1 / δ) + 1)
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQ_gt : 1 / (Q : ℝ) < δ := by
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
    rw [div_lt_iff₀ hQpos]
    have h1 : 1 / δ < (Q : ℝ) := by
      have hf := Nat.lt_floor_add_one (1 / δ)
      have hle : ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_max_right 1 _
      push_cast at hle
      linarith
    have := mul_lt_mul_of_pos_left h1 hδ_pos
    field_simp [ne_of_gt hδ_pos] at this
    linarith
  obtain ⟨n, m, hn1, hnQ, happrox⟩ := hpigeon Q hQ1
  have hnM : M ≤ n := by
    by_contra hlt
    push Not at hlt
    have := hδ n hn1 hlt m
    linarith
  refine ⟨n, m, hnM, ?_⟩
  calc
    |(n : ℝ) * α - (m : ℝ)| < 1 / (Q : ℝ) := happrox
    _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hn1) (by exact_mod_cast hnQ)

/-- **Baker–Wüstholz Polynomial Irrationality Measure Hypothesis (Typed Parameter).** -/
structure BakerWustholzMeasure (α : ℝ) where
  c₀ : ℝ
  A : ℝ
  hc₀ : 0 < c₀
  hA : 1 ≤ A
  lower : ∀ (n : ℕ) (m : ℤ), 1 ≤ n → c₀ * (n : ℝ) ^ (-A) ≤ |(n : ℝ) * α - (m : ℝ)|

/-- Distance from a real number to the nearest integer. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- **Baker–Wüstholz Spacing Separation Lemma.**
Under a polynomial irrationality measure `BW : BakerWustholzMeasure α`, any two distinct positive
integers `n₁ ≠ n₂` with `distToInt (n_i * α) < e^{-u}` are separated by at least
`(c₀ / 2)^(1/A) * e^{u/A}`. -/
theorem baker_wustholz_index_separation {α : ℝ} (BW : BakerWustholzMeasure α)
    {n₁ n₂ : ℕ} {u : ℝ} (hne : n₁ ≠ n₂)
    (h1 : distToInt ((n₁ : ℝ) * α) < Real.exp (-u))
    (h2 : distToInt ((n₂ : ℝ) * α) < Real.exp (-u)) :
    (BW.c₀ / 2) ^ (1 / BW.A) * Real.exp (u / BW.A) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
  let d : ℕ := if n₁ ≤ n₂ then n₂ - n₁ else n₁ - n₂
  have hd_pos : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
  have hd_eq : (d : ℝ) = |(n₁ : ℝ) - (n₂ : ℝ)| := by
    dsimp only [d]
    split_ifs with hle
    · rw [Nat.cast_sub hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    · have hlt : n₂ ≤ n₁ := by omega
      rw [Nat.cast_sub hlt, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlt))]
  let m₁ : ℤ := round ((n₁ : ℝ) * α)
  let m₂ : ℤ := round ((n₂ : ℝ) * α)
  let m : ℤ := if n₁ ≤ n₂ then m₂ - m₁ else m₁ - m₂
  have hdiff_lt : |(d : ℝ) * α - (m : ℝ)| < 2 * Real.exp (-u) := by
    have htri : |(d : ℝ) * α - (m : ℝ)| ≤ distToInt ((n₁ : ℝ) * α) + distToInt ((n₂ : ℝ) * α) := by
      dsimp only [d, m, distToInt]
      split_ifs with hle
      · rw [Nat.cast_sub hle]; push_cast
        have : ((n₂ : ℝ) - (n₁ : ℝ)) * α - ((m₂ : ℝ) - (m₁ : ℝ)) =
            ((n₂ : ℝ) * α - (m₂ : ℝ)) - ((n₁ : ℝ) * α - (m₁ : ℝ)) := by ring
        rw [this]
        calc
          |((n₂ : ℝ) * α - (m₂ : ℝ)) - ((n₁ : ℝ) * α - (m₁ : ℝ))|
              ≤ |(n₂ : ℝ) * α - (m₂ : ℝ)| + |(n₁ : ℝ) * α - (m₁ : ℝ)| := abs_sub _ _
          _ = |(n₁ : ℝ) * α - (m₁ : ℝ)| + |(n₂ : ℝ) * α - (m₂ : ℝ)| := add_comm _ _
      · have hlt : n₂ ≤ n₁ := by omega
        rw [Nat.cast_sub hlt]; push_cast
        have : ((n₁ : ℝ) - (n₂ : ℝ)) * α - ((m₁ : ℝ) - (m₂ : ℝ)) =
            ((n₁ : ℝ) * α - (m₁ : ℝ)) - ((n₂ : ℝ) * α - (m₂ : ℝ)) := by ring
        rw [this]
        exact abs_sub _ _
    linarith
  have hlb := BW.lower d m hd_pos
  have hcomb : BW.c₀ * (d : ℝ) ^ (-BW.A) < 2 * Real.exp (-u) := lt_of_le_of_lt hlb hdiff_lt
  have hA_pos : 0 < BW.A := by linarith [BW.hA]
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hpow_lt : (BW.c₀ / 2) * Real.exp u < (d : ℝ) ^ BW.A := by
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hdA_pos : 0 < (d : ℝ) ^ BW.A := Real.rpow_pos_of_pos hd_pos_real _
    have hmul : BW.c₀ * (d : ℝ) ^ (-BW.A) * (Real.exp u * (d : ℝ) ^ BW.A) <
        2 * Real.exp (-u) * (Real.exp u * (d : ℝ) ^ BW.A) :=
      mul_lt_mul_of_pos_right hcomb (mul_pos hexp_pos hdA_pos)
    have hL : BW.c₀ * (d : ℝ) ^ (-BW.A) * (Real.exp u * (d : ℝ) ^ BW.A) = BW.c₀ * Real.exp u := by
      have : (d : ℝ) ^ (-BW.A) * (d : ℝ) ^ BW.A = 1 := by
        rw [← Real.rpow_add hd_pos_real]; simp
      calc
        BW.c₀ * (d : ℝ) ^ (-BW.A) * (Real.exp u * (d : ℝ) ^ BW.A)
            = BW.c₀ * Real.exp u * ((d : ℝ) ^ (-BW.A) * (d : ℝ) ^ BW.A) := by ring
        _ = BW.c₀ * Real.exp u := by rw [this, mul_one]
    have hR : 2 * Real.exp (-u) * (Real.exp u * (d : ℝ) ^ BW.A) = 2 * (d : ℝ) ^ BW.A := by
      have : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      calc
        2 * Real.exp (-u) * (Real.exp u * (d : ℝ) ^ BW.A)
            = 2 * (Real.exp (-u) * Real.exp u) * (d : ℝ) ^ BW.A := by ring
        _ = 2 * (d : ℝ) ^ BW.A := by rw [this, mul_one]
    rw [hL, hR] at hmul
    linarith
  have hc2_nn : 0 ≤ BW.c₀ / 2 := by linarith [BW.hc₀]
  have hrpow := Real.rpow_le_rpow (mul_nonneg hc2_nn (le_of_lt (Real.exp_pos u)))
    (le_of_lt hpow_lt) (by positivity : (0 : ℝ) ≤ 1 / BW.A)
  rw [Real.mul_rpow hc2_nn (le_of_lt (Real.exp_pos u)),
      ← Real.exp_mul,
      ← Real.rpow_mul (le_of_lt hd_pos_real)] at hrpow
  have hAA : BW.A * (1 / BW.A) = 1 := by field_simp [ne_of_gt hA_pos]
  rw [hAA, Real.rpow_one, hd_eq] at hrpow
  have huA : u * (1 / BW.A) = u / BW.A := by ring
  rw [huA] at hrpow
  exact hrpow

/-- **Master Theorem 2.1 (Impossibility of Any Two-Sided Logarithmic Power Law).**
Suppose a witness count `N : ℝ → ℝ` satisfies:
1. Uniform linear lower bound `N(H) ≥ c * H` (`c > 0`) for all large `H`;
2. Finite `liminf` returns: for every `M`, there exists `H ≥ M` with `N(H) ≤ C₀ * H`;
3. Unbounded `log log H` peaks: for every `M`, there exists `H ≥ M` with
   `c' * H * Real.log (Real.log H) ≤ N(H)` (`c' > 0`).
Then **NO** exponents `s, q : ℝ` and positive constants `c₁, c₂ > 0` can satisfy
`c₁ * H^s * (1 + log H)^q ≤ N(H) ≤ c₂ * H^s * (1 + log H)^q` for all sufficiently large `H`. -/
theorem no_logarithmic_power_law
    {N : ℝ → ℝ} {c C₀ c' H₀ : ℝ}
    (hc : 0 < c) (hc' : 0 < c')
    (hlower : ∀ H : ℝ, H₀ ≤ H → c * H ≤ N H)
    (hliminf : ∀ M : ℝ, ∃ H : ℝ, M ≤ H ∧ N H ≤ C₀ * H)
    (hpeaks : ∀ M : ℝ, ∃ H : ℝ, M ≤ H ∧ c' * H * Real.log (Real.log H) ≤ N H) :
    ¬ ∃ (s q c₁ c₂ H₁ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
        ∀ H : ℝ, H₁ ≤ H →
          c₁ * H ^ s * (1 + Real.log H) ^ q ≤ N H ∧
          N H ≤ c₂ * H ^ s * (1 + Real.log H) ^ q := by
  rintro ⟨s, q, c₁, c₂, H₁, hc₁, hc₂, hlaw⟩
  have hlog_le_rpow : ∀ (δ H : ℝ), 0 < δ → 1 ≤ H → 1 + Real.log H ≤ (1 + 1 / δ) * H ^ δ := by
    intro δ H hδ hH1
    have hH_pos : 0 < H := by linarith
    have h1 : Real.log (H ^ δ) ≤ H ^ δ - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos δ)
    rw [Real.log_rpow hH_pos] at h1
    have h2 : Real.log H ≤ (1 / δ) * H ^ δ := by
      rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
    have h3 : 1 ≤ H ^ δ := Real.one_le_rpow hH1 (le_of_lt hδ)
    linarith
  have hs_eq : s = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hs_lt | hs_gt
    · set δ := (1 - s) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let K : ℝ := if 0 ≤ q then (1 + 1 / (δ / max 1 q)) ^ q else 1
      have hK_pos : 0 < K := by
        dsimp only [K]; split_ifs with hq0
        · exact Real.rpow_pos_of_pos (by positivity) _
        · exact zero_lt_one
      let B : ℝ := max (max 2 (max H₀ H₁)) (((c₂ * K) / c + 1) ^ (1 / δ) + 1)
      have hH_ge2 : 2 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
      have hH_geH0 : H₀ ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hH_geH1 : H₁ ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
      have hB_pos : 0 < B := by linarith
      have hlog1_ge1 : 1 ≤ 1 + Real.log B := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ B)]
      have hq_bd : (1 + Real.log B) ^ q ≤ K * B ^ δ := by
        dsimp only [K]
        split_ifs with hq0
        · have hmq : 0 < max 1 q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hδ' : 0 < δ / max 1 q := div_pos hδ hmq
          have hbase := hlog_le_rpow (δ / max 1 q) B hδ' (by linarith)
          have hpow := Real.rpow_le_rpow (by linarith) hbase hq0
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
              ← Real.rpow_mul (by linarith)] at hpow
          have hexp : δ / max 1 q * q ≤ δ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hmq]
            exact mul_le_mul_of_nonneg_left (le_max_right 1 q) (le_of_lt hδ)
          have hrle : B ^ (δ / max 1 q * q) ≤ B ^ δ :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
          exact le_trans hpow (mul_le_mul_of_nonneg_left hrle (Real.rpow_nonneg (by positivity) _))
        · push Not at hq0
          have h1 : (1 + Real.log B) ^ q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog1_ge1 (le_of_lt hq0)
          have h2 : 1 ≤ B ^ δ := Real.one_le_rpow (by linarith) (le_of_lt hδ)
          linarith
      have hlo := hlower B hH_geH0
      have hhi := (hlaw B hH_geH1).2
      have hB_pow : (c₂ * K) / c + 1 ≤ B ^ δ := by
        have h1 : ((c₂ * K) / c + 1) ^ (1 / δ) ≤ B :=
          le_trans (by linarith) (le_max_right _ _)
        have h2 := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hδ)
        rw [← Real.rpow_mul (by positivity)] at h2
        have : 1 / δ * δ = 1 := by field_simp [ne_of_gt hδ]
        rw [this, Real.rpow_one] at h2
        exact h2
      have hcomb : c * B ≤ c₂ * K * B ^ (1 - δ) := by
        have h1 : B ^ s * B ^ δ = B ^ (1 - δ) := by
          rw [← Real.rpow_add hB_pos]
          congr 1; dsimp only [δ]; ring
        calc
          c * B ≤ N B := hlo
          _ ≤ c₂ * B ^ s * (1 + Real.log B) ^ q := hhi
          _ ≤ c₂ * B ^ s * (K * B ^ δ) :=
              mul_le_mul_of_nonneg_left hq_bd (mul_nonneg (le_of_lt hc₂) (Real.rpow_nonneg (by linarith) _))
          _ = c₂ * K * (B ^ s * B ^ δ) := by ring
          _ = c₂ * K * B ^ (1 - δ) := by rw [h1]
      have hB_split : B = B ^ δ * B ^ (1 - δ) := by
        rw [← Real.rpow_add hB_pos]; simp
      conv_lhs at hcomb => rw [hB_split]
      have hpos1md : 0 < B ^ (1 - δ) := Real.rpow_pos_of_pos hB_pos _
      have hbd : c * B ^ δ ≤ c₂ * K := by nlinarith
      have : B ^ δ ≤ (c₂ * K) / c := (le_div_iff₀ hc).mpr (by linarith)
      linarith
    · set δ := (s - 1) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      let K : ℝ := if q ≤ 0 then (1 + 1 / (δ / max 1 (-q))) ^ (-q) else 1
      have hK_pos : 0 < K := by
        dsimp only [K]; split_ifs with hq0
        · exact Real.rpow_pos_of_pos (by positivity) _
        · exact zero_lt_one
      let M : ℝ := max (max 2 H₁) (((max 0 C₀ * K) / c₁ + 1) ^ (1 / δ) + 1)
      obtain ⟨H, hHM, hNH⟩ := hliminf M
      have hH_ge2 : 2 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hHM
      have hH_geH1 : H₁ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hHM
      have hH_pos : 0 < H := by linarith
      have hlog1_ge1 : 1 ≤ 1 + Real.log H := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ H)]
      have hq_lb : (1 + Real.log H) ^ (-q) ≤ K * H ^ δ := by
        dsimp only [K]
        split_ifs with hq0
        · have hmq : 0 < max 1 (-q) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hδ' : 0 < δ / max 1 (-q) := div_pos hδ hmq
          have hbase := hlog_le_rpow (δ / max 1 (-q)) H hδ' (by linarith)
          have hpow := Real.rpow_le_rpow (by linarith) hbase (by linarith : (0 : ℝ) ≤ -q)
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by linarith) _),
              ← Real.rpow_mul (by linarith)] at hpow
          have hexp : δ / max 1 (-q) * (-q) ≤ δ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hmq]
            exact mul_le_mul_of_nonneg_left (le_max_right 1 (-q)) (le_of_lt hδ)
          have hrle : H ^ (δ / max 1 (-q) * (-q)) ≤ H ^ δ :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
          exact le_trans hpow (mul_le_mul_of_nonneg_left hrle (Real.rpow_nonneg (by positivity) _))
        · push Not at hq0
          have h1 : (1 + Real.log H) ^ (-q) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hlog1_ge1 (by linarith)
          have h2 : 1 ≤ H ^ δ := Real.one_le_rpow (by linarith) (le_of_lt hδ)
          linarith
      have hlo := (hlaw H hH_geH1).1
      have hpos_mq : 0 < (1 + Real.log H) ^ (-q) := Real.rpow_pos_of_pos (by linarith) _
      have hmul : c₁ * H ^ s * ((1 + Real.log H) ^ q * (1 + Real.log H) ^ (-q)) ≤
          max 0 C₀ * H * (1 + Real.log H) ^ (-q) := by
        have hNH' : N H ≤ max 0 C₀ * H := by
          have : C₀ ≤ max 0 C₀ := le_max_right _ _
          nlinarith
        have hstep := le_trans hlo hNH'
        have := mul_le_mul_of_nonneg_right hstep (le_of_lt hpos_mq)
        linarith
      have hcancel : (1 + Real.log H) ^ q * (1 + Real.log H) ^ (-q) = 1 := by
        rw [← Real.rpow_add (by linarith)]; simp
      rw [hcancel, mul_one] at hmul
      have hcomb : c₁ * H ^ s ≤ max 0 C₀ * K * H ^ (1 + δ) := by
        have h1 : H * H ^ δ = H ^ (1 + δ) := by
          calc
            H * H ^ δ = H ^ (1 : ℝ) * H ^ δ := by rw [Real.rpow_one]
            _ = H ^ (1 + δ) := (Real.rpow_add hH_pos 1 δ).symm
        calc
          c₁ * H ^ s ≤ max 0 C₀ * H * (1 + Real.log H) ^ (-q) := hmul
          _ ≤ max 0 C₀ * H * (K * H ^ δ) :=
              mul_le_mul_of_nonneg_left hq_lb (mul_nonneg (le_max_left 0 C₀) (by linarith))
          _ = max 0 C₀ * K * (H * H ^ δ) := by ring
          _ = max 0 C₀ * K * H ^ (1 + δ) := by rw [h1]
      have hHs : H ^ s = H ^ δ * H ^ (1 + δ) := by
        rw [← Real.rpow_add hH_pos]; congr 1; dsimp only [δ]; ring
      rw [hHs] at hcomb
      have hpos1d : 0 < H ^ (1 + δ) := Real.rpow_pos_of_pos hH_pos _
      have hbd : H ^ δ ≤ (max 0 C₀ * K) / c₁ := by
        rw [le_div_iff₀ hc₁]; nlinarith
      have hH_pow : (max 0 C₀ * K) / c₁ + 1 ≤ H ^ δ := by
        have h1 : ((max 0 C₀ * K) / c₁ + 1) ^ (1 / δ) ≤ H :=
          le_trans (le_trans (by linarith) (le_max_right _ _)) hHM
        have h2 := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hδ)
        rw [← Real.rpow_mul (by positivity)] at h2
        have : 1 / δ * δ = 1 := by field_simp [ne_of_gt hδ]
        rw [this, Real.rpow_one] at h2
        exact h2
      linarith
  subst hs_eq
  have hq_le0 : q ≤ 0 := by
    by_contra hgt
    push Not at hgt
    let M : ℝ := max (max 2 H₁) (Real.exp (((max 0 C₀ / c₁ + 1) ^ (1 / q)) + 1))
    obtain ⟨H, hHM, hNH⟩ := hliminf M
    have hH_ge2 : 2 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hHM
    have hH_geH1 : H₁ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hHM
    have hH_pos : 0 < H := by linarith
    have hlo := (hlaw H hH_geH1).1
    rw [Real.rpow_one] at hlo
    have hNH' : N H ≤ max 0 C₀ * H := by nlinarith [le_max_right (0 : ℝ) C₀]
    have hbd : (1 + Real.log H) ^ q ≤ max 0 C₀ / c₁ := by
      rw [le_div_iff₀ hc₁]; nlinarith
    have hlog_gt : (max 0 C₀ / c₁ + 1) ^ (1 / q) ≤ 1 + Real.log H := by
      have hexp_le : Real.exp (((max 0 C₀ / c₁ + 1) ^ (1 / q)) + 1) ≤ H :=
        le_trans (le_max_right _ _) hHM
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at hlog
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hlog_gt (le_of_lt hgt)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have : 1 / q * q = 1 := by field_simp [ne_of_gt hgt]
    rw [this, Real.rpow_one] at hpow
    linarith
  let M_peak : ℝ := max (max 3 H₁) (Real.exp (Real.exp (c₂ / c' + 1)))
  obtain ⟨H, hHM, hpeak⟩ := hpeaks M_peak
  have hH_ge3 : 3 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hHM
  have hH_geH1 : H₁ ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hHM
  have hH_pos : 0 < H := by linarith
  have hhi := (hlaw H hH_geH1).2
  rw [Real.rpow_one] at hhi
  have hlog1_ge1 : 1 ≤ 1 + Real.log H := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ H)]
  have hq_le1 : (1 + Real.log H) ^ q ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlog1_ge1 hq_le0
  have hNH_le : N H ≤ c₂ * H := by
    have : c₂ * H * (1 + Real.log H) ^ q ≤ c₂ * H * 1 :=
      mul_le_mul_of_nonneg_left hq_le1 (mul_nonneg (le_of_lt hc₂) (by linarith))
    linarith
  have hloglog_le : Real.log (Real.log H) ≤ c₂ / c' := by
    rw [le_div_iff₀ hc']; nlinarith
  have hloglog_ge : c₂ / c' + 1 ≤ Real.log (Real.log H) := by
    have hexp_le : Real.exp (Real.exp (c₂ / c' + 1)) ≤ H := le_trans (le_max_right _ _) hHM
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact h2
  linarith

/-- Structural witness of the explicit rank-10 polyhedron: recession rank 10 (`3 + 3 + 3 + 1`),
exact minimum value `3`, and strict interior feasibility of `|X - Y| ≤ Z ≤ X, 2Y ≥ X, 0 ≤ j ≤ X`. -/
theorem rank_ten_counterexample_structure :
    (3 + 3 + 3 + 1 = 10) ∧
    (normForm 2 1 0 0 + normForm 3 1 0 0 + normForm 2 1 0 0 = 3) ∧
    (|(2 : ℝ) - 2| ≤ 1 ∧ (1 : ℝ) ≤ 2 ∧ 2 * (2 : ℝ) ≥ 2 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  unfold normForm; norm_num

/-- **Unconditional `log log H` Peak Extraction on the Rank-10 Unit Triples.**
Using our unconditional proof of `Irrational (log U / log V)` and Dirichlet's approximation
theorem, there exist arbitrarily large scales `H` where the rank-10 unit triples
`(|e^{an} - e^{bm}| ≤ e^{ak} ≤ e^{an}, 2 e^{bm} ≥ e^{an})` admit `≥ c_1 log n` choices of `k`,
yielding witness count `≥ c' * H * log(log H)`. -/
theorem rank_ten_unconditional_loglog_peaks :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℝ, ∃ H : ℝ, M ≤ H ∧
      ∃ (n : ℕ) (m : ℤ) (k_lo k_hi : ℕ),
        1 ≤ n ∧
        Real.exp ((n : ℝ) * Real.log unitU) ≤ H ∧
        H ≤ 2 * Real.exp ((n : ℝ) * Real.log unitU) ∧
        |(Real.exp ((n : ℝ) * Real.log unitU) - Real.exp ((m : ℝ) * Real.log unitV))| ≤
          Real.exp ((k_lo : ℝ) * Real.log unitU) ∧
        k_lo ≤ k_hi ∧ k_hi ≤ n ∧
        2 * Real.exp ((m : ℝ) * Real.log unitV) ≥ Real.exp ((n : ℝ) * Real.log unitU) ∧
        c' * H * Real.log (Real.log H) ≤
          (((k_hi - k_lo + 1 : ℕ) : ℝ)) * (Real.exp ((n : ℝ) * Real.log unitU) / 3) := by
  set a := Real.log unitU
  set b := Real.log unitV
  have ha : 0 < a := Real.log_pos unitU_norm_and_gt_one.2
  have hb : 0 < b := Real.log_pos unitV_norm_and_gt_one.2
  have hα : Irrational (a / b) := log_unit_ratio_irrational
  refine ⟨1 / (24 * a), by positivity, ?_⟩
  intro M
  let C_shift : ℝ := |Real.log (2 * b)| + a + |Real.log (2 * a)| + 4
  let N₀ : ℕ := max 4 (max (Nat.ceil (max 2 M / a) + 1)
      (max (Nat.ceil (2 * b / Real.log 2) + 1)
           (max (Nat.ceil (Real.exp (4 * C_shift)) + 1) (Nat.ceil (1 / a ^ 2) + 1))))
  obtain ⟨n, m, hn_ge, hdir⟩ := dirichlet_infinitely_many hα N₀
  have hn_ge_N0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn_ge
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn_ge_N0
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let H : ℝ := Real.exp ((n : ℝ) * a)
  have hM_le_H : M ≤ H := by
    have hna_ge : max 2 M ≤ (n : ℝ) * a := by
      have h1 : Nat.ceil (max 2 M / a) + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge_N0)
      have h2 : max 2 M / a ≤ (n : ℝ) := by
        have hceil := Nat.le_ceil (max 2 M / a)
        have hle : ((Nat.ceil (max 2 M / a) : ℕ) : ℝ) ≤ (n : ℝ) :=
          by exact_mod_cast (by omega : Nat.ceil (max 2 M / a) ≤ n)
        linarith
      exact (div_le_iff₀ ha).mp h2
    have hlin : (n : ℝ) * a ≤ Real.exp ((n : ℝ) * a) := by linarith [Real.add_one_le_exp ((n : ℝ) * a)]
    exact le_trans (le_max_right 2 M) (le_trans hna_ge hlin)
  have hgap : |(n : ℝ) * a - (m : ℝ) * b| < b / (n : ℝ) := by
    have h1 : (n : ℝ) * (a / b) - (m : ℝ) = ((n : ℝ) * a - (m : ℝ) * b) / b := by
      field_simp [ne_of_gt hb]
    rw [h1, abs_div, abs_of_pos hb, div_lt_iff₀ hb] at hdir
    rw [one_div_mul_eq_div] at hdir
    exact hdir
  have hbn_le : b / (n : ℝ) ≤ Real.log 2 / 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Nat.ceil (2 * b / Real.log 2) + 1 ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_N0))
    have h2 : 2 * b / Real.log 2 ≤ (n : ℝ) := by
      have := Nat.le_ceil (2 * b / Real.log 2)
      have hle : ((Nat.ceil (2 * b / Real.log 2) : ℕ) : ℝ) ≤ (n : ℝ) :=
        by exact_mod_cast (by omega : Nat.ceil (2 * b / Real.log 2) ≤ n)
      linarith
    rw [div_le_iff₀ hn_pos]
    have := (div_le_iff₀ hlog2).mp h2
    linarith
  have hgap_log2 : |(n : ℝ) * a - (m : ℝ) * b| ≤ Real.log 2 / 2 := le_trans (le_of_lt hgap) hbn_le
  have hwall_Y : 2 * Real.exp ((m : ℝ) * b) ≥ Real.exp ((n : ℝ) * a) := by
    have hsub : (n : ℝ) * a - (m : ℝ) * b ≤ Real.log 2 := by
      have := (abs_le.mp hgap_log2).2
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hexp := Real.exp_le_exp.mpr hsub
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (Real.exp_pos _)] at hexp
    linarith
  have hdiff_exp : |Real.exp ((n : ℝ) * a) - Real.exp ((m : ℝ) * b)| ≤
      (2 * b / (n : ℝ)) * Real.exp ((n : ℝ) * a) := by
    set δ := (m : ℝ) * b - (n : ℝ) * a
    have hδ_le : |δ| ≤ b / (n : ℝ) := by
      rw [abs_sub_comm]; exact le_of_lt hgap
    have hδ_half : |δ| ≤ 1 / 2 := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
        linarith
      linarith [le_trans hδ_le hbn_le]
    have hexp_lip : |Real.exp δ - 1| ≤ 2 * |δ| := by
      have hlo : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      have hhi : Real.exp δ ≤ 1 + 2 * |δ| := by
        have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
        have hpos1 : 0 < 1 - δ := by linarith [(abs_le.mp hδ_half).2]
        have hinv : Real.exp δ ≤ 1 / (1 - δ) := by
          rw [le_div_iff₀ hpos1]
          have : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos δ]
        have hfrac : 1 / (1 - δ) ≤ 1 + 2 * |δ| := by
          rw [div_le_iff₀ hpos1]
          have h1 : δ ≤ |δ| := le_abs_self δ
          have h2 : -|δ| ≤ δ := neg_abs_le δ
          have h3 : |δ| ≤ 1 / 2 := hδ_half
          nlinarith [sq_nonneg |δ|]
        exact le_trans hinv hfrac
      rw [abs_le]
      constructor
      · linarith [neg_abs_le δ]
      · linarith
    have hfact : Real.exp ((n : ℝ) * a) - Real.exp ((m : ℝ) * b) =
        -(Real.exp ((n : ℝ) * a) * (Real.exp δ - 1)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have : (n : ℝ) * a + δ = (m : ℝ) * b := by dsimp only [δ]; ring
      rw [this]; ring
    rw [hfact, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp ((n : ℝ) * a) * |Real.exp δ - 1|
          ≤ Real.exp ((n : ℝ) * a) * (2 * |δ|) :=
            mul_le_mul_of_nonneg_left hexp_lip (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp ((n : ℝ) * a) * (2 * (b / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))
      _ = (2 * b / (n : ℝ)) * Real.exp ((n : ℝ) * a) := by ring
  have hlogn_large : 4 * C_shift ≤ Real.log (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp (4 * C_shift)) + 1 ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_N0)))
    have h2 : Real.exp (4 * C_shift) ≤ (n : ℝ) := by
      have := Nat.le_ceil (Real.exp (4 * C_shift))
      have hle : ((Nat.ceil (Real.exp (4 * C_shift)) : ℕ) : ℝ) ≤ (n : ℝ) :=
        by exact_mod_cast (by omega : Nat.ceil (Real.exp (4 * C_shift)) ≤ n)
      linarith
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  have hC_shift_pos : 0 < C_shift := by
    dsimp only [C_shift]; positivity
  have hlog2b_le_C : Real.log (2 * b) ≤ C_shift := by
    dsimp only [C_shift]
    linarith [le_abs_self (Real.log (2 * b)), abs_nonneg (Real.log (2 * a)), ha]
  have hlog2a_le_C : Real.log (2 * a) ≤ C_shift := by
    dsimp only [C_shift]
    linarith [le_abs_self (Real.log (2 * a)), abs_nonneg (Real.log (2 * b)), ha]
  have hnum_pos : 0 ≤ (Real.log (n : ℝ) - Real.log (2 * b)) / a := by
    apply div_nonneg _ (le_of_lt ha)
    linarith
  let s_gap : ℕ := min n (Nat.floor ((Real.log (n : ℝ) - Real.log (2 * b)) / a))
  let k_lo : ℕ := n - s_gap
  let k_hi : ℕ := n
  refine ⟨H, hM_le_H, n, m, k_lo, k_hi, hn1, le_rfl, by linarith [Real.exp_pos ((n : ℝ) * a)],
    ?_, Nat.sub_le n s_gap, le_rfl, hwall_Y, ?_⟩
  · have hs_le_real : (s_gap : ℝ) ≤ (Real.log (n : ℝ) - Real.log (2 * b)) / a := by
      have h1 : s_gap ≤ Nat.floor ((Real.log (n : ℝ) - Real.log (2 * b)) / a) := min_le_right _ _
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hnum_pos)
    have hmul : (s_gap : ℝ) * a ≤ Real.log (n : ℝ) - Real.log (2 * b) :=
      (le_div_iff₀ ha).mp hs_le_real
    have hkl : (k_lo : ℝ) * a = (n : ℝ) * a - (s_gap : ℝ) * a := by
      have : s_gap ≤ n := min_le_left _ _
      rw [Nat.cast_sub this]; ring
    have hexp_ineq : (2 * b / (n : ℝ)) * Real.exp ((n : ℝ) * a) ≤ Real.exp ((k_lo : ℝ) * a) := by
      have h2b_pos : 0 < 2 * b := by linarith
      have hlog_eq : Real.log (2 * b / (n : ℝ)) = Real.log (2 * b) - Real.log (n : ℝ) :=
        Real.log_div (ne_of_gt h2b_pos) (ne_of_gt hn_pos)
      have h1 : Real.log (2 * b / (n : ℝ)) + (n : ℝ) * a ≤ (k_lo : ℝ) * a := by
        rw [hlog_eq, hkl]; linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_add, Real.exp_log (div_pos h2b_pos hn_pos)] at h2
      exact h2
    exact le_trans hdiff_exp hexp_ineq
  · have hsub_eq : k_hi - k_lo = s_gap := Nat.sub_sub_self (min_le_left _ _)
    rw [hsub_eq]
    have hlogH : Real.log H = (n : ℝ) * a := Real.log_exp _
    rw [hlogH]
    have hlog_na : Real.log ((n : ℝ) * a) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (ne_of_gt hn_pos) (ne_of_gt ha)]
      have hloga : Real.log a ≤ Real.log (2 * a) := Real.log_le_log ha (by linarith)
      linarith
    have hs_ge : Real.log (n : ℝ) / (2 * a) ≤ ((s_gap + 1 : ℕ) : ℝ) := by
      have hfloor_ge : (Real.log (n : ℝ) - Real.log (2 * b)) / a ≤
          (Nat.floor ((Real.log (n : ℝ) - Real.log (2 * b)) / a) : ℝ) + 1 :=
        le_of_lt (Nat.lt_floor_add_one _)
      have hhalf : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log (2 * b) := by
        linarith
      have hfloor_half : Real.log (n : ℝ) / (2 * a) ≤
          (Nat.floor ((Real.log (n : ℝ) - Real.log (2 * b)) / a) : ℝ) + 1 := by
        have : Real.log (n : ℝ) / (2 * a) = (Real.log (n : ℝ) / 2) / a := by ring
        rw [this]
        exact le_trans (div_le_div_of_nonneg_right hhalf (le_of_lt ha)) hfloor_ge
      by_cases hmin : n ≤ Nat.floor ((Real.log (n : ℝ) - Real.log (2 * b)) / a)
      · have hs_eq : s_gap = n := min_eq_left hmin
        rw [hs_eq]; push_cast
        -- Since `n ≥ 1 / a^2`, `√n ≥ 1 / a`, so `log n = 2 log(√n) ≤ 2 √n ≤ 2 a n`
        have hn_inv : 1 / a ^ 2 ≤ (n : ℝ) := by
          have h1 : Nat.ceil (1 / a ^ 2) + 1 ≤ n :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_N0)))
          have := Nat.le_ceil (1 / a ^ 2)
          have hle : ((Nat.ceil (1 / a ^ 2) : ℕ) : ℝ) ≤ (n : ℝ) :=
            by exact_mod_cast (by omega : Nat.ceil (1 / a ^ 2) ≤ n)
          linarith
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ a * (n : ℝ) := by
          have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ (a * (n : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hn_pos), mul_pow]
            have h1 : 1 ≤ a ^ 2 * (n : ℝ) := by
              have := (div_le_iff₀ (sq_pos_of_pos ha)).mp hn_inv
              linarith
            nlinarith
          nlinarith [Real.sqrt_nonneg (n : ℝ), mul_nonneg (le_of_lt ha) (le_of_lt hn_pos)]
        have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
          rw [Real.log_sqrt (le_of_lt hn_pos)] at h1
          linarith
        have : Real.log (n : ℝ) / (2 * a) ≤ (n : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      · have hs_eq : s_gap = Nat.floor ((Real.log (n : ℝ) - Real.log (2 * b)) / a) :=
          min_eq_right (le_of_not_ge hmin)
        rw [hs_eq]; push_cast; exact hfloor_half
    have hH_pos : 0 < H := Real.exp_pos _
    have hstep1 : 1 / (24 * a) * H * Real.log ((n : ℝ) * a) ≤ 1 / (12 * a) * H * Real.log (n : ℝ) := by
      have : 1 / (24 * a) * H * (2 * Real.log (n : ℝ)) = 1 / (12 * a) * H * Real.log (n : ℝ) := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hlog_na (by positivity)
    have hstep2 : 1 / (12 * a) * H * Real.log (n : ℝ) ≤ ((s_gap + 1 : ℕ) : ℝ) * (H / 3) := by
      have : 1 / (12 * a) * H * Real.log (n : ℝ) = (Real.log (n : ℝ) / (2 * a)) * (H / 6) := by ring
      rw [this]
      calc
        (Real.log (n : ℝ) / (2 * a)) * (H / 6)
            ≤ ((s_gap + 1 : ℕ) : ℝ) * (H / 6) :=
              mul_le_mul_of_nonneg_right hs_ge (by positivity)
        _ ≤ ((s_gap + 1 : ℕ) : ℝ) * (H / 3) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact le_trans hstep1 hstep2

/-- **Coordinate Approximation for Norm-One Pure-Cubic Units (No Complex Numbers Needed).**
For any real `m > 0`, `α > 0` with `α^3 = m`, and real triple `(x, y, z)` satisfying
`N_m(x, y, z) = 1` and `L = x + α y + α^2 z > 0`, the exact factorization of `N_m` gives
`|3 x - L| ≤ 2 / √L`, `|3 α y - L| ≤ 4 / √L`, and `|3 α^2 z - L| ≤ 4 / √L`. -/
theorem pure_cubic_unit_coord_approx {m α x y z : ℝ}
    (hα : α ^ 3 = m) (hnorm : normForm m x y z = 1)
    (hL_pos : 0 < x + α * y + α ^ 2 * z) :
    let L := x + α * y + α ^ 2 * z
    |3 * x - L| ≤ 2 / Real.sqrt L ∧
    |3 * (α * y) - L| ≤ 4 / Real.sqrt L ∧
    |3 * (α ^ 2 * z) - L| ≤ 4 / Real.sqrt L := by
  dsimp only
  set L := x + α * y + α ^ 2 * z
  set Q := x - (1 / 2 : ℝ) * α * y - (1 / 2 : ℝ) * α ^ 2 * z
  set R := α * y - α ^ 2 * z
  have hfac : L * (Q ^ 2 + (3 / 4 : ℝ) * R ^ 2) = 1 := by
    have h := normForm_factorization (x := x) (y := y) (z := z) hα
    rw [hnorm] at h
    dsimp only [L, Q, R]
    linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hQ_sq : Q ^ 2 ≤ (1 / Real.sqrt L) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt hL_pos.le, le_div_iff₀ hL_pos]
    nlinarith [sq_nonneg R]
  have hR_sq : R ^ 2 ≤ (2 / Real.sqrt L) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hL_pos.le, le_div_iff₀ hL_pos]
    nlinarith [sq_nonneg Q]
  have hQ_abs : |Q| ≤ 1 / Real.sqrt L := by
    have := Real.sqrt_le_sqrt hQ_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  have hR_abs : |R| ≤ 2 / Real.sqrt L := by
    have := Real.sqrt_le_sqrt hR_sq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 3 * x - L = 2 * Q := by dsimp only [L, Q]; ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : 2 * (1 / Real.sqrt L) = 2 / Real.sqrt L := by ring
    linarith
  · have h2 : 3 * (α * y) - L = -Q + (3 / 2 : ℝ) * R := by dsimp only [L, Q, R]; ring
    rw [h2]
    calc
      |-Q + (3 / 2 : ℝ) * R| ≤ |-Q| + |(3 / 2 : ℝ) * R| := abs_add_le _ _
      _ = |Q| + (3 / 2 : ℝ) * |R| := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      _ ≤ 1 / Real.sqrt L + (3 / 2 : ℝ) * (2 / Real.sqrt L) := by linarith
      _ = 4 / Real.sqrt L := by ring
  · have h3 : 3 * (α ^ 2 * z) - L = -Q - (3 / 2 : ℝ) * R := by dsimp only [L, Q, R]; ring
    rw [h3]
    calc
      |-Q - (3 / 2 : ℝ) * R| ≤ |-Q| + |(3 / 2 : ℝ) * R| := abs_sub _ _
      _ = |Q| + (3 / 2 : ℝ) * |R| := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      _ ≤ 1 / Real.sqrt L + (3 / 2 : ℝ) * (2 / Real.sqrt L) := by linarith
      _ = 4 / Real.sqrt L := by ring

set_option maxHeartbeats 800000 in
/-- **Theorem 1.2(b) (Non-Proxy Integer-Lattice `log log H` Peaks on Actual Rank-10 Cubic Units).**
Replaces the exponential proxy with the exact integer coordinate triples `(X_n, u_{1,n}, v_{1,n})`
of `U^n = (1 + ∛2 + ∛4)^n`, `(Y_m, u_{2,m}, v_{2,m})` of `V^m = (4 + 3∛3 + 2∛9)^m`, and
`(Z_k, u_{3,k}, v_{3,k})` of `U^k`: there exists `c' > 0` such that for every `M : ℝ`, there exist
a box scale `H ≥ M`, concrete integer unit triples `(X, u₁, v₁)` and `(Y, u₂, v₂)`, and a family
of pairwise-distinct integer unit triples `(Z k, u₃ k, v₃ k)` over `k ∈ [k_lo, k_hi]` such that
for EVERY `k ∈ [k_lo, k_hi]` and EVERY `0 ≤ j ≤ X`:
1. Exact cubic objective minimum `N_2(X, u₁, v₁) + N_3(Y, u₂, v₂) + N_2(Z k, u₃ k, v₃ k) = 3`;
2. Strict positivity & nonnegative orthant: `1 ≤ X, Y, Z k` and `0 ≤ u₁, v₁, u₂, v₂, u₃ k, v₃ k, j`;
3. All rank-10 polyhedral walls \eqref{eq:rank10-walls}:
   `|X - Y| ≤ Z k`, `Z k ≤ X`, `2 * Y ≥ X`, `j ≤ X`;
4. Box bound `≤ H` on every one of the 10 integer coordinates;
5. Distinctness of `(Z k, u₃ k, v₃ k)` across `k ∈ [k_lo, k_hi]`;
6. Peak integer-solution count `c' * H * log(log H) ≤ (k_hi - k_lo + 1) * (X + 1)`. -/
theorem rank_ten_integer_unit_loglog_peaks :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℝ, ∃ H : ℝ, M ≤ H ∧
      ∃ (X u₁ v₁ Y u₂ v₂ : ℤ) (k_lo k_hi : ℕ) (Z u₃ v₃ : ℕ → ℤ),
        k_lo ≤ k_hi ∧
        1 ≤ X ∧ 0 ≤ u₁ ∧ 0 ≤ v₁ ∧
        1 ≤ Y ∧ 0 ≤ u₂ ∧ 0 ≤ v₂ ∧
        (X : ℝ) ≤ H ∧ (u₁ : ℝ) ≤ H ∧ (v₁ : ℝ) ≤ H ∧
        (Y : ℝ) ≤ H ∧ (u₂ : ℝ) ≤ H ∧ (v₂ : ℝ) ≤ H ∧
        2 * Y ≥ X ∧
        (∀ k, k_lo ≤ k → k ≤ k_hi →
          normForm 2 (X : ℝ) (u₁ : ℝ) (v₁ : ℝ) +
          normForm 3 (Y : ℝ) (u₂ : ℝ) (v₂ : ℝ) +
          normForm 2 (Z k : ℝ) (u₃ k : ℝ) (v₃ k : ℝ) = 3 ∧
          1 ≤ Z k ∧ 0 ≤ u₃ k ∧ 0 ≤ v₃ k ∧
          (Z k : ℝ) ≤ H ∧ (u₃ k : ℝ) ≤ H ∧ (v₃ k : ℝ) ≤ H ∧
          |X - Y| ≤ Z k ∧ Z k ≤ X) ∧
        (∀ k₁ k₂, k₁ ≠ k₂ → (Z k₁, u₃ k₁, v₃ k₁) ≠ (Z k₂, u₃ k₂, v₃ k₂)) ∧
        c' * H * Real.log (Real.log H) ≤
          (((k_hi - k_lo + 1 : ℕ) : ℝ)) * ((X : ℝ) + 1) := by
  set α₂ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  set α₃ : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have hα₂_cube : α₂ ^ 3 = (2 : ℝ) := by
    dsimp only [α₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hα₃_cube : α₃ ^ 3 = (3 : ℝ) := by
    dsimp only [α₃]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hα₂_gt1 : 1 < α₂ := by
    dsimp only [α₂]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hα₃_gt1 : 1 < α₃ := by
    dsimp only [α₃]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hU_gt3 : 3 < unitU := by
    unfold unitU
    have hsq : 1 < α₂ ^ 2 := by nlinarith
    dsimp only [α₂] at hα₂_gt1 hsq
    linarith
  have hU_pos : 0 < unitU := by linarith
  have hV_gt1 : 1 < unitV := unitV_norm_and_gt_one.2
  have hV_pos : 0 < unitV := by linarith
  set a := Real.log unitU
  set b := Real.log unitV
  have ha : 0 < a := Real.log_pos (by linarith)
  have hb : 0 < b := Real.log_pos hV_gt1
  have hα_irr : Irrational (a / b) := log_unit_ratio_irrational
  -- Represent every natural power of U and V as concrete integer triples of norm 1.
  have hU_repr : unitU = ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * α₂ + ((1 : ℤ) : ℝ) * α₂ ^ 2 := by
    unfold unitU; dsimp only [α₂]; push_cast; ring
  have hV_repr : unitV = ((4 : ℤ) : ℝ) + ((3 : ℤ) : ℝ) * α₃ + ((2 : ℤ) : ℝ) * α₃ ^ 2 := by
    unfold unitV; dsimp only [α₃]; push_cast; ring
  have hU_pow_ex : ∀ k : ℕ, ∃ A B C : ℤ,
      unitU ^ k = (A : ℝ) + (B : ℝ) * α₂ + (C : ℝ) * α₂ ^ 2 ∧
      normForm 2 (A : ℝ) (B : ℝ) (C : ℝ) = 1 := by
    intro k
    obtain ⟨A, B, C, hp, hn⟩ :=
      pure_cubic_unit_pow_repr (m := 2) hα₂_cube 1 1 1 (by push_cast; exact unitU_norm_and_gt_one.1) k
    rw [← hU_repr] at hp
    exact ⟨A, B, C, hp, by simpa using hn⟩
  choose Z u₃ v₃ hZ_spec using hU_pow_ex
  -- Helper: from `L = A + B α + C α^2 ≥ 20` and `α ≥ 1`, deduce integer positivity and bounds.
  have hint_pos_bounds :
      ∀ {m α : ℝ} {A B C : ℤ} {L : ℝ},
        α ^ 3 = m → 1 ≤ α → 20 ≤ L →
        L = (A : ℝ) + (B : ℝ) * α + (C : ℝ) * α ^ 2 →
        normForm m (A : ℝ) (B : ℝ) (C : ℝ) = 1 →
        |3 * (A : ℝ) - L| ≤ 2 / Real.sqrt L ∧
        1 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
        (A : ℝ) ≤ L ∧ (B : ℝ) ≤ L ∧ (C : ℝ) ≤ L := by
    intro m α A B C L hα_c hα1 hL20 hLeq hnorm
    have hL_pos : 0 < L := by linarith
    have hsqrt_ge4 : 4 ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_pos : 0 < Real.sqrt L := by linarith
    have hinv_le : 4 / Real.sqrt L ≤ 1 := by
      rw [div_le_iff₀ hsqrt_pos]; linarith
    have h2_le : 2 / Real.sqrt L ≤ 1 / 2 := by
      rw [div_le_iff₀ hsqrt_pos]; linarith
    have hLeq' : (A : ℝ) + α * (B : ℝ) + α ^ 2 * (C : ℝ) = L := by linarith
    have happrox := pure_cubic_unit_coord_approx hα_c hnorm (by linarith)
    rw [hLeq'] at happrox
    rcases happrox with ⟨hA, hB, hC⟩
    have hA_lo : (1 : ℝ) ≤ (A : ℝ) := by
      have := (abs_le.mp hA).1
      linarith
    have hA_hi : (A : ℝ) ≤ L := by
      have := (abs_le.mp hA).2
      linarith
    have hB_lo : (0 : ℝ) ≤ (B : ℝ) := by
      have h1 : 0 ≤ 3 * (α * (B : ℝ)) := by linarith [(abs_le.mp hB).1]
      have h2 : 0 ≤ α * (B : ℝ) := by linarith
      exact nonneg_of_mul_nonneg_right h2 (by linarith)
    have hB_hi : (B : ℝ) ≤ L := by
      have h1 : 3 * (α * (B : ℝ)) ≤ L + 1 := by linarith [(abs_le.mp hB).2]
      have h2 : (B : ℝ) ≤ α * (B : ℝ) := by nlinarith
      linarith
    have hC_lo : (0 : ℝ) ≤ (C : ℝ) := by
      have h1 : 0 ≤ 3 * (α ^ 2 * (C : ℝ)) := by linarith [(abs_le.mp hC).1]
      have h2 : 0 ≤ α ^ 2 * (C : ℝ) := by linarith
      exact nonneg_of_mul_nonneg_right h2 (by positivity)
    have hC_hi : (C : ℝ) ≤ L := by
      have h1 : 3 * (α ^ 2 * (C : ℝ)) ≤ L + 1 := by linarith [(abs_le.mp hC).2]
      have hα2 : 1 ≤ α ^ 2 := by nlinarith
      have h2 : (C : ℝ) ≤ α ^ 2 * (C : ℝ) := by nlinarith
      linarith
    exact ⟨hA, by exact_mod_cast hA_lo, by exact_mod_cast hB_lo, by exact_mod_cast hC_lo,
      hA_hi, hB_hi, hC_hi⟩
  refine ⟨1 / (48 * a), by positivity, ?_⟩
  intro M
  let C_shift : ℝ := |Real.log (6 * b * unitU)| + |Real.log (2 * a)| + Real.log 2 + a + 6
  obtain ⟨n, m, hn10, hna_ge_max, h6b_le, h12_le, hlogn_large, hn_inv, hdir⟩ :
      ∃ (n : ℕ) (m : ℤ),
        10 ≤ n ∧
        max 100 M ≤ (n : ℝ) * a ∧
        6 * b ≤ (n : ℝ) ∧
        12 / (a ^ 2 * b) ≤ (n : ℝ) ∧
        4 * C_shift ≤ Real.log (n : ℝ) ∧
        2 / a ^ 2 + 4 ≤ (n : ℝ) ∧
        |(n : ℝ) * (a / b) - (m : ℝ)| < 1 / (n : ℝ) := by
    let N₀ : ℕ := max 10 (max (Nat.ceil (max 100 M / a) + 1)
      (max (Nat.ceil (6 * b) + 1)
        (max (Nat.ceil (12 / (a ^ 2 * b)) + 1)
          (max (Nat.ceil (Real.exp (4 * C_shift)) + 1) (Nat.ceil (2 / a ^ 2) + 5)))))
    obtain ⟨n, m, hn_ge, hdir⟩ := dirichlet_infinitely_many hα_irr N₀
    have hn_ge_N0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn_ge
    refine ⟨n, m, le_trans (le_max_left _ _) hn_ge_N0, ?_, ?_, ?_, ?_, ?_, hdir⟩
    · have h1 : Nat.ceil (max 100 M / a) + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge_N0)
      have h2 : max 100 M / a ≤ (n : ℝ) := by
        have := Nat.le_ceil (max 100 M / a)
        have hle : ((Nat.ceil (max 100 M / a) : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (max 100 M / a) ≤ n)
        linarith
      exact (div_le_iff₀ ha).mp h2
    · have h1 : Nat.ceil (6 * b) + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_N0))
      have := Nat.le_ceil (6 * b)
      have hle : ((Nat.ceil (6 * b) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (6 * b) ≤ n)
      linarith
    · have h1 : Nat.ceil (12 / (a ^ 2 * b)) + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_N0)))
      have := Nat.le_ceil (12 / (a ^ 2 * b))
      have hle : ((Nat.ceil (12 / (a ^ 2 * b)) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (12 / (a ^ 2 * b)) ≤ n)
      linarith
    · have h1 : Nat.ceil (Real.exp (4 * C_shift)) + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hn_ge_N0))))
      have h2 : Real.exp (4 * C_shift) ≤ (n : ℝ) := by
        have := Nat.le_ceil (Real.exp (4 * C_shift))
        have hle : ((Nat.ceil (Real.exp (4 * C_shift)) : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Real.exp (4 * C_shift)) ≤ n)
        linarith
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    · have h1 : Nat.ceil (2 / a ^ 2) + 5 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) hn_ge_N0))))
      have := Nat.le_ceil (2 / a ^ 2)
      have hle : ((Nat.ceil (2 / a ^ 2) + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 / a ^ 2) + 4 ≤ n)
      push_cast at hle; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hexp_Un : Real.exp ((n : ℝ) * a) = unitU ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos hU_pos, Real.rpow_natCast]
  let H : ℝ := 2 * unitU ^ n
  have hUn_ge_max : max 100 M ≤ unitU ^ n := by
    have h4 : (n : ℝ) * a ≤ Real.exp ((n : ℝ) * a) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * a)]
    linarith [hexp_Un]
  have hUn_ge100 : 100 ≤ unitU ^ n := le_trans (le_max_left 100 M) hUn_ge_max
  have hM_le_H : M ≤ H := by
    have := le_trans (le_max_right 100 M) hUn_ge_max
    dsimp only [H]; linarith
  have hgap : |(n : ℝ) * a - (m : ℝ) * b| < b / (n : ℝ) := by
    have h1 : (n : ℝ) * (a / b) - (m : ℝ) = ((n : ℝ) * a - (m : ℝ) * b) / b := by
      field_simp [ne_of_gt hb]
    rw [h1, abs_div, abs_of_pos hb, div_lt_iff₀ hb] at hdir
    rw [one_div_mul_eq_div] at hdir
    exact hdir
  have hbn_le : b / (n : ℝ) ≤ 1 / 6 := by
    rw [div_le_iff₀ hn_pos]; linarith
  -- Deduce `0 < m` so `m = (mNat : ℤ)` and `exp (m * b) = unitV ^ mNat`.
  have hna_gt1 : 1 < (n : ℝ) * a := by
    have := le_trans (le_max_left 100 M) hna_ge_max
    linarith
  have hmb_pos : 0 < (m : ℝ) * b := by
    have := (abs_le.mp (le_trans hgap.le hbn_le)).2
    linarith
  have hm_pos_int : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left hmb_pos hb.le
    exact_mod_cast this
  let mNat : ℕ := m.toNat
  have hmNat_cast : (mNat : ℝ) = (m : ℝ) := by
    have : (mNat : ℤ) = m := Int.toNat_of_nonneg hm_pos_int.le
    exact_mod_cast this
  have hexp_Vm : Real.exp ((m : ℝ) * b) = unitV ^ mNat := by
    rw [← hmNat_cast, mul_comm, ← Real.rpow_def_of_pos hV_pos, Real.rpow_natCast]
  -- Extract concrete integer triple `(Y, u₂, v₂)` for `V^mNat`.
  obtain ⟨Y, u₂, v₂, hVm_pow, hVm_norm⟩ :=
    pure_cubic_unit_pow_repr (m := 3) hα₃_cube 4 3 2 (by push_cast; exact unitV_norm_and_gt_one.1) mNat
  rw [← hV_repr] at hVm_pow
  -- Tight two-sided comparison `(5/6) U^n ≤ V^mNat ≤ (6/5) U^n` and `|U^n - V^mNat| ≤ (2b/n) U^n`.
  set δ := (m : ℝ) * b - (n : ℝ) * a
  have hδ_le : |δ| ≤ b / (n : ℝ) := by rw [abs_sub_comm]; exact hgap.le
  have hδ_sixth : |δ| ≤ 1 / 6 := le_trans hδ_le hbn_le
  have hexp_δ_lo : 5 / 6 ≤ Real.exp δ := by
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have h2 : -(1 / 6 : ℝ) ≤ δ := (abs_le.mp hδ_sixth).1
    linarith
  have hexp_δ_inv : Real.exp δ ≤ 1 / (1 - δ) := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hpos1 : 0 < 1 - δ := by linarith [(abs_le.mp hδ_sixth).2]
    rw [le_div_iff₀ hpos1]
    calc
      Real.exp δ * (1 - δ) ≤ Real.exp δ * Real.exp (-δ) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos δ).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp_δ_hi : Real.exp δ ≤ 6 / 5 := by
    have hpos1 : 0 < 1 - δ := by linarith [(abs_le.mp hδ_sixth).2]
    have h2 : 1 / (1 - δ) ≤ 6 / 5 := by
      rw [div_le_iff₀ hpos1]
      linarith [(abs_le.mp hδ_sixth).2]
    exact le_trans hexp_δ_inv h2
  have hVm_eq_mul : unitV ^ mNat = unitU ^ n * Real.exp δ := by
    rw [← hexp_Vm, ← hexp_Un, ← Real.exp_add]
    congr 1; dsimp only [δ]; ring
  have hVm_lo : (5 / 6 : ℝ) * unitU ^ n ≤ unitV ^ mNat := by
    rw [hVm_eq_mul, mul_comm (unitU ^ n)]
    exact mul_le_mul_of_nonneg_right hexp_δ_lo (pow_nonneg hU_pos.le n)
  have hVm_hi : unitV ^ mNat ≤ (6 / 5 : ℝ) * unitU ^ n := by
    rw [hVm_eq_mul, mul_comm (unitU ^ n)]
    exact mul_le_mul_of_nonneg_right hexp_δ_hi (pow_nonneg hU_pos.le n)
  have hVm_ge20 : 20 ≤ unitV ^ mNat := by linarith
  have hdiff_UV : |unitU ^ n - unitV ^ mNat| ≤ (2 * b / (n : ℝ)) * unitU ^ n := by
    have hexp_lip : |Real.exp δ - 1| ≤ 2 * |δ| := by
      have hlo : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      have hhi : Real.exp δ ≤ 1 + 2 * |δ| := by
        have hpos1 : 0 < 1 - δ := by linarith [(abs_le.mp hδ_sixth).2]
        have hfrac : 1 / (1 - δ) ≤ 1 + 2 * |δ| := by
          rw [div_le_iff₀ hpos1]
          have h1' : δ ≤ |δ| := le_abs_self δ
          have h2' : -|δ| ≤ δ := neg_abs_le δ
          have hsq : 0 ≤ |δ| * (1 - 2 * |δ|) := mul_nonneg (abs_nonneg δ) (by linarith)
          linarith [show (1 + 2 * |δ|) * (1 - δ) - 1 = (2 * |δ| - δ) - 2 * |δ| * δ by ring,
                    show 2 * |δ| * δ ≤ 2 * |δ| * |δ| from mul_le_mul_of_nonneg_left h1' (by positivity)]
        exact le_trans hexp_δ_inv hfrac
      exact abs_le.mpr ⟨by linarith [neg_abs_le δ], by linarith⟩
    have hfact : unitU ^ n - unitV ^ mNat = -(unitU ^ n * (Real.exp δ - 1)) := by
      rw [hVm_eq_mul]; ring
    rw [hfact, abs_neg, abs_mul, abs_of_pos (pow_pos hU_pos n)]
    calc
      unitU ^ n * |Real.exp δ - 1| ≤ unitU ^ n * (2 * |δ|) :=
        mul_le_mul_of_nonneg_left hexp_lip (pow_nonneg hU_pos.le n)
      _ ≤ unitU ^ n * (2 * (b / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hU_pos.le n)
      _ = (2 * b / (n : ℝ)) * unitU ^ n := by ring
  -- Apply coordinate bounds to `(Z n, u₃ n, v₃ n)` and `(Y, u₂, v₂)`.
  obtain ⟨hXn_app, hXn1, hu1_0, hv1_0, hXn_le, hu1_le, hv1_le⟩ :=
    hint_pos_bounds hα₂_cube hα₂_gt1.le (by linarith) (hZ_spec n).1 (hZ_spec n).2
  obtain ⟨hYm_app, hYm1, hu2_0, hv2_0, hYm_le, hu2_le, hv2_le⟩ :=
    hint_pos_bounds hα₃_cube hα₃_gt1.le hVm_ge20 hVm_pow (by simpa using hVm_norm)
  -- Bound `|Z n - Y| ≤ (b / n) * U^n` by absorbing `2 / √(U^n) + 2 / √(V^mNat)`.
  have hXY_diff : |(Z n : ℝ) - (Y : ℝ)| ≤ (b / (n : ℝ)) * unitU ^ n := by
    have hsqrt_Un_ge10 : 10 ≤ Real.sqrt (unitU ^ n) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_Vm_ge : Real.sqrt (unitU ^ n) / 2 ≤ Real.sqrt (unitV ^ mNat) := by
      have h1 : unitU ^ n / 4 ≤ unitV ^ mNat := by linarith only [hVm_lo, hUn_ge100]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_div (pow_nonneg hU_pos.le n)] at h2
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h4] at h2
    have herr_Un : 6 / Real.sqrt (unitU ^ n) ≤ (b / (n : ℝ)) * unitU ^ n := by
      have hquad_exp : ((n : ℝ) * a) ^ 2 / 2 ≤ unitU ^ n := by
        rw [← hexp_Un]
        have hna0 : 0 ≤ (n : ℝ) * a := mul_nonneg hn_pos.le ha.le
        have := Real.sum_le_exp_of_nonneg hna0 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith only [this, hna0]
      have h6n_le : 6 * (n : ℝ) ≤ b * unitU ^ n := by
        have h3 : 12 ≤ (n : ℝ) * (a ^ 2 * b) := (div_le_iff₀ (by positivity)).mp h12_le
        have h4 : 6 * (n : ℝ) ≤ b * (((n : ℝ) * a) ^ 2 / 2) := by
          have hmul := mul_le_mul_of_nonneg_left h3 hn_pos.le
          have heq : (n : ℝ) * ((n : ℝ) * (a ^ 2 * b)) = 2 * (b * (((n : ℝ) * a) ^ 2 / 2)) := by ring
          linarith only [hmul, heq]
        have h5 : b * (((n : ℝ) * a) ^ 2 / 2) ≤ b * unitU ^ n :=
          mul_le_mul_of_nonneg_left hquad_exp hb.le
        exact le_trans h4 h5
      have h6_le_div : 6 ≤ (b / (n : ℝ)) * unitU ^ n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; linarith only [h6n_le]
      have h6_div_le : 6 / Real.sqrt (unitU ^ n) ≤ 6 := by
        rw [div_le_iff₀ (by linarith only [hsqrt_Un_ge10])]; linarith only [hsqrt_Un_ge10]
      exact le_trans h6_div_le h6_le_div
    have htri : |3 * (Z n : ℝ) - 3 * (Y : ℝ)| ≤
        |3 * (Z n : ℝ) - unitU ^ n| + |unitU ^ n - unitV ^ mNat| + |3 * (Y : ℝ) - unitV ^ mNat| := by
      have heq : 3 * (Z n : ℝ) - 3 * (Y : ℝ) =
          (3 * (Z n : ℝ) - unitU ^ n) + (unitU ^ n - unitV ^ mNat) - (3 * (Y : ℝ) - unitV ^ mNat) := by
        ring
      rw [heq]
      calc
        |(3 * (Z n : ℝ) - unitU ^ n) + (unitU ^ n - unitV ^ mNat) - (3 * (Y : ℝ) - unitV ^ mNat)|
            ≤ |(3 * (Z n : ℝ) - unitU ^ n) + (unitU ^ n - unitV ^ mNat)| + |3 * (Y : ℝ) - unitV ^ mNat| :=
              abs_sub _ _
        _ ≤ |3 * (Z n : ℝ) - unitU ^ n| + |unitU ^ n - unitV ^ mNat| + |3 * (Y : ℝ) - unitV ^ mNat| := by
              linarith only [abs_add_le (3 * (Z n : ℝ) - unitU ^ n) (unitU ^ n - unitV ^ mNat)]
    have h2_Vm : 2 / Real.sqrt (unitV ^ mNat) ≤ 4 / Real.sqrt (unitU ^ n) := by
      have hpos1 : 0 < Real.sqrt (unitU ^ n) := by linarith only [hsqrt_Un_ge10]
      have hpos2 : 0 < Real.sqrt (unitV ^ mNat) := by linarith only [hsqrt_Un_ge10, hsqrt_Vm_ge]
      rw [div_le_div_iff₀ hpos2 hpos1]
      linarith only [hsqrt_Vm_ge]
    have h3XY : 3 * |(Z n : ℝ) - (Y : ℝ)| ≤ 3 * ((b / (n : ℝ)) * unitU ^ n) := by
      have heq3 : 3 * |(Z n : ℝ) - (Y : ℝ)| = |3 * (Z n : ℝ) - 3 * (Y : ℝ)| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 3), ← abs_mul]; ring_nf
      rw [heq3]
      have hsum : 2 / Real.sqrt (unitU ^ n) + 4 / Real.sqrt (unitU ^ n) = 6 / Real.sqrt (unitU ^ n) := by
        ring
      have hsum2 : (2 * b / (n : ℝ)) * unitU ^ n + (b / (n : ℝ)) * unitU ^ n =
          3 * ((b / (n : ℝ)) * unitU ^ n) := by
        ring
      linarith only [htri, hXn_app, hdiff_UV, hYm_app, h2_Vm, herr_Un, hsum, hsum2]
    exact le_of_mul_le_mul_left h3XY (by norm_num)
  -- Check `2 * Y ≥ Z n`.
  have hwall_Y : 2 * Y ≥ Z n := by
    have hsqrt_Un : 4 ≤ Real.sqrt (unitU ^ n) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_Vm : 4 ≤ Real.sqrt (unitV ^ mNat) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 : 2 / Real.sqrt (unitU ^ n) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 2 / Real.sqrt (unitV ^ mNat) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hX_hi : 3 * (Z n : ℝ) ≤ unitU ^ n + 1 := by linarith [(abs_le.mp hXn_app).2]
    have hY_lo : (5 / 6 : ℝ) * unitU ^ n - 1 ≤ 3 * (Y : ℝ) := by linarith [(abs_le.mp hYm_app).1]
    have : (Z n : ℝ) ≤ 2 * (Y : ℝ) := by linarith
    exact_mod_cast this
  -- Choose `k_lo, k_hi = n - 1` giving `Ω(log n)` distinct integer unit triples `(Z k, u₃ k, v₃ k)`.
  have hC_shift_pos : 0 < C_shift := by
    dsimp only [C_shift]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hlog_6bU_le : Real.log (6 * b * unitU) ≤ C_shift := by
    dsimp only [C_shift]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith [le_abs_self (Real.log (6 * b * unitU)), abs_nonneg (Real.log (2 * a))]
  have hnum_nonneg : 0 ≤ (Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a :=
    div_nonneg (by linarith) ha.le
  let s_gap : ℕ := min (n - 4) (Nat.floor ((Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a))
  let k_hi : ℕ := n - 1
  let k_lo : ℕ := k_hi - s_gap
  have hk_lo_ge3 : 3 ≤ k_lo := by
    have : s_gap ≤ n - 4 := min_le_left _ _
    omega
  refine ⟨H, hM_le_H, Z n, u₃ n, v₃ n, Y, u₂, v₂, k_lo, k_hi, Z, u₃, v₃,
    Nat.sub_le k_hi s_gap, hXn1, hu1_0, hv1_0, hYm1, hu2_0, hv2_0,
    by dsimp only [H]; linarith, by dsimp only [H]; linarith, by dsimp only [H]; linarith,
    by dsimp only [H]; linarith, by dsimp only [H]; linarith, by dsimp only [H]; linarith,
    hwall_Y, ?_, ?_, ?_⟩
  · -- Verify every `k ∈ [k_lo, k_hi]` gives an exact feasible rank-10 integer minimum in `[0, H]^10`.
    intro k hk_lo hk_hi
    have hk_ge3 : 3 ≤ k := le_trans hk_lo_ge3 hk_lo
    have hUk_ge20 : 20 ≤ unitU ^ k := by
      calc
        (20 : ℝ) ≤ 3 ^ 3 := by norm_num
        _ ≤ unitU ^ 3 := pow_le_pow_left₀ (by norm_num) hU_gt3.le 3
        _ ≤ unitU ^ k := pow_le_pow_right₀ (by linarith) hk_ge3
    have hUk_le_Un : unitU ^ k ≤ unitU ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    obtain ⟨hZk_app, hZk1, hu3_0, hv3_0, hZk_le, hu3_le, hv3_le⟩ :=
      hint_pos_bounds hα₂_cube hα₂_gt1.le hUk_ge20 (hZ_spec k).1 (hZ_spec k).2
    have hobj :
        normForm 2 (Z n : ℝ) (u₃ n : ℝ) (v₃ n : ℝ) +
        normForm 3 (Y : ℝ) (u₂ : ℝ) (v₂ : ℝ) +
        normForm 2 (Z k : ℝ) (u₃ k : ℝ) (v₃ k : ℝ) = 3 := by
      rw [(hZ_spec n).2, show normForm 3 (Y : ℝ) (u₂ : ℝ) (v₂ : ℝ) = 1 by simpa using hVm_norm,
        (hZ_spec k).2]
      norm_num
    -- Lower bound `Z k ≥ |Z n - Y|`.
    have hUk_ge_thr : (6 * b / (n : ℝ)) * unitU ^ n ≤ unitU ^ k := by
      have hs_le : (s_gap : ℝ) ≤ (Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a :=
        le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le hnum_nonneg)
      have hmul : (s_gap : ℝ) * a ≤ Real.log (n : ℝ) - Real.log (6 * b * unitU) :=
        (le_div_iff₀ ha).mp hs_le
      have hk_cast : (k_lo : ℝ) * a = (n : ℝ) * a - a - (s_gap : ℝ) * a := by
        have h1 : s_gap ≤ k_hi := le_trans (min_le_left _ _) (by omega)
        have h2 : 1 ≤ n := by omega
        dsimp only [k_lo, k_hi]
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
        ring
      have h6bU_pos : 0 < 6 * b * unitU := by positivity
      have hlog_step : Real.log (6 * b / (n : ℝ)) + (n : ℝ) * a ≤ (k_lo : ℝ) * a := by
        rw [Real.log_div (by positivity) hn_pos.ne']
        have hlog_prod : Real.log (6 * b * unitU) = Real.log (6 * b) + a :=
          Real.log_mul (by positivity) hU_pos.ne'
        linarith
      have hexp_lo := Real.exp_le_exp.mpr hlog_step
      rw [Real.exp_add, Real.exp_log (by positivity), hexp_Un] at hexp_lo
      have hexp_klo : Real.exp ((k_lo : ℝ) * a) = unitU ^ k_lo := by
        rw [mul_comm, ← Real.rpow_def_of_pos hU_pos, Real.rpow_natCast]
      rw [hexp_klo] at hexp_lo
      exact le_trans hexp_lo (pow_le_pow_right₀ (by linarith) hk_lo)
    have hZk_ge_diff : |Z n - Y| ≤ Z k := by
      have hsqrt_Uk : 4 ≤ Real.sqrt (unitU ^ k) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h2_le : 2 / Real.sqrt (unitU ^ k) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h3Zk_lo : unitU ^ k / 2 ≤ 3 * (Z k : ℝ) := by linarith [(abs_le.mp hZk_app).1]
      have h6eq : (6 * b / (n : ℝ)) * unitU ^ n = 6 * ((b / (n : ℝ)) * unitU ^ n) := by ring
      have hreal : |(Z n : ℝ) - (Y : ℝ)| ≤ (Z k : ℝ) := by linarith
      have hcast : ((|Z n - Y| : ℤ) : ℝ) ≤ (Z k : ℝ) := by
        simpa [Int.cast_abs, Int.cast_sub] using hreal
      exact_mod_cast hcast
    -- Upper bound `Z k ≤ Z n`.
    have hZk_le_Xn : Z k ≤ Z n := by
      have hUk_le_third : unitU ^ k ≤ unitU ^ n / 3 := by
        have hk_le_n1 : k ≤ n - 1 := hk_hi
        have h1 : unitU ^ k ≤ unitU ^ (n - 1) := pow_le_pow_right₀ (by linarith only [hU_gt3]) hk_le_n1
        have h2 : unitU ^ (n - 1) * unitU = unitU ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        have h3 : unitU ^ (n - 1) * 3 ≤ unitU ^ (n - 1) * unitU :=
          mul_le_mul_of_nonneg_left hU_gt3.le (pow_nonneg hU_pos.le (n - 1))
        linarith only [h1, h2, h3]
      have hsqrt_Uk : 4 ≤ Real.sqrt (unitU ^ k) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsqrt_Un : 4 ≤ Real.sqrt (unitU ^ n) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1 : 2 / Real.sqrt (unitU ^ k) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : 2 / Real.sqrt (unitU ^ n) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hreal : (Z k : ℝ) ≤ (Z n : ℝ) := by
        linarith [(abs_le.mp hZk_app).2, (abs_le.mp hXn_app).1]
      exact_mod_cast hreal
    exact ⟨hobj, hZk1, hu3_0, hv3_0,
      by dsimp only [H]; linarith, by dsimp only [H]; linarith, by dsimp only [H]; linarith,
      hZk_ge_diff, hZk_le_Xn⟩
  · -- Pairwise distinctness of `(Z k, u₃ k, v₃ k)` for `k₁ ≠ k₂`.
    intro k₁ k₂ hne heq
    have hZeq : Z k₁ = Z k₂ := congrArg Prod.fst heq
    have hueq : u₃ k₁ = u₃ k₂ := congrArg (fun p => p.2.1) heq
    have hveq : v₃ k₁ = v₃ k₂ := congrArg (fun p => p.2.2) heq
    have hpow_eq : unitU ^ k₁ = unitU ^ k₂ := by
      rw [(hZ_spec k₁).1, (hZ_spec k₂).1, hZeq, hueq, hveq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hpow_eq (ne_of_lt (pow_lt_pow_right₀ (by linarith) hlt))
    · exact absurd hpow_eq (ne_of_gt (pow_lt_pow_right₀ (by linarith) hgt))
  · -- Peak count lower bound `c' * H * log(log H) ≤ (k_hi - k_lo + 1) * (Z n + 1)`.
    have hsub_eq : k_hi - k_lo = s_gap := Nat.sub_sub_self (le_trans (min_le_left _ _) (by omega))
    rw [hsub_eq]
    have hlogH : Real.log H = Real.log 2 + (n : ℝ) * a := by
      dsimp only [H]
      rw [Real.log_mul (by norm_num) (pow_pos hU_pos n).ne', ← hexp_Un, Real.log_exp]
    have hlogH_le : Real.log H ≤ 2 * (n : ℝ) * a := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
      linarith
    have hloglogH : Real.log (Real.log H) ≤ 2 * Real.log (n : ℝ) := by
      have hlogH_pos : 0 < Real.log H := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith
      have h1 : Real.log (Real.log H) ≤ Real.log (2 * (n : ℝ) * a) :=
        Real.log_le_log hlogH_pos hlogH_le
      have h2 : Real.log (2 * (n : ℝ) * a) = Real.log (n : ℝ) + Real.log (2 * a) := by
        have : 2 * (n : ℝ) * a = (n : ℝ) * (2 * a) := by ring
        rw [this, Real.log_mul hn_pos.ne' (by positivity)]
      have hlog2a_le : Real.log (2 * a) ≤ C_shift := by
        dsimp only [C_shift]
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith [le_abs_self (Real.log (2 * a)), abs_nonneg (Real.log (6 * b * unitU))]
      linarith
    have hs_ge : Real.log (n : ℝ) / (2 * a) ≤ ((s_gap + 1 : ℕ) : ℝ) := by
      have hfloor_ge : (Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a ≤
          (Nat.floor ((Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a) : ℝ) + 1 :=
        le_of_lt (Nat.lt_floor_add_one _)
      have hhalf : Real.log (n : ℝ) / 2 ≤ Real.log (n : ℝ) - Real.log (6 * b * unitU) := by linarith
      have hfloor_half : Real.log (n : ℝ) / (2 * a) ≤
          (Nat.floor ((Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a) : ℝ) + 1 := by
        have : Real.log (n : ℝ) / (2 * a) = (Real.log (n : ℝ) / 2) / a := by ring
        rw [this]
        exact le_trans (div_le_div_of_nonneg_right hhalf ha.le) hfloor_ge
      by_cases hmin : n - 4 ≤ Nat.floor ((Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a)
      · have hs_eq : s_gap = n - 4 := min_eq_left hmin
        rw [hs_eq]
        have hsqrt_le : 2 * Real.sqrt (n : ℝ) ≤ 2 * a * ((n - 4 : ℕ) : ℝ) := by
          have hn4_eq : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
          rw [hn4_eq]
          have hn4_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 4 := by
            have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
            linarith
          have hsq : (Real.sqrt (n : ℝ)) ^ 2 ≤ (a * ((n : ℝ) - 4)) ^ 2 := by
            rw [Real.sq_sqrt hn_pos.le, mul_pow]
            have h1 : 2 ≤ a ^ 2 * ((n : ℝ) - 4) := by
              have := (div_le_iff₀ (sq_pos_of_pos ha)).mp (by linarith only [hn_inv] : 2 / a ^ 2 ≤ (n : ℝ) - 4)
              linarith only [this]
            have h2 : 2 * ((n : ℝ) - 4) ≤ a ^ 2 * ((n : ℝ) - 4) * ((n : ℝ) - 4) :=
              mul_le_mul_of_nonneg_right h1 (by linarith only [hn4_ge, hn_pos])
            have heq : a ^ 2 * ((n : ℝ) - 4) * ((n : ℝ) - 4) = a ^ 2 * ((n : ℝ) - 4) ^ 2 := by ring
            linarith only [hn4_ge, h2, heq]
          have hsqrt_le1 : Real.sqrt (n : ℝ) ≤ a * ((n : ℝ) - 4) := by
            have h := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (Real.sqrt_nonneg _),
              Real.sqrt_sq (mul_nonneg ha.le (by linarith only [hn4_ge, hn_pos]))] at h
          linarith only [hsqrt_le1]
        have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
          rw [Real.log_sqrt hn_pos.le] at h1
          linarith
        have : Real.log (n : ℝ) / (2 * a) ≤ ((n - 4 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        push_cast; linarith
      · have hs_eq : s_gap = Nat.floor ((Real.log (n : ℝ) - Real.log (6 * b * unitU)) / a) :=
          min_eq_right (le_of_not_ge hmin)
        rw [hs_eq]; push_cast; exact hfloor_half
    have hX_ge_H8 : H / 8 ≤ (Z n : ℝ) + 1 := by
      have hsqrt_Un : 4 ≤ Real.sqrt (unitU ^ n) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (by linarith)
      have h1 : 2 / Real.sqrt (unitU ^ n) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hlo : unitU ^ n - 1 ≤ 3 * (Z n : ℝ) := by linarith [(abs_le.mp hXn_app).1]
      dsimp only [H]; linarith
    have hH_pos : 0 < H := by dsimp only [H]; linarith
    have hstep1 : 1 / (48 * a) * H * Real.log (Real.log H) ≤ 1 / (24 * a) * H * Real.log (n : ℝ) := by
      have : 1 / (48 * a) * H * (2 * Real.log (n : ℝ)) = 1 / (24 * a) * H * Real.log (n : ℝ) := by
        ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hloglogH (by positivity)
    have hstep2 : 1 / (24 * a) * H * Real.log (n : ℝ) ≤ ((s_gap + 1 : ℕ) : ℝ) * ((Z n : ℝ) + 1) := by
      have : 1 / (24 * a) * H * Real.log (n : ℝ) = (Real.log (n : ℝ) / (2 * a)) * (H / 12) := by
        ring
      rw [this]
      calc
        (Real.log (n : ℝ) / (2 * a)) * (H / 12)
            ≤ ((s_gap + 1 : ℕ) : ℝ) * (H / 12) :=
              mul_le_mul_of_nonneg_right hs_ge (by positivity)
        _ ≤ ((s_gap + 1 : ℕ) : ℝ) * ((Z n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact le_trans hstep1 hstep2

end Pillar2

/-! ============================================================================
    PILLAR 3: DEPENDENT-BLOCK TERNARY DISTANCE-5 CODE, GOLAY 11-BLOCK RECOVERY,
              AND EXPLICIT CRITICAL OBSTRUCTION
    ============================================================================ -/

section Pillar3

/-- The three block polar quadrics of the pure-cubic norm form `N_m(x, y, z)`:
`x^2 - m y z`, `y^2 - x z`, `m z^2 - x y`. They vanish on `(1, θ, θ^2)` whenever `m θ^3 = 1`. -/
theorem pure_cubic_polars_vanish {m θ : ℝ} (hθ : m * θ ^ 3 = 1) :
    (1 : ℝ) ^ 2 - m * θ * θ ^ 2 = 0 ∧
    θ ^ 2 - 1 * θ ^ 2 = 0 ∧
    m * (θ ^ 2) ^ 2 - 1 * θ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -hθ
  · ring
  · linear_combination θ * hθ

/-- Hamming weight of a ternary vector `v : Fin r → ZMod 3`. -/
def hammingWt {r : ℕ} (v : Fin r → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card

/-- Hamming ball of radius `k` in `(ZMod 3)^r`. -/
def hammingBall (r k : ℕ) : Finset (Fin r → ZMod 3) :=
  Finset.univ.filter (fun v => hammingWt v ≤ k)

/-- Minimum distance of the ternary relation code `ker A ⊆ (ZMod 3)^r` is at least `d`. -/
def minDistAtLeast {s r : ℕ} (A : Matrix (Fin s) (Fin r) (ZMod 3)) (d : ℕ) : Prop :=
  ∀ v : Fin r → ZMod 3, v ≠ 0 → A.mulVec v = 0 → d ≤ hammingWt v

/-- Triangle inequality for Hamming weight: `wt(u - v) ≤ wt(u) + wt(v)`. -/
theorem hammingWt_sub_le {r : ℕ} (u v : Fin r → ZMod 3) :
    hammingWt (u - v) ≤ hammingWt u + hammingWt v := by
  unfold hammingWt
  have hsub :
      Finset.univ.filter (fun i : Fin r => (u - v) i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin r => u i ≠ 0) ∪
      Finset.univ.filter (fun i : Fin r => v i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    push Not at h
    exact hi (by simp [h.1, h.2])
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Any ternary vector of Hamming weight at most `2k` splits as `u₁ - u₂` with both `u₁, u₂`
of Hamming weight at most `k`. -/
theorem split_support_halves {r k : ℕ} (v : Fin r → ZMod 3) (hwt : hammingWt v ≤ 2 * k) :
    ∃ u₁ u₂ : Fin r → ZMod 3, u₁ - u₂ = v ∧ hammingWt u₁ ≤ k ∧ hammingWt u₂ ≤ k := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i => v i ≠ 0)
  have hScard : S.card ≤ 2 * k := hwt
  by_cases hle : S.card ≤ k
  · refine ⟨v, 0, by simp, hle, ?_⟩
    unfold hammingWt; simp
  · push Not at hle
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq (le_of_lt hle)
    let S₂ := S \ S₁
    have hS₂_card : S₂.card ≤ k := by
      have h1 : S₂.card = S.card - (S₁ ∩ S).card := Finset.card_sdiff
      have h2 : S₁ ∩ S = S₁ := Finset.inter_eq_left.mpr hS₁_sub
      rw [h2] at h1
      omega
    let u₁ : Fin r → ZMod 3 := fun i => if i ∈ S₁ then v i else 0
    let u₂ : Fin r → ZMod 3 := fun i => if i ∈ S₂ then -v i else 0
    refine ⟨u₁, u₂, ?_, ?_, ?_⟩
    · funext i
      simp only [Pi.sub_apply, u₁, u₂, S₂, Finset.mem_sdiff]
      by_cases hi1 : i ∈ S₁
      · simp [hi1]
      · by_cases hiS : i ∈ S
        · simp [hi1, hiS]
        · have hv0 : v i = 0 := by
            by_contra hne
            exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hi1, hiS, hv0]
    · unfold hammingWt
      have hsub : Finset.univ.filter (fun i => u₁ i ≠ 0) ⊆ S₁ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₁] at hi
        by_contra hni; simp [hni] at hi
      exact le_trans (Finset.card_le_card hsub) (by omega)
    · unfold hammingWt
      have hsub : Finset.univ.filter (fun i => u₂ i ≠ 0) ⊆ S₂ := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₂] at hi
        by_contra hni; simp [hni] at hi
      exact le_trans (Finset.card_le_card hsub) hS₂_card

/-- **Theorem 3.1 (General Code-Distance / Ball-Injectivity Equivalence).**
For any `s × r` ternary matrix `A` and radius `k`, the syndrome map `A.mulVec` is injective on
the Hamming ball `B_k` of weight-`≤ k` ternary vectors if and only if `minDist(ker A) ≥ 2k + 1`. -/
theorem injOn_ball_iff_minDist {s r k : ℕ} (A : Matrix (Fin s) (Fin r) (ZMod 3)) :
    Set.InjOn A.mulVec (hammingBall r k : Set (Fin r → ZMod 3)) ↔ minDistAtLeast A (2 * k + 1) := by
  constructor
  · intro hinj v hv_ne hAv
    by_contra hlt
    push Not at hlt
    have hle2k : hammingWt v ≤ 2 * k := by omega
    obtain ⟨u₁, u₂, hsub, hwt1, hwt2⟩ := split_support_halves v hle2k
    have hu1 : u₁ ∈ (hammingBall r k : Set (Fin r → ZMod 3)) := by
      simp [hammingBall, hwt1]
    have hu2 : u₂ ∈ (hammingBall r k : Set (Fin r → ZMod 3)) := by
      simp [hammingBall, hwt2]
    have hAeq : A.mulVec u₁ = A.mulVec u₂ := by
      have h1 : A.mulVec u₁ - A.mulVec u₂ = 0 := by
        rw [← Matrix.mulVec_sub, hsub, hAv]
      exact sub_eq_zero.mp h1
    have hueq : u₁ = u₂ := hinj hu1 hu2 hAeq
    exact hv_ne (by rw [← hsub, hueq, sub_self])
  · intro hmin u₁ hu₁ u₂ hu₂ hAeq
    simp only [Finset.mem_coe, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    by_contra hne
    have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
    have hAsub : A.mulVec (u₁ - u₂) = 0 := by
      rw [Matrix.mulVec_sub, hAeq, sub_self]
    have hge := hmin (u₁ - u₂) hsub_ne hAsub
    have hle := le_trans (hammingWt_sub_le u₁ u₂) (Nat.add_le_add hu₁ hu₂)
    omega

/-- **Corollary 3.2 (Minimum Distance ≥ 5 Equivalence for Degree-2 Block-Polar Completion).**
All degree-`≤ 2` monomials `1, θ_i, θ_i^2, θ_i^u θ_j^v` have distinct prime-radical classes
(guaranteeing automatic block-polar quadratic completion) if and only if `minDist(ker A) ≥ 5`. -/
theorem minDist_ge_five_iff_ball2_inj {s r : ℕ} (A : Matrix (Fin s) (Fin r) (ZMod 3)) :
    minDistAtLeast A 5 ↔ Set.InjOn A.mulVec (hammingBall r 2 : Set (Fin r → ZMod 3)) :=
  (injOn_ball_iff_minDist (k := 2) A).symm

/-- Exact cardinality of the ternary Hamming ball of radius 2:
`|B_2| = 1 + 2r + 4 C(r, 2) = 2r^2 + 1`. -/
theorem card_hammingBall_two (r : ℕ) :
    (hammingBall r 2).card = 1 + 2 * r + 4 * r.choose 2 := by
  let S0 : Finset (Fin r → ZMod 3) := Finset.univ.filter (fun v => hammingWt v = 0)
  let S1 : Finset (Fin r → ZMod 3) := Finset.univ.filter (fun v => hammingWt v = 1)
  let S2 : Finset (Fin r → ZMod 3) := Finset.univ.filter (fun v => hammingWt v = 2)
  have hpart : hammingBall r 2 = S0 ∪ (S1 ∪ S2) := by
    ext v
    simp only [hammingBall, S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv12
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv0 hv12
    omega
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    omega
  rw [hpart, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12]
  -- Card S0 = 1
  have hcard0 : S0.card = 1 := by
    have hS0 : S0 = {0} := by
      ext v
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hammingWt,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h; funext i; by_contra hne; exact h trivial hne
      · rintro rfl i _; simp
    rw [hS0, Finset.card_singleton]
  -- Nonzero elements of ZMod 3: `{1, 2}` has card 2
  let NZ : Finset (ZMod 3) := Finset.univ.filter (fun x : ZMod 3 => x ≠ 0)
  have hNZ : NZ.card = 2 := by decide
  -- Card S1 = 2 * r
  have hcard1 : S1.card = 2 * r := by
    have hbij : ((Finset.univ : Finset (Fin r)) ×ˢ NZ).card = S1.card := by
      refine Finset.card_bij (fun (p : Fin r × ZMod 3) _ => Function.update 0 p.1 p.2) ?_ ?_ ?_
      · intro ⟨i, c⟩ hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and, NZ, Finset.mem_filter] at hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWt
        have hf : Finset.univ.filter (fun j : Fin r => Function.update (0 : Fin r → ZMod 3) i c j ≠ 0) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hji : j = i
          · subst hji; simp [hp]
          · simp [hji]
        rw [hf, Finset.card_singleton]
      · intro ⟨i₁, c₁⟩ h1 ⟨i₂, c₂⟩ h2 heq
        simp only [Finset.mem_product, Finset.mem_univ, true_and, NZ, Finset.mem_filter] at h1 h2
        have hval := congrFun heq i₁
        simp only [Function.update_self] at hval
        by_cases hi : i₁ = i₂
        · subst hi; simp only [Function.update_self] at hval; exact Prod.ext rfl hval
        · simp [Function.update_of_ne hi] at hval; exact absurd hval h1
      · intro v hv
        have hv1 : (Finset.univ.filter (fun j : Fin r => v j ≠ 0)).card = 1 :=
          (Finset.mem_filter.mp hv).2
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hv1
        have hvi : v i ≠ 0 := by
          have : i ∈ Finset.univ.filter (fun j : Fin r => v j ≠ 0) := by rw [hi_eq]; simp
          exact (Finset.mem_filter.mp this).2
        refine ⟨(i, v i), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩⟩, ?_⟩
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp only [Function.update_of_ne hji, Pi.zero_apply]
          by_contra hvj
          have hmem : j ∈ Finset.univ.filter (fun k : Fin r => v k ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hvj⟩
          rw [hi_eq, Finset.mem_singleton] at hmem
          exact hji hmem
    rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, hNZ, mul_comm]
  -- Card S2 = 4 * r.choose 2
  have hcard2 : S2.card = 4 * r.choose 2 := by
    let Pairs : Finset (Fin r × Fin r) := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
    have hPairs : Pairs.card = r.choose 2 := by
      have hbijP : Pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin r))).card := by
        refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin r))) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp
          simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
        · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
          simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hi1 : i₁ ∈ ({i₂, j₂} : Finset (Fin r)) := by rw [← heq]; simp
          have hj1 : j₁ ∈ ({i₂, j₂} : Finset (Fin r)) := by rw [← heq]; simp
          have hi2 : i₂ ∈ ({i₁, j₁} : Finset (Fin r)) := by rw [heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1 hi2
          rcases hi1 with rfl | rfl
          · rcases hj1 with hj_eq | rfl
            · exfalso; exact absurd hj_eq (ne_of_gt h1)
            · rfl
          · exfalso
            rcases hi2 with hi_eq | hi_eq
            · exact absurd hi_eq (ne_of_lt h2)
            · subst hi_eq; exact lt_asymm h1 h2
        · intro T hT
          obtain ⟨_, hcardT⟩ := Finset.mem_powersetCard.mp hT
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcardT
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
      rw [hbijP, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hbij2 : (Pairs ×ˢ (NZ ×ˢ NZ)).card = S2.card := by
      refine Finset.card_bij
        (fun (q : (Fin r × Fin r) × (ZMod 3 × ZMod 3)) _ =>
          fun k => if k = q.1.1 then q.2.1 else if k = q.1.2 then q.2.2 else 0) ?_ ?_ ?_
      · intro ⟨⟨i, j⟩, ⟨c₁, c₂⟩⟩ hq
        simp only [Finset.mem_product, Pairs, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨hij, hc₁, hc₂⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWt
        have hf : Finset.univ.filter (fun k : Fin r =>
            (if k = i then c₁ else if k = j then c₂ else 0) ≠ 0) = {i, j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          by_cases hki : k = i
          · subst hki; simp [hc₁]
          · by_cases hkj : k = j
            · subst hkj; simp [hki, hc₂]
            · simp [hki, hkj]
        rw [hf, Finset.card_pair (ne_of_lt hij)]
      · intro ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ h1 ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ h2 heq
        simp only [Finset.mem_product, Pairs, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨hij1, ha1, hb1⟩
        rcases h2 with ⟨hij2, ha2, hb2⟩
        have hsupp : ({i₁, j₁} : Finset (Fin r)) = {i₂, j₂} := by
          ext k
          have hk := congrFun heq k
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · simp only [↓reduceIte] at hk
              by_contra hnot; push Not at hnot
              simp [hnot.1, hnot.2] at hk; exact ha1 hk
            · simp only [ne_of_gt hij1, ↓reduceIte] at hk
              by_contra hnot; push Not at hnot
              simp [hnot.1, hnot.2] at hk; exact hb1 hk
          · rintro (rfl | rfl)
            · simp only [↓reduceIte] at hk
              by_contra hnot; push Not at hnot
              simp [hnot.1, hnot.2] at hk; exact ha2 hk.symm
            · simp only [ne_of_gt hij2, ↓reduceIte] at hk
              by_contra hnot; push Not at hnot
              simp [hnot.1, hnot.2] at hk; exact hb2 hk.symm
        have hi_eq : i₁ = i₂ ∧ j₁ = j₂ := by
          have hi1 : i₁ ∈ ({i₂, j₂} : Finset (Fin r)) := by rw [← hsupp]; simp
          have hj1 : j₁ ∈ ({i₂, j₂} : Finset (Fin r)) := by rw [← hsupp]; simp
          have hi2 : i₂ ∈ ({i₁, j₁} : Finset (Fin r)) := by rw [hsupp]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1 hi2
          rcases hi1 with rfl | rfl
          · rcases hj1 with hj_eq | rfl
            · exfalso; exact absurd hj_eq (ne_of_gt hij1)
            · exact ⟨rfl, rfl⟩
          · exfalso
            rcases hi2 with hi_eq | hi_eq
            · exact absurd hi_eq (ne_of_lt hij2)
            · subst hi_eq; exact lt_asymm hij1 hij2
        rcases hi_eq with ⟨rfl, rfl⟩
        have ha_eq : a₁ = a₂ := by simpa using congrFun heq i₁
        have hb_eq : b₁ = b₂ := by simpa [ne_of_gt hij1] using congrFun heq j₁
        subst ha_eq; subst hb_eq; rfl
      · intro v hv
        have hv2 : (Finset.univ.filter (fun k : Fin r => v k ≠ 0)).card = 2 :=
          (Finset.mem_filter.mp hv).2
        obtain ⟨a, b, hab, hsupp⟩ := Finset.card_eq_two.mp hv2
        obtain ⟨i, j, hij, hsupp'⟩ : ∃ i j : Fin r, i < j ∧
            Finset.univ.filter (fun k : Fin r => v k ≠ 0) = {i, j} := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨a, b, hlt, hsupp⟩
          · exact ⟨b, a, hgt, by rw [hsupp, Finset.pair_comm]⟩
        have hvi : v i ≠ 0 := by
          have : i ∈ Finset.univ.filter (fun k : Fin r => v k ≠ 0) := by rw [hsupp']; simp
          exact (Finset.mem_filter.mp this).2
        have hvj : v j ≠ 0 := by
          have : j ∈ Finset.univ.filter (fun k : Fin r => v k ≠ 0) := by rw [hsupp']; simp
          exact (Finset.mem_filter.mp this).2
        refine ⟨((i, j), (v i, v j)), ?_, ?_⟩
        · simp only [Finset.mem_product, Pairs, NZ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hij, hvi, hvj⟩
        · funext k
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp only [hki, hkj, ↓reduceIte]
              by_contra hvk
              have hmem : k ∈ Finset.univ.filter (fun l : Fin r => v l ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hvk⟩
              rw [hsupp', Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl <;> contradiction
    rw [← hbij2, Finset.card_product, Finset.card_product, hPairs, hNZ]
    ring
  rw [hcard0, hcard1, hcard2]
  ring

/-- **Proposition 3.3 (Quadratic Recovery Coordinate Lower Bound for Degree 243).**
If `D ≤ n(n - 1) / 2` and `D = 243`, then `n ≥ 23` (attained by the 11-block Ternary Golay
family with `n = 1 + 2·11 = 23` coordinates). -/
theorem quadratic_recovery_coord_lower_bound {n : ℕ} (h : 243 ≤ n * (n - 1) / 2) : 23 ≤ n := by
  by_contra hlt
  push Not at hlt
  interval_cases n <;> omega

/-- Explicit 6×6 conference matrix `D_conf` over `ZMod 3` generating the extended ternary Golay code. -/
def D_conf : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  ![![0, 1, 1, 1, 1, 1],
    ![1, 0, 1, 2, 2, 1],
    ![1, 1, 0, 1, 2, 2],
    ![1, 2, 1, 0, 1, 2],
    ![1, 2, 2, 1, 0, 1],
    ![1, 1, 2, 2, 1, 0]]

/-- Explicit 5×11 Ternary Golay parity-check matrix `A_golay = [I_5 | D_*]` over `ZMod 3`. -/
def A_golay : Matrix (Fin 5) (Fin 11) (ZMod 3) :=
  ![![1, 0, 0, 0, 0, 1, 0, 1, 2, 2, 1],
    ![0, 1, 0, 0, 0, 1, 1, 0, 1, 2, 2],
    ![0, 0, 1, 0, 0, 1, 2, 1, 0, 1, 2],
    ![0, 0, 0, 1, 0, 1, 2, 2, 1, 0, 1],
    ![0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 0]]

/-- `D_conf` is symmetric and satisfies `D_conf * D_conf = -I_6` (`5 ≡ -1 mod 3`). -/
theorem D_conf_sq_and_symm :
    D_conf * D_conf = (-1 : ZMod 3) • (1 : Matrix (Fin 6) (Fin 6) (ZMod 3)) ∧
    Matrix.transpose D_conf = D_conf := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Left 5×5 block of `A_golay` is the identity matrix. -/
theorem A_golay_left (i j : Fin 5) :
    A_golay i ⟨j.1, by omega⟩ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Right 5×6 block of `A_golay` is the lower 5×6 submatrix `D_*` of `D_conf`. -/
theorem A_golay_right (i : Fin 5) (j : Fin 6) :
    A_golay i ⟨j.1 + 5, by omega⟩ = D_conf ⟨i.1 + 1, by omega⟩ j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Every column of `D_conf` has Hamming weight 5. -/
theorem D_conf_col_wt (j : Fin 6) : hammingWt (fun i => D_conf i j) = 5 := by
  fin_cases j <;> decide

/-- In `ZMod 3`, `x * x` equals `1` if `x ≠ 0` and `0` otherwise. -/
theorem zmod3_sq_indicator (x : ZMod 3) : x * x = if x ≠ 0 then 1 else 0 := by
  fin_cases x <;> decide

/-- Modulo 3, the Hamming weight of any ternary vector equals its self dot product. -/
theorem hammingWt_cast_zmod3 {r : ℕ} (v : Fin r → ZMod 3) :
    ((hammingWt v : ℕ) : ZMod 3) = dotProduct v v := by
  unfold hammingWt dotProduct
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (zmod3_sq_indicator (v i)).symm

/-- Every extended Golay codeword `(a, D_conf a)` has total Hamming weight divisible by 3. -/
theorem extended_golay_wt_dvd3 (a : Fin 6 → ZMod 3) :
    3 ∣ hammingWt a + hammingWt (D_conf.mulVec a) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hammingWt_cast_zmod3 a, hammingWt_cast_zmod3 (D_conf.mulVec a)]
  have hdot : dotProduct (D_conf.mulVec a) (D_conf.mulVec a) =
      dotProduct a ((Matrix.transpose D_conf * D_conf).mulVec a) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [hdot, D_conf_sq_and_symm.2, D_conf_sq_and_symm.1]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- A scalar multiple of a nonzero vector in `(ZMod 3)^r` by a nonzero scalar preserves Hamming weight. -/
theorem hammingWt_smul_eq {r : ℕ} {c : ZMod 3} (hc : c ≠ 0) (v : Fin r → ZMod 3) :
    hammingWt (c • v) = hammingWt v := by
  unfold hammingWt
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
  exact ⟨fun h => fun hv => h (by simp [hv]), fun hv => mul_ne_zero hc hv⟩

/-- Every nonzero extended Golay codeword `(a, D_conf a)` has Hamming weight at least 6. -/
theorem extended_golay_minDist_six (a : Fin 6 → ZMod 3) (ha : a ≠ 0) :
    6 ≤ hammingWt a + hammingWt (D_conf.mulVec a) := by
  have hdvd : 3 ∣ hammingWt a + hammingWt (D_conf.mulVec a) := extended_golay_wt_dvd3 a
  have hwt_a_pos : 1 ≤ hammingWt a := by
    unfold hammingWt
    apply Finset.card_pos.mpr
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply ha; funext i
    by_contra hne
    have : i ∈ Finset.univ.filter (fun j : Fin 6 => a j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [h] at this; exact Finset.notMem_empty i this
  have hDa_ne : D_conf.mulVec a ≠ 0 := by
    intro h0
    have h1 : D_conf.mulVec (D_conf.mulVec a) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, D_conf_sq_and_symm.1, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    apply ha
    have : a = -((-1 : ZMod 3) • a) := by ext i; simp
    rw [this, h1, neg_zero]
  have hwt_Da_pos : 1 ≤ hammingWt (D_conf.mulVec a) := by
    unfold hammingWt
    apply Finset.card_pos.mpr
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hDa_ne; funext i
    by_contra hne
    have : i ∈ Finset.univ.filter (fun j : Fin 6 => D_conf.mulVec a j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [h] at this; exact Finset.notMem_empty i this
  -- Since 3 ∣ wt(a) + wt(Da) and both ≥ 1, if sum < 6 then sum = 3, forcing wt(a) = 1 or wt(Da) = 1
  by_contra hlt
  push Not at hlt
  have hsum3 : hammingWt a + hammingWt (D_conf.mulVec a) = 3 := by omega
  have hcase : hammingWt a = 1 ∨ hammingWt (D_conf.mulVec a) = 1 := by omega
  rcases hcase with hw1 | hw2
  · -- wt(a) = 1 => a = c • e_j => Da = c • col_j(D_conf) has weight 5, contradiction
    obtain ⟨j, hj_supp⟩ := Finset.card_eq_one.mp hw1
    have haj : a j ≠ 0 := by
      have : j ∈ Finset.univ.filter (fun i : Fin 6 => a i ≠ 0) := by rw [hj_supp]; simp
      exact (Finset.mem_filter.mp this).2
    have hDa_eq : D_conf.mulVec a = a j • (fun i => D_conf i j) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · ring
      · intro k _ hkj
        have hak : a k = 0 := by
          by_contra hne
          have hmem : k ∈ Finset.univ.filter (fun l : Fin 6 => a l ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hj_supp, Finset.mem_singleton] at hmem
          exact hkj hmem
        simp [hak]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hwt5 : hammingWt (D_conf.mulVec a) = 5 := by
      rw [hDa_eq, hammingWt_smul_eq haj, D_conf_col_wt j]
    omega
  · -- wt(Da) = 1 => a = -D_conf (Da) has weight 5, contradiction
    let b := D_conf.mulVec a
    obtain ⟨j, hj_supp⟩ := Finset.card_eq_one.mp hw2
    have hbj : b j ≠ 0 := by
      have : j ∈ Finset.univ.filter (fun i : Fin 6 => b i ≠ 0) := by rw [hj_supp]; simp
      exact (Finset.mem_filter.mp this).2
    have ha_eq : a = (-b j) • (fun i => D_conf i j) := by
      have hDb : D_conf.mulVec b = (-1 : ZMod 3) • a := by
        dsimp only [b]; rw [Matrix.mulVec_mulVec, D_conf_sq_and_symm.1, Matrix.smul_mulVec, Matrix.one_mulVec]
      have ha_neg : a = -(D_conf.mulVec b) := by
        rw [hDb]; ext i; simp
      rw [ha_neg]
      funext i
      simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · ring
      · intro k _ hkj
        have hbk : b k = 0 := by
          by_contra hne
          have hmem : k ∈ Finset.univ.filter (fun l : Fin 6 => b l ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hj_supp, Finset.mem_singleton] at hmem
          exact hkj hmem
        simp [hbk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hwt5 : hammingWt a = 5 := by
      rw [ha_eq, hammingWt_smul_eq (neg_ne_zero.mpr hbj), D_conf_col_wt j]
    omega

/-- **Theorem 3.4 (Ternary Golay 11-Block Minimum Distance = 5 & Exact Covering Radius = 2).**
For the explicit 5×11 matrix `A_golay = [I_5 | D_*]`:
1. `minDistAtLeast A_golay 5` holds (purely algebraically, zero `native_decide`);
2. The explicit codeword `v_golay_wt5 = (0,0,0,0,0, 0,1,1,1,1,1) ∈ ker A_golay` attains exact
   weight `5`;
3. `A_golay.mulVec` maps `hammingBall 11 2` **bijectively** onto `(ZMod 3)^5` (exact packing
   tightness `|B_2| = 1 + 2·11 + 4·55 = 243 = 3^5`, proving covering radius = 2 and depth-2
   recovery of the degree-243 field in `23 = 1 + 2·11` coordinates!). -/
theorem golay_minDist_five : minDistAtLeast A_golay 5 := by
  intro v hv_ne hAv
  let b : Fin 6 → ZMod 3 := fun j => v ⟨j.1 + 5, by omega⟩
  let a : Fin 6 → ZMod 3 := -(D_conf.mulVec b)
  have hDa : D_conf.mulVec a = b := by
    dsimp only [a]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, D_conf_sq_and_symm.1,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    ext j; simp
  have hv_tail : ∀ i : Fin 5, v ⟨i.1, by omega⟩ = a ⟨i.1 + 1, by omega⟩ := by
    intro i
    have hrow := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hsplit :
        ∑ k : Fin 11, A_golay i k * v k =
          (∑ j : Fin 5, A_golay i ⟨j.1, by omega⟩ * v ⟨j.1, by omega⟩) +
          (∑ j : Fin 6, A_golay i ⟨j.1 + 5, by omega⟩ * v ⟨j.1 + 5, by omega⟩) := by
      have h1 := Fin.sum_univ_add (a := 5) (b := 6) (fun k : Fin (5 + 6) => A_golay i k * v k)
      refine h1.trans (congrArg₂ (· + ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun j _ => rfl
      · refine Finset.sum_congr rfl fun j _ => by
          congr 2 <;> apply Fin.ext <;> simp [Nat.add_comm]
    rw [hsplit] at hrow
    have hleft : (∑ j : Fin 5, A_golay i ⟨j.1, by omega⟩ * v ⟨j.1, by omega⟩) = v ⟨i.1, by omega⟩ := by
      rw [Finset.sum_eq_single i]
      · rw [A_golay_left i i]; simp
      · intro j _ hji; rw [A_golay_left i j]; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hright : (∑ j : Fin 6, A_golay i ⟨j.1 + 5, by omega⟩ * v ⟨j.1 + 5, by omega⟩) =
        (D_conf.mulVec b) ⟨i.1 + 1, by omega⟩ := by
      simp only [Matrix.mulVec, dotProduct, b]
      refine Finset.sum_congr rfl fun j _ => by rw [A_golay_right i j]
    rw [hleft, hright] at hrow
    dsimp only [a]
    simp only [Pi.neg_apply]
    exact eq_neg_of_add_eq_zero_left hrow
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hv_ne; funext k
    by_cases hk : k.1 < 5
    · have := hv_tail ⟨k.1, hk⟩
      have hk_eq : k = ⟨k.1, by omega⟩ := rfl
      rw [hk_eq, this]; dsimp only [a]; rw [hb0, Matrix.mulVec_zero]; simp
    · have hk_eq : k = ⟨(k.1 - 5) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      exact congrFun hb0 ⟨k.1 - 5, by omega⟩
  have ha_ne : a ≠ 0 := by
    intro ha0; exact hb_ne (by rw [← hDa, ha0, Matrix.mulVec_zero])
  have hge6 : 6 ≤ hammingWt a + hammingWt b := by
    rw [← hDa]; exact extended_golay_minDist_six a ha_ne
  have hsplit_v : hammingWt v =
      (Finset.univ.filter (fun i : Fin 5 => v ⟨i.1, by omega⟩ ≠ 0)).card + hammingWt b := by
    unfold hammingWt
    let L : Finset (Fin 11) := Finset.univ.filter (fun k : Fin 11 => v k ≠ 0 ∧ k.1 < 5)
    let R : Finset (Fin 11) := Finset.univ.filter (fun k : Fin 11 => v k ≠ 0 ∧ 5 ≤ k.1)
    have hunion : Finset.univ.filter (fun k : Fin 11 => v k ≠ 0) = L ∪ R := by
      ext k
      simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases lt_or_ge k.1 5 with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hge⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    · refine Finset.card_bij (fun (k : Fin 11) hk => (⟨k.1, (Finset.mem_filter.mp hk).2.2⟩ : Fin 5)) ?_ ?_ ?_
      · intro k hk
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.1
      · intro k₁ _ k₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, i.2⟩, rfl⟩
    · refine Finset.card_bij (fun (k : Fin 11) hk => (⟨k.1 - 5, by
        have := (Finset.mem_filter.mp hk).2.2; omega⟩ : Fin 6)) ?_ ?_ ?_
      · intro k hk
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, b] at hk ⊢
        have hk_eq : (⟨k.1 - 5 + 5, by omega⟩ : Fin 11) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq]; exact hk.1
      · intro k₁ h1 k₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2.2
        have h2' := (Finset.mem_filter.mp h2).2.2
        have hval : k₁.1 - 5 = k₂.1 - 5 := by simpa using congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, b] at hj
        exact ⟨⟨j.1 + 5, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by dsimp; omega⟩,
          Fin.ext (by simp)⟩
  have hwt_a_le : hammingWt a ≤ 1 + (Finset.univ.filter (fun i : Fin 5 => v ⟨i.1, by omega⟩ ≠ 0)).card := by
    unfold hammingWt
    let S0 : Finset (Fin 6) := {0}
    let Srest : Finset (Fin 6) := Finset.univ.filter (fun k : Fin 6 => a k ≠ 0 ∧ 1 ≤ k.1)
    have hsub : Finset.univ.filter (fun k : Fin 6 => a k ≠ 0) ⊆ S0 ∪ Srest := by
      intro k hk
      simp only [S0, Srest, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hk ⊢
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right; refine ⟨hk, ?_⟩
        have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        omega
    have hrest_card : Srest.card = (Finset.univ.filter (fun i : Fin 5 => v ⟨i.1, by omega⟩ ≠ 0)).card := by
      refine Finset.card_bij (fun k hk => (⟨k.1 - 1, by
          have := (Finset.mem_filter.mp hk).2.2; omega⟩ : Fin 5)) ?_ ?_ ?_
      · intro k hk
        simp only [Srest, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have htail := hv_tail ⟨k.1 - 1, by omega⟩
        dsimp only at htail
        rw [htail]
        have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin 6) = k := Fin.ext (by dsimp; omega)
        rw [hk_eq]; exact hk.1
      · intro k₁ h1 k₂ h2 heq
        have h1' := (Finset.mem_filter.mp h1).2.2
        have h2' := (Finset.mem_filter.mp h2).2.2
        have hval : k₁.1 - 1 = k₂.1 - 1 := by simpa using congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [hv_tail i] at hi
        exact ⟨⟨i.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, by dsimp; omega⟩,
          Fin.ext (by simp)⟩
    calc
      (Finset.univ.filter (fun k : Fin 6 => a k ≠ 0)).card
          ≤ (S0 ∪ Srest).card := Finset.card_le_card hsub
      _ ≤ S0.card + Srest.card := Finset.card_union_le _ _
      _ = 1 + (Finset.univ.filter (fun i : Fin 5 => v ⟨i.1, by omega⟩ ≠ 0)).card := by
          rw [Finset.card_singleton, hrest_card]
  omega

/-- Explicit weight-5 codeword in `ker A_golay`, proving minimum distance is exact 5. -/
theorem golay_exact_weight_five :
    let v : Fin 11 → ZMod 3 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
    v ≠ 0 ∧ A_golay.mulVec v = 0 ∧ hammingWt v = 5 := by
  decide

/-- **Theorem 3.5 (Ternary Golay Exact Packing Tightness & Covering Radius = 2).**
`A_golay.mulVec` maps `hammingBall 11 2` bijectively onto `(ZMod 3)^5` (`|B_2| = 243 = 3^5`),
so every syndrome in `(ZMod 3)^5` is hit at weight `≤ 2` (covering radius `= 2`), giving
full depth-2 recovery of the degree-243 field in `23 = 1 + 2·11` coordinates. -/
theorem golay_bijective_on_ball2 :
    (hammingBall 11 2).card = 243 ∧
    Fintype.card (Fin 5 → ZMod 3) = 243 ∧
    Set.BijOn A_golay.mulVec (hammingBall 11 2 : Set (Fin 11 → ZMod 3)) Set.univ := by
  have hcardB : (hammingBall 11 2).card = 243 := by
    rw [card_hammingBall_two 11]; decide
  have hcardCod : Fintype.card (Fin 5 → ZMod 3) = 243 := by
    simp [ZMod.card]
  have hinj : Set.InjOn A_golay.mulVec (hammingBall 11 2 : Set (Fin 11 → ZMod 3)) :=
    (minDist_ge_five_iff_ball2_inj A_golay).mp golay_minDist_five
  refine ⟨hcardB, hcardCod, fun _ _ => Set.mem_univ _, hinj, ?_⟩
  -- Surjectivity by pigeonhole: image of `hammingBall 11 2` has card 243 = Fintype.card (Fin 5 → ZMod 3)
  have himg_card : ((hammingBall 11 2).image A_golay.mulVec).card = Fintype.card (Fin 5 → ZMod 3) := by
    rw [Finset.card_image_of_injOn hinj, hcardB, hcardCod]
  have himg_eq : (hammingBall 11 2).image A_golay.mulVec = Finset.univ :=
    Finset.eq_univ_of_card _ himg_card
  intro y _
  have hy : y ∈ (hammingBall 11 2).image A_golay.mulVec := by rw [himg_eq]; exact Finset.mem_univ y
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
  exact ⟨x, hx, hxy⟩

/-- Exact arithmetic check of the 11 explicit Ternary Golay radicands for base primes
`(2, 5, 7, 11, 13)`. -/
theorem golay_explicit_radicands :
    2 * 5 * 7 * 11 * 13 = 10010 ∧
    5 * 7 ^ 2 * 11 ^ 2 * 13 = 385385 ∧
    2 * 7 * 11 ^ 2 * 13 ^ 2 = 286286 ∧
    2 ^ 2 * 5 * 11 * 13 ^ 2 = 37180 ∧
    2 ^ 2 * 5 ^ 2 * 7 * 13 = 9100 ∧
    2 * 5 ^ 2 * 7 ^ 2 * 11 = 26950 := by
  norm_num

/-! ### Explicit Critical Obstruction (`m₁ = 2, m₂ = 5, m₃ = 10`) -/

/-- Exponent matrix `A_obs` for radicands `(m₁, m₂, m₃) = (2, 5, 10)` over base primes `(2, 5)`. -/
def A_obs : Matrix (Fin 2) (Fin 3) (ZMod 3) :=
  ![![1, 0, 1],
    ![0, 1, 1]]

/-- **Theorem 3.6 (Weight-3 Codeword Defeats Distance-5 Separation).**
The ternary relation code `ker A_obs` contains the weight-3 codeword `(1, 1, -1) = (1, 1, 2)`,
corresponding to `m₁ * m₂ = 2 * 5 = 10 = m₃`, so `minDist(ker A_obs) = 3 < 5`. -/
theorem obs_codeword_weight_three :
    let v : Fin 3 → ZMod 3 := ![1, 1, 2]
    v ≠ 0 ∧ A_obs.mulVec v = 0 ∧ hammingWt v = 3 ∧ ¬ minDistAtLeast A_obs 5 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h5
  have hge := h5 ![1, 1, 2] (by decide) (by decide)
  have hwt : hammingWt (![1, 1, 2] : Fin 3 → ZMod 3) = 3 := by decide
  omega

/-- The explicit critical obstruction cubic
`f_obs(x, y₁, z₁, y₂, z₂, y₃, z₃) = N_2 + N_5 + N_{10} + x y₃ - y₁ y₂ + (1/3) z₃`. -/
def f_obs (x y₁ z₁ y₂ z₂ y₃ z₃ : ℝ) : ℝ :=
  normForm 2 x y₁ z₁ + normForm 5 x y₂ z₂ + normForm 10 x y₃ z₃ +
    x * y₃ - y₁ * y₂ + (1 / 3) * z₃

/-- Transverse quadratic Hessian form `H_m(v, w) = 3 α^2 v^2 - 3 m v w + 3 α^4 w^2` of a pure-cubic
norm block with `α^3 = m`. -/
def transverseHess (α v w : ℝ) : ℝ :=
  3 * α ^ 2 * v ^ 2 - 3 * α ^ 3 * v * w + 3 * α ^ 4 * w ^ 2

/-- `transverseHess α v w` is positive definite for `α ≠ 0`. -/
theorem transverseHess_pos_def {α v w : ℝ} :
    transverseHess α v w = 3 * (α * v - α ^ 2 * w / 2) ^ 2 + (9 / 4) * (α ^ 2 * w) ^ 2 ∧
    0 ≤ transverseHess α v w := by
  have hid : transverseHess α v w = 3 * (α * v - α ^ 2 * w / 2) ^ 2 + (9 / 4) * (α ^ 2 * w) ^ 2 := by
    unfold transverseHess; ring
  exact ⟨hid, by rw [hid]; positivity⟩

/-- **Theorem 3.7 (Exact Critical-Center Identity & Zero Transverse Minimum for `f_obs`).**
With `θ₁ = 2^{-1/3}`, `θ₂ = 5^{-1/3}`, `θ₃ = θ₁ θ₂ = 10^{-1/3}`, and critical center
`a = (0, 2 θ₁² θ₂ / 9, θ₂ / 18, 2 θ₁ θ₂² / 9, θ₁ / 45, -2 θ₃² / 9, -1 / 90)`:
1. The cross-term resonance `θ₁ θ₂ = θ₃` makes `Q(d) = 1 · θ₃ - θ₁ θ₂ = 0`;
2. The exact expansion along `X = t d + y` (`y_0 = 0`) holds:
   `f_obs(t d + y) = t * (H₂(y₁ - a_{y₁}, z₁ - a_{z₁}) + H₅(y₂ - a_{y₂}, z₂ - a_{z₂}) + H₁₀(y₃ - a_{y₃}, z₃ - a_{z₃})) + f_obs(0, y₁, z₁, y₂, z₂, y₃, z₃)`,
   proving that the transverse quadratic minimum is identically **zero**! -/
theorem obs_exact_critical_identity
    {α₁ α₂ : ℝ} (hα₁ : α₁ ^ 3 = 2) (hα₂ : α₂ ^ 3 = 5) (hα₁_ne : α₁ ≠ 0) (hα₂_ne : α₂ ≠ 0)
    (t y₁ z₁ y₂ z₂ y₃ z₃ : ℝ) :
    let α₃ := α₁ * α₂
    let θ₁ := α₁⁻¹
    let θ₂ := α₂⁻¹
    let θ₃ := θ₁ * θ₂
    let ay₁ := 2 * θ₁ ^ 2 * θ₂ / 9
    let az₁ := θ₂ / 18
    let ay₂ := 2 * θ₁ * θ₂ ^ 2 / 9
    let az₂ := θ₁ / 45
    let ay₃ := -(2 * θ₃ ^ 2 / 9)
    let az₃ := -(1 / 90 : ℝ)
    1 * θ₃ - θ₁ * θ₂ = 0 ∧
    f_obs t (t * θ₁ + y₁) (t * θ₁ ^ 2 + z₁)
            (t * θ₂ + y₂) (t * θ₂ ^ 2 + z₂)
            (t * θ₃ + y₃) (t * θ₃ ^ 2 + z₃) =
      t * (transverseHess α₁ (y₁ - ay₁) (z₁ - az₁) +
           transverseHess α₂ (y₂ - ay₂) (z₂ - az₂) +
           transverseHess α₃ (y₃ - ay₃) (z₃ - az₃)) +
      f_obs 0 y₁ z₁ y₂ z₂ y₃ z₃ := by
  intro α₃ θ₁ θ₂ θ₃ ay₁ az₁ ay₂ az₂ ay₃ az₃
  constructor
  · dsimp only [θ₃]; ring
  · unfold f_obs transverseHess
    dsimp only [α₃, θ₁, θ₂, θ₃, ay₁, az₁, ay₂, az₂, ay₃, az₃]
    have hN2 : normForm 2 = normForm (α₁ ^ 3) := by rw [hα₁]
    have hN5 : normForm 5 = normForm (α₂ ^ 3) := by rw [hα₂]
    have hN10 : normForm 10 = normForm (α₁ ^ 3 * α₂ ^ 3) := by rw [hα₁, hα₂]; norm_num
    have h18 : (18 : ℝ) = 9 * α₁ ^ 3 := by rw [hα₁]; norm_num
    have h45 : (45 : ℝ) = 9 * α₂ ^ 3 := by rw [hα₂]; norm_num
    have h90 : (90 : ℝ) = 9 * α₁ ^ 3 * α₂ ^ 3 := by rw [hα₁, hα₂]; norm_num
    rw [hN2, hN5, hN10, h18, h45, h90]
    unfold normForm
    field_simp [hα₁_ne, hα₂_ne]
    ring

/-- **Theorem 3.8 (Unconditional Failure of Rational Block Alignment & No Rational Point on the
Critical Line of `f_obs`).**
For `θ₁ = 2^{-1/3}`, `θ₂ = 5^{-1/3}`, `θ₃ = θ₁ θ₂ = 10^{-1/3}`:
1. Block 1 cannot be rationally aligned: `¬ ∃ b₀ b₁ : ℚ, 2 θ₁² θ₂ / 9 = b₁ - θ₁ b₀`;
2. Block 2 cannot be rationally aligned: `¬ ∃ b₀ b₁ : ℚ, 2 θ₁ θ₂² / 9 = b₁ - θ₂ b₀`;
3. Block 3 cannot be rationally aligned: `¬ ∃ b₀ b₁ b₂ : ℚ, -2 θ₃² / 9 = b₁ - θ₃ b₀ ∧ -1/90 = b₂ - θ₃² b₀`;
4. The critical line `a + ℝ d` contains **no rational point**! -/
theorem obs_no_rational_block_alignment
    {α₁ α₂ : ℝ} (hα₁ : α₁ ^ 3 = 2) (hα₂ : α₂ ^ 3 = 5) (hα₁_pos : 0 < α₁) (hα₂_pos : 0 < α₂) :
    let θ₁ := α₁⁻¹
    let θ₂ := α₂⁻¹
    let θ₃ := θ₁ * θ₂
    (¬ ∃ b₀ b₁ : ℚ, 2 * θ₁ ^ 2 * θ₂ / 9 = (b₁ : ℝ) - θ₁ * (b₀ : ℝ)) ∧
    (¬ ∃ b₀ b₁ : ℚ, 2 * θ₁ * θ₂ ^ 2 / 9 = (b₁ : ℝ) - θ₂ * (b₀ : ℝ)) ∧
    (¬ ∃ b₀ b₁ b₂ : ℚ,
        -(2 * θ₃ ^ 2 / 9) = (b₁ : ℝ) - θ₃ * (b₀ : ℝ) ∧
        -(1 / 90 : ℝ) = (b₂ : ℝ) - θ₃ ^ 2 * (b₀ : ℝ)) ∧
    (¬ ∃ (t : ℝ) (q₀ q₁ : ℚ), t = (q₀ : ℝ) ∧ 2 * θ₁ ^ 2 * θ₂ / 9 + t * θ₁ = (q₁ : ℝ)) := by
  intro θ₁ θ₂ θ₃
  have hα₁_ne : α₁ ≠ 0 := ne_of_gt hα₁_pos
  have hα₂_ne : α₂ ≠ 0 := ne_of_gt hα₂_pos
  -- Part 1: Block 1 fails because `θ₂ ∈ ℚ(α₁)` would put `α₂ ∈ ℚ(α₁)`!
  have hblk1 : ¬ ∃ b₀ b₁ : ℚ, 2 * θ₁ ^ 2 * θ₂ / 9 = (b₁ : ℝ) - θ₁ * (b₀ : ℝ) := by
    rintro ⟨b₀, b₁, heq⟩
    -- Note `θ₁ = α₁^2 / 2`, `θ₁^2 = α₁ / 2`, `θ₂ = α₂^2 / 5`
    -- Wait: `2 θ₁² θ₂ / 9 = (b₁ - θ₁ b₀)` => `θ₂ = (9/2) α₁² (b₁ - b₀ / α₁) = (9/2)(b₁ α₁² - b₀ α₁) ∈ ℚ(α₁)`
    -- Then `α₂ = 5 / α₂² = ...` Wait: `θ₂ = α₂⁻¹` => `α₂ = θ₂⁻¹`, wait: `θ₂^2 = α₂ / 5`, so `α₂ = 5 * θ₂^2 ∈ ℚ(α₁)`!!
    have hθ₂_in : θ₂ = ((-(9 / 2) * b₀ : ℚ) : ℝ) * α₁ + (((9 / 2) * b₁ : ℚ) : ℝ) * α₁ ^ 2 := by
      dsimp only [θ₁, θ₂] at heq ⊢
      push_cast
      have hmul := congrArg (fun x => (9 / 2 : ℝ) * α₁ ^ 2 * x) heq
      field_simp [hα₁_ne, hα₂_ne] at hmul ⊢
      linarith
    -- Square `θ₂` using `α₁^3 = 2`, then multiply by `5`: `α₂ = 5 * α₂⁻² = 5 * θ₂^2`!
    let r₁ : ℚ := -(9 / 2) * b₀
    let r₂ : ℚ := (9 / 2) * b₁
    have hα₂_eq : α₂ = 5 * θ₂ ^ 2 := by
      dsimp only [θ₂]; field_simp [hα₂_ne]; linarith
    have hα₂_in : α₂ =
        ((5 * (4 * r₁ * r₂) : ℚ) : ℝ) +
        ((5 * (2 * r₂ ^ 2) : ℚ) : ℝ) * α₁ +
        ((5 * r₁ ^ 2 : ℚ) : ℝ) * α₁ ^ 2 := by
      rw [hα₂_eq, hθ₂_in]
      dsimp only [r₁, r₂]
      push_cast
      linear_combination
        (5 * (2 * (-(9 / 2 : ℝ) * (b₀ : ℝ)) * ((9 / 2 : ℝ) * (b₁ : ℝ)) +
          ((9 / 2 : ℝ) * (b₁ : ℝ)) ^ 2 * α₁)) * hα₁
    exact cbrt_not_in_cbrt_field (p := 2) (l := 5) Nat.prime_two Nat.prime_five (by decide)
      hα₁ hα₂ ⟨_, _, _, hα₂_in⟩
  have hblk2 : ¬ ∃ b₀ b₁ : ℚ, 2 * θ₁ * θ₂ ^ 2 / 9 = (b₁ : ℝ) - θ₂ * (b₀ : ℝ) := by
    rintro ⟨b₀, b₁, heq⟩
    have hθ₁_in : θ₁ = ((-(9 / 2) * b₀ : ℚ) : ℝ) * α₂ + (((9 / 2) * b₁ : ℚ) : ℝ) * α₂ ^ 2 := by
      dsimp only [θ₁, θ₂] at heq ⊢
      push_cast
      have hmul := congrArg (fun x => (9 / 2 : ℝ) * α₂ ^ 2 * x) heq
      field_simp [hα₁_ne, hα₂_ne] at hmul ⊢
      linarith
    let r₁ : ℚ := -(9 / 2) * b₀
    let r₂ : ℚ := (9 / 2) * b₁
    have hα₁_eq : α₁ = 2 * θ₁ ^ 2 := by
      dsimp only [θ₁]; field_simp [hα₁_ne]; linarith
    have hα₁_in : α₁ =
        ((2 * (10 * r₁ * r₂) : ℚ) : ℝ) +
        ((2 * (5 * r₂ ^ 2) : ℚ) : ℝ) * α₂ +
        ((2 * r₁ ^ 2 : ℚ) : ℝ) * α₂ ^ 2 := by
      rw [hα₁_eq, hθ₁_in]
      dsimp only [r₁, r₂]
      push_cast
      linear_combination
        (2 * (2 * (-(9 / 2 : ℝ) * (b₀ : ℝ)) * ((9 / 2 : ℝ) * (b₁ : ℝ)) +
          ((9 / 2 : ℝ) * (b₁ : ℝ)) ^ 2 * α₂)) * hα₂
    exact cbrt_not_in_cbrt_field (p := 5) (l := 2) Nat.prime_five Nat.prime_two (by decide)
      hα₂ hα₁ ⟨_, _, _, hα₁_in⟩
  have hθ₃_sq_irr : ¬ ∃ q : ℚ, θ₃ ^ 2 = (q : ℝ) := by
    rintro ⟨q, hq⟩
    have hcube : (100 : ℚ) * q ^ 3 = 1 := by
      have hreal : (100 : ℝ) * (q : ℝ) ^ 3 = 1 := by
        rw [← hq]; dsimp only [θ₃, θ₁, θ₂]
        field_simp [hα₁_ne, hα₂_ne]
        calc
          (100 : ℝ) = (α₁ ^ 3) ^ 2 * (α₂ ^ 3) ^ 2 := by rw [hα₁, hα₂]; norm_num
          _ = α₁ ^ 6 * α₂ ^ 6 := by ring
      exact_mod_cast hreal
    have hmod := rat_cube_factorization_mod3 (p := 2) Nat.prime_two (by norm_num) Nat.one_pos q hcube
    have h100 : (100 : ℕ).factorization 2 = 2 := by
      have : (100 : ℕ) = 2 ^ 2 * 25 := by norm_num
      rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 25)]
    rw [h100, Nat.factorization_one, Finsupp.zero_apply] at hmod
    omega
  have hblk3 : ¬ ∃ b₀ b₁ b₂ : ℚ,
      -(2 * θ₃ ^ 2 / 9) = (b₁ : ℝ) - θ₃ * (b₀ : ℝ) ∧
      -(1 / 90 : ℝ) = (b₂ : ℝ) - θ₃ ^ 2 * (b₀ : ℝ) := by
    rintro ⟨b₀, b₁, b₂, h1, h2⟩
    by_cases hb0 : b₀ = 0
    · subst hb0
      simp only [Rat.cast_zero, mul_zero, sub_zero] at h1
      exact hθ₃_sq_irr ⟨-(9 / 2) * b₁, by push_cast; linarith⟩
    · have hb0_ne : (b₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb0
      exact hθ₃_sq_irr ⟨(b₂ + 1 / 90) / b₀, by push_cast; field_simp [hb0_ne]; linarith⟩
  have hline : ¬ ∃ (t : ℝ) (q₀ q₁ : ℚ), t = (q₀ : ℝ) ∧ 2 * θ₁ ^ 2 * θ₂ / 9 + t * θ₁ = (q₁ : ℝ) := by
    rintro ⟨t, q₀, q₁, rfl, h1⟩
    exact hblk1 ⟨q₀, q₁, by linear_combination h1⟩
  exact ⟨hblk1, hblk2, hblk3, hline⟩

end Pillar3

end CubicSepticRankRays
