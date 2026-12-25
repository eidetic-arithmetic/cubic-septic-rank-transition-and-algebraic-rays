import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import MathOS.Epoch5Audit

/-!
# One-Shot Effective Shifted-Tube Cutoffs (Lean 4.36.0 + Mathlib v4.36.0)

Formalizes the core algebraic, linear-independence, Galois-frame invariance,
rpow-trigger, and hyperplane-to-cutoff theorems of Section 12 (`subspace_tubes.tex`)
resolving the concrete 7-coordinate critical obstruction `f_obs` (`r_d = 7`, exponents
`(4, 3)` / `(4, 3/2)`), arbitrary dependent norm blocks (`r_d ≥ 5`), and shifted
septic tubes (`r_d = 6`, exponents `(14/3, 10/3)` / `(14/3, 5/3)`) from
`EffectiveSubspace` (Alpöge–Anonymous–Claude Theorem #13) without Schanuel (`S`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AffineRays.SubspaceTubes

open scoped BigOperators

/-! ## 1. Exact shifted-tube exponents and sharpness boundary -/

def tubeMargin (rd : ℕ) (β : ℚ) : ℚ := β * ((rd : ℚ) - 1) - 1

def hExp (rd : ℕ) (β : ℚ) : ℚ := ((rd : ℚ) + 1) / tubeMargin rd β

def BExp (rd : ℕ) (β : ℚ) : ℚ := ((rd : ℚ) - 1) / tubeMargin rd β

def sublevelBExp (rd : ℕ) (β : ℚ) : ℚ := BExp rd β / 2

theorem sharpness_boundary_r3 : tubeMargin 3 (1 / 2) = 0 := by
  norm_num [tubeMargin]

theorem margin_pos_cubic_ge4 {rd : ℕ} (hr : 4 ≤ rd) : 0 < tubeMargin rd (1 / 2) := by
  have hq : (4 : ℚ) ≤ (rd : ℚ) := by exact_mod_cast hr
  unfold tubeMargin
  linarith

theorem cubic_r4_exponents :
    hExp 4 (1 / 2) = 10 ∧ BExp 4 (1 / 2) = 6 ∧ sublevelBExp 4 (1 / 2) = 3 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem dependent_block_min_exponents :
    hExp 5 (1 / 2) = 6 ∧ BExp 5 (1 / 2) = 4 ∧ sublevelBExp 5 (1 / 2) = 2 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem septic_exponents_14_3_10_3 :
    hExp 6 (1 / 2) = 14 / 3 ∧ BExp 6 (1 / 2) = 10 / 3 ∧ sublevelBExp 6 (1 / 2) = 5 / 3 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem f_obs_exponents_4_3 :
    hExp 7 (1 / 2) = 4 ∧ BExp 7 (1 / 2) = 3 ∧ sublevelBExp 7 (1 / 2) = 3 / 2 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

theorem golay_11block_exponents :
    hExp 23 (1 / 2) = 12 / 5 ∧ BExp 23 (1 / 2) = 11 / 5 ∧ sublevelBExp 23 (1 / 2) = 11 / 10 := by
  norm_num [hExp, BExp, sublevelBExp, tubeMargin]

/-- The trivial-regime exponent `1 / (1 + β)` is strictly smaller than `BExp rd β`
whenever the margin `β * (rd - 1) - 1 > 0` and `rd ≥ 2`, `β > 0`. -/
theorem trivial_regime_strictly_dominated {rd : ℕ} {β : ℚ}
    (hr : 2 ≤ rd) (hβ : 0 < β) (hm : 0 < tubeMargin rd β) :
    1 / (1 + β) < BExp rd β := by
  have hq : (2 : ℚ) ≤ (rd : ℚ) := by exact_mod_cast hr
  have h1β : 0 < 1 + β := by linarith
  unfold BExp
  rw [div_lt_div_iff₀ h1β hm]
  unfold tubeMargin
  nlinarith

/-! ## 2. Homogenized shifted-tube linear forms and Galois-frame invariance -/

/-- The `rd + 1` homogenized linear forms on `Fin (rd + 1) → K`:
* Index `0`: `Z ↦ Z 0`
* Index `i` (`1 ≤ i < rd`): `Z ↦ Z i - d i * Z 0 - a i * Z rd`
* Index `rd`: `Z ↦ Z rd` -/
def tubeForm {K : Type*} [Ring K] {rd : ℕ} (d a : Fin rd → K)
    (k : Fin (rd + 1)) : Fin (rd + 1) → K :=
  fun j =>
    if hk0 : k.val = 0 then
      if j.val = 0 then 1 else 0
    else if hkrd : k.val = rd then
      if j.val = rd then 1 else 0
    else
      (if j = k then 1 else 0)
      - (if j.val = 0 then d ⟨k.val, by omega⟩ else 0)
      - (if j.val = rd then a ⟨k.val, by omega⟩ else 0)

/-- The `rd + 1` homogenized tube forms are always linearly independent over `K`. -/
theorem tubeFrame_linearIndependent {K : Type*} [Field K] {rd : ℕ} (hr : 1 ≤ rd)
    (d a : Fin rd → K) :
    LinearIndependent K (tubeForm d a) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have hsum : ∀ j : Fin (rd + 1), ∑ m : Fin (rd + 1), g m * tubeForm d a m j = 0 := by
    intro j
    have h0 := congrFun hg j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  have hrd0 : rd ≠ 0 := by omega
  -- First prove `g m = 0` for every interior index `1 ≤ m.val < rd`
  have hinterior : ∀ m : Fin (rd + 1), m.val ≠ 0 → m.val ≠ rd → g m = 0 := by
    intro m hm0 hmrd
    have hj := hsum m
    have hterm : ∀ i : Fin (rd + 1), g i * tubeForm d a i m = if i = m then g m else 0 := by
      intro i
      unfold tubeForm
      by_cases hi0 : i.val = 0
      · simp [hi0, hm0, show i ≠ m from fun h => hm0 (h ▸ hi0)]
      · by_cases hird : i.val = rd
        · simp [hird, hmrd, hrd0, show i ≠ m from fun h => hmrd (h ▸ hird)]
        · by_cases him : i = m
          · subst him
            simp [hi0, hird]
          · have hne : m ≠ i := Ne.symm him
            simp [hi0, hird, hm0, hmrd, him, hne]
    simp_rw [hterm] at hj
    simpa using hj
  by_cases hk0 : k.val = 0
  · -- Evaluate at `j = 0`, using that all interior terms vanish
    have hj := hsum ⟨0, by omega⟩
    have hterm : ∀ i : Fin (rd + 1),
        g i * tubeForm d a i ⟨0, by omega⟩ = if i = k then g k else 0 := by
      intro i
      by_cases hi0 : i.val = 0
      · have hik : i = k := Fin.ext (by omega)
        subst hik
        simp [tubeForm, hi0]
      · by_cases hird : i.val = rd
        · have hne : i ≠ k := fun h => hi0 (h ▸ hk0)
          simp [tubeForm, hird, hne, hrd0, hrd0.symm]
        · have hgi : g i = 0 := hinterior i hi0 hird
          have hne : i ≠ k := fun h => hi0 (h ▸ hk0)
          simp [hgi, hne]
    simp_rw [hterm] at hj
    simpa using hj
  · by_cases hkrd : k.val = rd
    · -- Evaluate at `j = rd`, using that all interior terms vanish
      have hj := hsum ⟨rd, by omega⟩
      have hterm : ∀ i : Fin (rd + 1),
          g i * tubeForm d a i ⟨rd, by omega⟩ = if i = k then g k else 0 := by
        intro i
        by_cases hi0 : i.val = 0
        · have hne : i ≠ k := fun h => hk0 (h ▸ hi0)
          simp [tubeForm, hi0, hne, hrd0]
        · by_cases hird : i.val = rd
          · have hik : i = k := Fin.ext (by omega)
            subst hik
            simp [tubeForm, hird, hrd0]
          · have hgi : g i = 0 := hinterior i hi0 hird
            have hne : i ≠ k := fun h => hird (h ▸ hkrd)
            simp [hgi, hne]
      simp_rw [hterm] at hj
      simpa using hj
    · exact hinterior k hk0 hkrd

/-- Applying a field automorphism `σ : K ≃ₐ[ℚ] K` preserves linear independence of the
homogenized tube frame. -/
theorem galoisFrame_linearIndependent {K : Type*} [Field K] [Algebra ℚ K] {rd : ℕ}
    (hr : 1 ≤ rd) (d a : Fin rd → K) (σ : K ≃ₐ[ℚ] K) :
    LinearIndependent K (fun k j => σ (tubeForm d a k j)) := by
  have hbase := tubeFrame_linearIndependent hr d a
  rw [Fintype.linearIndependent_iff] at hbase ⊢
  intro g hg k
  have hg' : ∑ i : Fin (rd + 1), σ.symm (g i) • tubeForm d a i = 0 := by
    ext j
    have h0 := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    have h1 := congrArg σ.symm h0
    simp only [map_sum, map_mul, AlgEquiv.symm_apply_apply, map_zero] at h1
    exact h1
  have hsymm := hbase (fun i => σ.symm (g i)) hg' k
  have h2 := congrArg σ hsymm
  simpa using h2

/-- Galois-frame dot-product identity on rational vectors `Z : Fin (rd + 1) → ℚ`:
every Galois conjugate frame evaluates to the Galois conjugate of the base dot product,
so its archimedean absolute value at the conjugate place equals the base real absolute value. -/
theorem galoisFrame_eval_on_rat {K : Type*} [Field K] [Algebra ℚ K] {rd : ℕ}
    (d a : Fin rd → K) (σ : K ≃ₐ[ℚ] K) (k : Fin (rd + 1)) (Z : Fin (rd + 1) → ℚ) :
    (∑ j : Fin (rd + 1), σ (tubeForm d a k j) * algebraMap ℚ K (Z j))
      = σ (∑ j : Fin (rd + 1), tubeForm d a k j * algebraMap ℚ K (Z j)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, AlgEquiv.commutes]

/-! ## 3. Exact `Real.rpow` trigger inequality and one-shot hyperplane cutoff -/

/-- Exact real-power algebra converting the trigger lower bound on `q` into the
`EffectiveSubspace` product inequality at tolerance `δ`. -/
theorem subspace_trigger_rpow {rd : ℕ} {β δ q h B C₂ C₃ : ℝ}
    (hq : 0 < q) (hh : 0 < h) (hC₃ : 0 < C₃)
    (htrig : C₂ * C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * B ^ ((rd : ℝ) - 1)
             ≤ q ^ (β * ((rd : ℝ) - 1) - 1 - δ)) :
    C₂ * B ^ ((rd : ℝ) - 1) * q ^ (-(rd : ℝ) - β * ((rd : ℝ) - 1))
      ≤ (C₃ * h * q) ^ (-((rd : ℝ) + 1 + δ)) := by
  have hChq : 0 < C₃ * h * q := by positivity
  rw [Real.rpow_neg hChq.le, Real.mul_rpow (by positivity) hq.le,
      Real.mul_rpow hC₃.le hh.le, ← one_div, le_div_iff₀ (by positivity)]
  calc
    C₂ * B ^ ((rd : ℝ) - 1) * q ^ (-(rd : ℝ) - β * ((rd : ℝ) - 1)) *
        (C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * q ^ ((rd : ℝ) + 1 + δ))
      = (C₂ * C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * B ^ ((rd : ℝ) - 1)) *
          (q ^ (-(rd : ℝ) - β * ((rd : ℝ) - 1)) * q ^ ((rd : ℝ) + 1 + δ)) := by ring
    _ = (C₂ * C₃ ^ ((rd : ℝ) + 1 + δ) * h ^ ((rd : ℝ) + 1 + δ) * B ^ ((rd : ℝ) - 1)) *
          q ^ (-(β * ((rd : ℝ) - 1) - 1 - δ)) := by
        rw [← Real.rpow_add hq]
        congr 2
        ring
    _ ≤ q ^ (β * ((rd : ℝ) - 1) - 1 - δ) * q ^ (-(β * ((rd : ℝ) - 1) - 1 - δ)) := by
        gcongr
    _ = 1 := by
        rw [← Real.rpow_add hq]
        simp

/-- One-shot hyperplane cutoff: once `EffectiveSubspace` yields a rational affine relation
`∑ i, ℓ i * X i + c0 = 0` whose direction inner product satisfies the Liouville lower bound
`0 < cL ≤ |∑ i, ℓ i * d i|`, any tube point with `|X i - q * d i - a i| ≤ B * q ^ (-β)`
(with `q ≥ 1`, `β ≥ 0`) immediately obeys an explicit upper bound on `q` with zero
Noetherian descent and zero Schanuel input. -/
theorem one_shot_hyperplane_cutoff {rd : ℕ} {X d a ℓ : Fin rd → ℝ}
    {c0 q B β cL : ℝ}
    (hq : 1 ≤ q) (hβ : 0 ≤ β) (hB : 0 ≤ B) (hcL : 0 < cL)
    (htube : ∀ i : Fin rd, |X i - (q * d i + a i)| ≤ B * q ^ (-β))
    (hhyp : (∑ i : Fin rd, ℓ i * X i) + c0 = 0)
    (hliouv : cL ≤ |∑ i : Fin rd, ℓ i * d i|) :
    q ≤ (|(∑ i : Fin rd, ℓ i * a i) + c0| + (∑ i : Fin rd, |ℓ i|) * B) / cL := by
  have hqpos : 0 < q := by linarith
  have hpow : q ^ (-β) ≤ 1 := by
    rw [Real.rpow_neg hqpos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq hβ)
  have hident :
      q * (∑ i : Fin rd, ℓ i * d i)
        = -((∑ i : Fin rd, ℓ i * a i) + c0)
          - ∑ i : Fin rd, ℓ i * (X i - (q * d i + a i)) := by
    have hsplit :
        ∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))
          = (∑ i : Fin rd, ℓ i * X i) - q * (∑ i : Fin rd, ℓ i * d i)
            - (∑ i : Fin rd, ℓ i * a i) := by
      rw [Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  have habs :
      q * cL ≤ |(∑ i : Fin rd, ℓ i * a i) + c0| + (∑ i : Fin rd, |ℓ i|) * B := by
    calc
      q * cL ≤ q * |∑ i : Fin rd, ℓ i * d i| := by gcongr
      _ = |q * (∑ i : Fin rd, ℓ i * d i)| := by
          rw [abs_mul, abs_of_pos hqpos]
      _ = |-((∑ i : Fin rd, ℓ i * a i) + c0)
            - ∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))| := by
          rw [hident]
      _ ≤ |-((∑ i : Fin rd, ℓ i * a i) + c0)|
            + |∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))| := by
          simpa [sub_eq_add_neg, abs_neg] using
            abs_add_le (-((∑ i : Fin rd, ℓ i * a i) + c0))
                       (-(∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))))
      _ = |(∑ i : Fin rd, ℓ i * a i) + c0|
            + |∑ i : Fin rd, ℓ i * (X i - (q * d i + a i))| := by
          rw [abs_neg]
      _ ≤ |(∑ i : Fin rd, ℓ i * a i) + c0|
            + ∑ i : Fin rd, |ℓ i * (X i - (q * d i + a i))| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |(∑ i : Fin rd, ℓ i * a i) + c0|
            + ∑ i : Fin rd, |ℓ i| * B := by
          gcongr with i _
          rw [abs_mul]
          have h1 : |X i - (q * d i + a i)| ≤ B := by
            calc |X i - (q * d i + a i)| ≤ B * q ^ (-β) := htube i
              _ ≤ B * 1 := by gcongr
              _ = B := mul_one B
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |(∑ i : Fin rd, ℓ i * a i) + c0| + (∑ i : Fin rd, |ℓ i|) * B := by
          rw [← Finset.sum_mul]
  exact (le_div_iff₀ hcL).2 habs

#print axioms sharpness_boundary_r3
#print axioms f_obs_exponents_4_3
#print axioms septic_exponents_14_3_10_3
#print axioms trivial_regime_strictly_dominated
#print axioms tubeFrame_linearIndependent
#print axioms galoisFrame_linearIndependent
#print axioms galoisFrame_eval_on_rat
#print axioms subspace_trigger_rpow
#print axioms one_shot_hyperplane_cutoff

#epoch5_audit AffineRays.SubspaceTubes.f_obs_exponents_4_3
#epoch5_audit AffineRays.SubspaceTubes.septic_exponents_14_3_10_3
#epoch5_audit AffineRays.SubspaceTubes.trivial_regime_strictly_dominated
#epoch5_audit AffineRays.SubspaceTubes.tubeFrame_linearIndependent
#epoch5_audit AffineRays.SubspaceTubes.galoisFrame_linearIndependent
#epoch5_audit AffineRays.SubspaceTubes.galoisFrame_eval_on_rat
#epoch5_audit AffineRays.SubspaceTubes.subspace_trigger_rpow
#epoch5_audit AffineRays.SubspaceTubes.one_shot_hyperplane_cutoff

end AffineRays.SubspaceTubes
