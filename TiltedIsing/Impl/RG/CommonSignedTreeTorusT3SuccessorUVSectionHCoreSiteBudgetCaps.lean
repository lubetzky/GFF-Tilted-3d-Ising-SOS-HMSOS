-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeUniformFamilyMass
import Mathlib.Tactic

/-! # Small scale caps for the selected exceptional site budget -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Pos" => {x : ℝ // 0 < x}

/-- The raw source-scale cap used to fit the exceptional pin's site-rate overhead
inside the family record's `p/4` site budget. -/
@[expose] def UVSectionHCoreScaleCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : Pos) (c : ℝ) : Prop :=
  S.s.val ≤ c * p.val

/-- The diagonal-reserve version of the same scale cap, using the 
`ρ * sqrt(s/2) * (4 * extBound)` quantity. -/
@[expose] def UVSectionHCoreDiagonalReserveCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : Pos) (extBound c : ℝ) : Prop :=
  S.ρ * Real.sqrt (S.s.val / 2) * (4 * extBound) ≤ c * p.val

/-- Lowering the exponential input-size rate preserves the selected site budget. -/
theorem uvSectionLongNativeSiteBudget_mono_rate
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : Pos} {b β : ℝ} {Nseed : ℕ}
    {H floorRate Cd cd Y planeExponent planeSpace planeDecay planeρ planeRadius
      planeAmplitude planeBudgetCap : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8JointMemberDatum F P β Nseed H floorRate Cd cd Y
      planeExponent planeSpace planeDecay planeρ planeRadius planeAmplitude planeBudgetCap)
    {η M rateSmall rateLarge Bsite : ℝ}
    (hRate : rateSmall ≤ rateLarge)
    (hBudget : UVSectionLongNativeSiteBudget d η M rateLarge Bsite) :
    UVSectionLongNativeSiteBudget d η M rateSmall Bsite := by
  rcases hBudget with ⟨chart, hdet, hmass⟩
  refine ⟨chart, hdet, ?_⟩
  intro x
  apply (ENNReal.tsum_le_tsum ?_).trans (hmass x)
  intro q
  by_cases hq : x ∈ torusFirstTreesInputSupport q ∧ q.isLeft = true
  · simp only [if_pos hq]
    have hSize : 0 ≤ vacuumTorusInputSize q := by
      cases q <;> simp [vacuumTorusInputSize]
    have hExp : ENNReal.ofReal (Real.exp (rateSmall * vacuumTorusInputSize q)) ≤
        ENNReal.ofReal (Real.exp (rateLarge * vacuumTorusInputSize q)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hRate hSize
    exact mul_le_mul_of_nonneg_right hExp (by positivity)
  · simp only [if_neg hq]
    exact le_rfl

/-- The numeric `p/4` comparison for the exceptional site rate, written with the
actual source scale appearing in the `hCore` binder. -/
@[expose] def UVSectionHCoreSiteRateComparison
    (s p : ℝ) : Prop :=
  p / 16 + 2 * (s * (4 * Real.exp 4)) + 2 * (p / 32) ≤ p / 4

/-- The same numeric comparison with the diagonal reserve in place of the raw
source scale. -/
@[expose] def UVSectionHCoreDiagonalRateComparison
    (s ρ extBound p : ℝ) : Prop :=
  p / 16 + 2 * ((ρ * Real.sqrt (s / 2) * (4 * extBound)) *
    (4 * Real.exp 4)) + 2 * (p / 32) ≤ p / 4

/-- A sufficiently small raw scale cap gives the `p/4` numerical comparison. -/
theorem uvSectionHCoreSiteRateComparison_of_scaleCap
    {s p c : ℝ} (hp : 0 < p) (hc : c ≤ 1 / (64 * Real.exp 4))
    (hcap : s ≤ c * p) :
    UVSectionHCoreSiteRateComparison s p := by
  have he : 0 < Real.exp 4 := Real.exp_pos 4
  have hcoef : 8 * Real.exp 4 * c ≤ 1 / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 8 * Real.exp 4)
    have heq : 8 * Real.exp 4 * (1 / (64 * Real.exp 4)) = (1 / 8 : ℝ) := by
      field_simp [he.ne']
      norm_num
    rw [heq] at hmul
    exact hmul
  have hscale : 8 * Real.exp 4 * s ≤ p / 8 := by
    calc
      8 * Real.exp 4 * s ≤ 8 * Real.exp 4 * (c * p) :=
        mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = (8 * Real.exp 4 * c) * p := by ring
      _ ≤ (1 / 8) * p := mul_le_mul_of_nonneg_right hcoef hp.le
      _ = p / 8 := by ring
  dsimp [UVSectionHCoreSiteRateComparison]
  have hrate : p / 16 + 2 * (s * (4 * Real.exp 4)) + 2 * (p / 32) =
      p / 8 + 8 * Real.exp 4 * s := by ring
  rw [hrate]
  nlinarith [hscale]

/-- A sufficiently small diagonal-reserve cap gives the corresponding `p/4`
comparison, with the reserve substituted for `s`. -/
theorem uvSectionHCoreDiagonalRateComparison_of_reserveCap
    {s ρ extBound p c : ℝ} (hp : 0 < p)
    (hc : c ≤ 1 / (64 * Real.exp 4))
    (hcap : ρ * Real.sqrt (s / 2) * (4 * extBound) ≤ c * p) :
    UVSectionHCoreDiagonalRateComparison s ρ extBound p := by
  have he : 0 < Real.exp 4 := Real.exp_pos 4
  have hcoef : 8 * Real.exp 4 * c ≤ 1 / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 8 * Real.exp 4)
    have heq : 8 * Real.exp 4 * (1 / (64 * Real.exp 4)) = (1 / 8 : ℝ) := by
      field_simp [he.ne']
      norm_num
    rw [heq] at hmul
    exact hmul
  have hscale : 8 * Real.exp 4 * (ρ * Real.sqrt (s / 2) * (4 * extBound)) ≤ p / 8 := by
    calc
      8 * Real.exp 4 * (ρ * Real.sqrt (s / 2) * (4 * extBound)) ≤
          (8 * Real.exp 4 * c) * p := by
        calc
          8 * Real.exp 4 * (ρ * Real.sqrt (s / 2) * (4 * extBound)) ≤
              8 * Real.exp 4 * (c * p) :=
            mul_le_mul_of_nonneg_left hcap (by positivity)
          _ = (8 * Real.exp 4 * c) * p := by ring
      _ ≤ (1 / 8) * p := mul_le_mul_of_nonneg_right hcoef hp.le
      _ = p / 8 := by ring
  dsimp [UVSectionHCoreDiagonalRateComparison]
  have hrate : p / 16 +
      2 * ((ρ * Real.sqrt (s / 2) * (4 * extBound)) * (4 * Real.exp 4)) +
      2 * (p / 32) = p / 8 +
      8 * Real.exp 4 * (ρ * Real.sqrt (s / 2) * (4 * extBound)) := by ring
  rw [hrate]
  nlinarith [hscale]

/-- The family record's `p/4` site budget yields the exact `hCore` after the
raw scale cap lowers its requested exponential rate. -/
theorem uvSectionHCoreSiteBudget_of_familyInputs_and_scaleCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S p N lo hlo) (c : ℝ)
    (hc : c ≤ 1 / (64 * Real.exp 4))
    (hcap : UVSectionHCoreScaleCap S p c) :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ _ : β ∈ (F.D.slice β).betaRange,
      ∃ k : ℕ, ∀ n : ℕ, max N k ≤ n → ∀ x : S8ReceiverTuple S n β,
        UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) C.Msite
          (p.val / 16 + 2 * (S.s.val * (4 * Real.exp 4)) + 2 * (p.val / 32)) C.Bsite := by
  have hCompare : UVSectionHCoreSiteRateComparison S.s.val p.val :=
    uvSectionHCoreSiteRateComparison_of_scaleCap p.property hc hcap
  change p.val / 16 + 2 * (S.s.val * (4 * Real.exp 4)) +
      2 * (p.val / 32) ≤ p.val / 4 at hCompare
  filter_upwards [C.memberCaps] with β hCaps
  intro hβ
  rcases hCaps hβ with ⟨Nsite, hSite⟩
  refine ⟨Nsite, ?_⟩
  intro n hFloor x
  rcases hSite n hFloor with ⟨_hSeedFloor, hAtPQuarter⟩
  rcases hAtPQuarter x with ⟨hBudget, _hrest⟩
  exact uvSectionLongNativeSiteBudget_mono_rate (s8DatumOfTuple S x)
    (η := p.val / 16) (M := C.Msite) (Bsite := C.Bsite)
    hCompare hBudget

/-- The diagonal-reserve cap supplies the companion site-budget event with the
reserve substituted into the exponential rate. This is the scale form of
the comparison; the raw-scale theorem above is the exact `hCore` binder. -/
theorem uvSectionHCoreDiagonalSiteBudget_of_familyInputs_and_reserveCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (C : UVSectionLongNativeFamilyMassInputs S p N lo hlo) (c : ℝ)
    (hc : c ≤ 1 / (64 * Real.exp 4))
    (hcap : UVSectionHCoreDiagonalReserveCap S p C.extBound c) :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ _ : β ∈ (F.D.slice β).betaRange,
      ∃ k : ℕ, ∀ n : ℕ, max N k ≤ n → ∀ x : S8ReceiverTuple S n β,
        UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) C.Msite
          (p.val / 16 + 2 * ((S.ρ * Real.sqrt (S.s.val / 2) *
            (4 * C.extBound)) * (4 * Real.exp 4)) + 2 * (p.val / 32)) C.Bsite := by
  have hCompare : UVSectionHCoreDiagonalRateComparison S.s.val S.ρ C.extBound p.val :=
    uvSectionHCoreDiagonalRateComparison_of_reserveCap p.property hc hcap
  change p.val / 16 + 2 * ((S.ρ * Real.sqrt (S.s.val / 2) *
      (4 * C.extBound)) * (4 * Real.exp 4)) + 2 * (p.val / 32) ≤ p.val / 4 at hCompare
  filter_upwards [C.memberCaps] with β hCaps
  intro hβ
  rcases hCaps hβ with ⟨Nsite, hSite⟩
  refine ⟨Nsite, ?_⟩
  intro n hFloor x
  rcases hSite n hFloor with ⟨_hSeedFloor, hAtPQuarter⟩
  rcases hAtPQuarter x with ⟨hBudget, _hrest⟩
  exact uvSectionLongNativeSiteBudget_mono_rate (s8DatumOfTuple S x)
    (η := p.val / 16) (M := C.Msite) (Bsite := C.Bsite)
    hCompare hBudget

end TiltedIsing.Impl.RG.Packet3
