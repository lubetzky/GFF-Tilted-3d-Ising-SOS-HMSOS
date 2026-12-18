-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessCanonicalBerezinMatching
public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
import TiltedIsing.Impl.Transfer.WitnessGoodTwist
import TiltedIsing.Impl.Transfer.WitnessLastModeBerezin
import Mathlib.Tactic

/-! # Canonical normalization from the zero-source last-mode data -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter Grassmann RG Dimers
open scoped Topology TiltedIsing.Impl.RG.FirstSourceGaussianBanach

/-- The two quadratic coefficients at the good twist satisfy the lower bound
in the proof of Theorem 5.39 [`thm:canonical-local-limit`] once the scaled linear term dominates the remainder. -/
theorem witnessLastMode_quadratic_norm_lower {a linear : ℂ} {g : ℝ}
    (hLinear : 2*g ≤ ‖linear‖) (hError : ‖a - linear‖ ≤ g) :
    g ≤ ‖a‖ := by
  have h := norm_sub_le a (a - linear)
  rw [sub_sub_cancel] at h
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- The lower bound for the good-twist four-generator integral in the proof of Theorem 5.39 [`thm:canonical-local-limit`], with the size reserve made explicit. -/
theorem witnessLastMode_berezin_lower_of_quadratic
    (a b u v z : ℂ) (g : ℝ) (hg : 0 < g)
    (ha : g ≤ ‖a‖) (hb : g ≤ ‖b‖)
    (hsmall : ‖u‖ + ‖v‖ ≤ g / 2) (hz : ‖z‖ ≤ g^2 / 8) :
    g^2 / 8 ≤ ‖berezin 2 (NormedSpace.exp
      ((a+u) • pair 0 0 + (b+v) • pair 1 1 + z • (pair 0 0 * pair 1 1)))‖ := by
  rw [witnessLastMode_berezin_exp]
  have hu := norm_sub_le (a+u) u
  have hv := norm_sub_le (b+v) v
  rw [add_sub_cancel_right] at hu hv
  have hm₁ : g/2 ≤ ‖a+u‖ := by linarith [norm_nonneg v]
  have hm₂ : g/2 ≤ ‖b+v‖ := by linarith [norm_nonneg u]
  have hp := mul_le_mul hm₁ hm₂ (by positivity : 0 ≤ g/2) (norm_nonneg (a+u))
  have h := norm_sub_le ((a+u)*(b+v)+z) z
  rw [add_sub_cancel_right, norm_mul] at h
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- Upper bound for the same integral at every twist, including a singular
twist, from the coefficient bounds at Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem witnessLastMode_berezin_upper_of_quadratic
    (a b u v z : ℂ) (A S : ℝ) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (hsmall : ‖u‖ + ‖v‖ + ‖z‖ ≤ S) :
    ‖berezin 2 (NormedSpace.exp
      ((a+u) • pair 0 0 + (b+v) • pair 1 1 + z • (pair 0 0 * pair 1 1)))‖ ≤
      (A+S)^2 + S := by
  rw [witnessLastMode_berezin_exp]
  have hu : ‖a+u‖ ≤ A+S := (norm_add_le _ _).trans (by
    linarith [norm_nonneg v, norm_nonneg z])
  have hv : ‖b+v‖ ≤ A+S := (norm_add_le _ _).trans (by
    linarith [norm_nonneg u, norm_nonneg z])
  have hz : ‖z‖ ≤ S := by linarith [norm_nonneg u, norm_nonneg v]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, pow_two]
  exact add_le_add (mul_le_mul hu hv (norm_nonneg _) (add_nonneg hA hS)) hz

/-- The stopped data for the good-twist argument on one torus. The two
centers are fixed before the twist; the selected grid points may vary. -/
@[expose] def LastModeCanonicalTwistDataAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ D.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} (hT : T ∈ D.tori)
    (v : LiquidHoneycombWeights) (Dk : FourierTorus → ℂ) (Δ : ℂ)
    (ρ Cdet A S g : ℝ) : Prop :=
  ∃ pPlus pMinus : FourierTorus, ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y),
    ∃ data : WitnessLastModeZeroSource T y Dk Δ
      (rgBerezin D β hβ ξ hξ T hT v y hy.1 (fun _ => 0)) ρ,
    data.plusZero = pPlus ∧ data.minusZero = pMinus ∧
    (let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk data.plusMode data.minusMode
     let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
     Cdet⁻¹ * scale ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * scale) ∧
    ∃ a b u v' z : ℂ,
      data.action = (a+u) • pair 0 0 + (b+v') • pair 1 1 + z • (pair 0 0 * pair 1 1) ∧
      ‖a‖ ≤ A ∧ ‖b‖ ≤ A ∧ ‖u‖ + ‖v'‖ + ‖z‖ ≤ S ∧
      (Real.pi / (2 * D.shapeConstant * T.scale) ≤ dist data.plusMode pPlus →
        g ≤ ‖a‖) ∧
      (Real.pi / (2 * D.shapeConstant * T.scale) ≤ dist data.minusMode pMinus →
        g ≤ ‖b‖)

set_option backward.isDefEq.respectTransparency false in
/-- At the dispersion and scalar of the stopped data, a good twist
bounds the canonical normalization from below, and four-character
reconstruction bounds it from above (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem canonicalNormalizationAt_of_lastMode_and_deletedDeterminant
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ D.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (Dk : FourierTorus → ℂ) (Δ : ℂ)
    (ρ Cdet A S g : ℝ) (hCdet : 0 < Cdet) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hg : 0 < g) (hs₁ : S ≤ g / 2) (hs₂ : S ≤ g ^ 2 / 8)
    (hrec : RgFourCharacterReconstruction T w)
    (hdata : LastModeCanonicalTwistDataAt D hβ hξ hT w Dk Δ ρ Cdet A S g) :
    let B := Cdet * Real.exp ρ
    let M := rgDeletedDeterminantNormalization T Dk Δ
    let Z := ∑' P : RGTorusPerfectEdgeMatching T,
      interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P
    (B⁻¹ * (g ^ 2 / 8)) * M ≤ Z ∧ Z ≤ (4 * (B * ((A + S) ^ 2 + S) + 1)) * M := by
  let B := Cdet * Real.exp ρ
  let M := rgDeletedDeterminantNormalization T Dk Δ
  let U := B * ((A + S) ^ 2 + S) + 1
  let F (P : RGTorusPerfectEdgeMatching T) := rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) P.1
  obtain ⟨pPlus, pMinus, hdata⟩ := hdata
  have htwist :
      (∃ y, IsUnitTwist y ∧ (B⁻¹ * (g ^ 2 / 8)) * M ≤ ‖witnessTwistedMatchingSum w F y‖) ∧
      (∀ y, IsUnitTwist y → ‖witnessTwistedMatchingSum w F y‖ ≤ U * M) := by
    constructor
    · obtain ⟨y,hy,hsep⟩ := exists_unitTwist_separates_rgKasteleynGrid T D.shapeConstant_pos
        (D.bounded_shape T hT) pPlus pMinus
      obtain ⟨data,_,_,hdet,a,b,u,v,z,hact,_,_,hsmall,ha,hb⟩ := hdata y hy
      have hq := witnessLastMode_berezin_lower_of_quadratic a b u v z g hg
        (ha (hsep _ data.plusMode_nearest.1).1) (hb (hsep _ data.minusMode_nearest.1).2)
        (by linarith [norm_nonneg z]) (by linarith [norm_nonneg u, norm_nonneg v])
      have hP := (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
        hdet.1 hdet.2 data.prefactor_formula).1
      refine ⟨y,hy,?_⟩
      dsimp only [F]
      rw [← rgBerezin_zero_eq_witnessTwistedMatchingSum D β hβ ξ hξ T hT _ y hy.1,
        data.partition_formula, hact, norm_mul]
      change _ * rgDeletedDeterminantNormalization T Dk Δ ≤ _
      rw [mul_right_comm]
      exact mul_le_mul hP hq (by positivity) (norm_nonneg _)
    · intro y hy
      obtain ⟨data,_,_,hdet,a,b,u,v,z,hact,ha,hb,hsmall,_,_⟩ := hdata y hy
      have hq := witnessLastMode_berezin_upper_of_quadratic a b u v z A S hA hS ha hb hsmall
      have hP := (norm_lastModePrefactor_bounds_of_deletedDeterminant T.scale.pos hCdet
        hdet.1 hdet.2 data.prefactor_formula).2
      dsimp only [F]
      rw [← rgBerezin_zero_eq_witnessTwistedMatchingSum D β hβ ξ hξ T hT _ y hy.1,
        data.partition_formula, hact, norm_mul]
      have hM := (rgDeletedDeterminantNormalization_pos T Dk Δ).le
      calc
        _ ≤ (B * rgDeletedDeterminantNormalization T Dk Δ) * ((A+S)^2+S) :=
          mul_le_mul hP hq (norm_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hM

  exact canonicalNormalizationAt_of_twistEstimates D hβ hξ hT w M _ U hrec htwist.1 htwist.2

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the conditional assembly of
`eq:canonical-normalization-bound` (the proof of Theorem 5.39 [`thm:canonical-local-limit`]).

`hinputs` supplies four-character reconstruction and the zero-source formula
for each twist on the actual unnormalized Berezin partition. Its determinant
comparison uses the two deleted modes of that formula. The quadratic upper
bounds and small corrections are from Proposition 5.37 [`prop:last-mode-source-formula`]. The conditional
quadratic lower bounds apply when the corresponding selected modes clear the
distance in the proof of Theorem 5.39 [`thm:canonical-local-limit`]. The theorem chooses one twist clearing both
distances, reads the integral there, and obtains the two-sided estimate with
the pinned normalization. All constants precede the temperature, shape,
weight and twist. -/
theorem canonicalNormalizationBoundPinned_of_lastMode_and_deletedDeterminant
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (ρ Cdet A S g : ℝ) (hCdet : 0 < Cdet) (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hg : 0 < g) (hs₁ : S ≤ g/2) (hs₂ : S ≤ g^2/8)
    (hinputs : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K,
      let v := w.toLiquidHoneycombWeights
      RgFourCharacterReconstruction T v ∧
      ∃ pPlus pMinus : FourierTorus, ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y),
        ∃ data : WitnessLastModeZeroSource T y (Dsp β ξ v) (Δ β ξ v)
          (rgBerezin D β hβ ξ hξ T hT v y hy.1 (fun _ => 0)) ρ,
        data.plusZero = pPlus ∧ data.minusZero = pMinus ∧
        (let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (Dsp β ξ v) data.plusMode data.minusMode
         let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure (Dsp β ξ v))
         Cdet⁻¹ * scale ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * scale) ∧
        ∃ a b u v' z : ℂ,
          data.action = (a+u) • pair 0 0 + (b+v') • pair 1 1 + z • (pair 0 0 * pair 1 1) ∧
          ‖a‖ ≤ A ∧ ‖b‖ ≤ A ∧ ‖u‖ + ‖v'‖ + ‖z‖ ≤ S ∧
          (Real.pi / (2 * D.shapeConstant * T.scale) ≤ dist data.plusMode pPlus →
            g ≤ ‖a‖) ∧
          (Real.pi / (2 * D.shapeConstant * T.scale) ≤ dist data.minusMode pMinus →
            g ≤ ‖b‖)) :
    CanonicalNormalizationBoundPinned D K Dsp Δ := by
  let B := Cdet * Real.exp ρ
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B⁻¹ * (g ^ 2 / 8), 4 * (B * ((A + S) ^ 2 + S) + 1), by positivity, by positivity, ?_⟩
  filter_upwards [hinputs] with β hβinputs hβ
  obtain ⟨N, hN⟩ := hβinputs hβ
  refine ⟨N, fun ξ hξ T hT hNT w hw => ?_⟩
  obtain ⟨hrec, hdata⟩ := hN ξ hξ T hT hNT w hw
  exact canonicalNormalizationAt_of_lastMode_and_deletedDeterminant D hβ hξ hT
    w.toLiquidHoneycombWeights (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights)
    ρ Cdet A S g hCdet hA hS hg hs₁ hs₂ hrec hdata

end TiltedIsing.Impl.Transfer
