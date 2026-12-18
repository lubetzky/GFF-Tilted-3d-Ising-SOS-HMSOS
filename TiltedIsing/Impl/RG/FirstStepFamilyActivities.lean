-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyCumulants
public import TiltedIsing.Impl.RG.FirstTreesCanonicalEnvelopes
import Mathlib.Tactic

/-! # Literal canonical thin and fat activities for a cutoff class

See the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. Identity inputs and canonical packed
inputs retain the same split certificate and the original determinant.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The actual thin identity block has exactly the ordinary padded
choice envelope, with no determinant loss. -/
theorem firstStepFamilyPaddedIdentityEnvelope_eq {n : ℕ} (S : SelectedPatchSupport n 0)
    (D : FirstStepFamilyData ι C) (member : ι) (c : ℝ)
    (coefficient : ℂ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) :
    firstStepFamilyPaddedPatchEnvelope D member S c coefficient W B =
      firstStepFamilyPaddedThinEnvelope D member c coefficient
        (fun i => selectedPatchFourierCoord (-S.black i))
        (fun i => selectedPatchFourierCoord (-S.white i)) W B := by
  have hp (i : Fin n) : S.patch i = none := by
    cases h : S.patch i with
    | none => rfl
    | some p => exact Fin.elim0 p
  have hm : selectedPatchMatrix S D.weights = 1 := by
    ext i j
    simp [selectedPatchMatrix,hp,Matrix.one_apply]
  have hi (i : Fin n) : ¬ S.IsWhiteInterior i := by
    intro h
    exact h.1 (hp i)
  have hf (i : Fin n) : firstNodePatchForm S D.weights i =
      CorrectGramBlackForm.ordinary (selectedPatchFourierCoord (-S.black i)) := by
    simp [firstNodePatchForm,hi i,hp,firstBalanceBlackCentre]
  have he : firstStepFamilyBlackCost D member S c =
      fun _ => firstStepFamilyOrdinaryBlackCost D member c := by
    funext i
    unfold firstStepFamilyBlackCost firstStepFamilyOrdinaryBlackCost
    congr 2
    congr 1
    funext x
    exact firstStepFamilyBlackKernel_complement S D.weights (D.externalKernel member) i (hp i) x
  simp only [firstStepFamilyPaddedPatchEnvelope,hm,Matrix.det_one,div_one,he,hf,
    firstStepFamilyPaddedThinEnvelope]

/-- The active packed-support output of the parameter theorem is a
bound for the literal canonical fat input. This eliminates the existential
matrix witnesses before any all-order summation. -/
theorem firstStepFamilyCanonicalFatEnvelope_of_packed_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (c pressure : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (P : RGPlanarPattern)
    (hpacked : ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
      (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) =
        firstIntegrationCanonicalData L (firstNodePattern P) T ∧
      n = rgPlanarPatternSize P ∧
      firstStepFamilyPaddedPatchEnvelope D member S c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
          Real.exp ((-pressure/4)*(2*n))) :
    firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,true)).2.2 c (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
        Real.exp ((-pressure/2)*(rgPlanarPatternSize P : ℝ)) := by
  obtain ⟨n,t,S,heq,hn,hb⟩ := hpacked
  let E := fun data : Σ n t, SelectedPatchSupport n t =>
    firstStepFamilyPaddedPatchEnvelope D member data.2.2 c
      (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B
  change E ⟨n,t,S⟩ ≤ _ at hb
  rw [heq,hn] at hb
  change E (firstIntegrationCanonicalData L (firstNodePattern P) T) ≤ _
  apply hb.trans_eq
  congr 1
  ring

/-- The actual fat node, including its geometric reserve, is dominated
by the admissible fat activity at half the pressure. This helper
requires only the active bare-envelope estimate that the ordered
parameter theorem supplies; inactive coefficients are handled here. -/
theorem firstStepFamilyCanonicalFatActivity_le_of_envelope
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (a c pressure : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hreserve : 12*a ≤ pressure/4) (P : RGPlanarPattern)
    (hbound : Q.planarFatPart P ≠ 0 →
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,true)).2.2 (2*Real.exp 1*c)
          (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
            Real.exp ((-pressure/2)*(rgPlanarPatternSize P : ℝ))) :
    firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,true) ≤
      firstTreeFatPatternActivity F β ξ (pressure/2) P := by
  by_cases hactive : Q.planarFatPart P = 0
  · have hc : firstTreeCanonicalInputCoefficient Q D.weights twist (P,true) = 0 := by
      simp [firstTreeCanonicalInputCoefficient,hactive]
    simp [firstStepFamilyCanonicalNodeActivity,hc,firstStepFamilyPaddedPatchEnvelope]
  · have hfat := Q.planar_fat_support P hactive
    rw [firstTreeFatPatternActivity,if_pos hfat]
    apply ENNReal.ofReal_le_ofReal
    change _*Real.exp (12*a*(rgPlanarPatternSize P : ℝ)) ≤ _
    apply (mul_le_mul_of_nonneg_right (hbound hactive) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hreserve
      (Nat.cast_nonneg (rgPlanarPatternSize P) : (0 : ℝ) ≤ rgPlanarPatternSize P)
    nlinarith

/-- The thin geometric reserve is absorbed by one fixed enlargement
of the node constant, before any temperature or input-order sum. -/
theorem firstStepFamilyCanonicalThinActivity_le_of_envelope
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (a c K : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (P : RGPlanarPattern)
    (hbound : firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,false)).2.2 (2*Real.exp 1*c)
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) W B ≤
          (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P)) :
    firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,false) ≤
      firstTreeThinPatternActivity F β (K*Real.exp (6*a)) P := by
  apply ENNReal.ofReal_le_ofReal
  change _*Real.exp (12*a*(rgPlanarPatternSize P : ℝ)) ≤ _
  apply (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le).trans_eq
  have he : Real.exp (12*a*(rgPlanarPatternSize P : ℝ)) =
      Real.exp (6*a)^(2*rgPlanarPatternSize P) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he,← mul_pow]
  congr 1
  ring

end TiltedIsing.Impl.RG
