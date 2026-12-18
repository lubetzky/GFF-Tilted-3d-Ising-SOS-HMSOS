-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
public import TiltedIsing.Impl.RG.FirstTreesPaddedThin
public import TiltedIsing.Impl.RG.FirstTreesPaddedFat
import Mathlib.Tactic

/-! # The thin branch uses the same actual split as the fat branch

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The split certificate's defining
identities make its planar coefficients unique. The identity patch
construction recovers exactly the ordinary thin envelope.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Any two certificates give the same thin and fat coefficients.
Consequently separate envelope estimates can be used with one common
certificate without splitting the original family inconsistently. -/
theorem firstTreeSplitCertificate_planar_eq
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q R : RGCoefficientSplitCertificate F β hβ ξ hξ) (P : RGPlanarPattern) :
    Q.planarThinPart P = R.planarThinPart P ∧ Q.planarFatPart P = R.planarFatPart P := by
  constructor
  · rw [Q.planar_thin_part_definition,R.planar_thin_part_definition]
  · rw [Q.planar_fat_part_definition,R.planar_fat_part_definition]

/-- The actual thin identity block has exactly the ordinary padded
choice envelope, with no determinant loss. -/
theorem firstTreePaddedIdentityEnvelope_eq {n : ℕ} (S : SelectedPatchSupport n 0)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ)
    (coefficient : ℂ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) :
    firstTreePaddedPatchEnvelope S D ζ radius a c coefficient W B =
      firstTreePaddedThinEnvelope D ζ radius a c coefficient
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
  have he : firstNodeBlackExternalCost S D.weights ζ radius a c =
      fun _ => firstNodeOrdinaryBlackCost D.weights ζ radius a c := by
    funext i
    unfold firstNodeBlackExternalCost firstNodeOrdinaryBlackCost
    congr 2
    congr 1
    funext x
    exact firstBalanceBlackKernel_complement S D.weights ζ _ i (hp i) x
  simp only [firstTreePaddedPatchEnvelope,hm,Matrix.det_one,div_one,he,hf,
    firstTreePaddedThinEnvelope]

/-- The thin estimate applies to EVERY common split certificate,
rather than only the witness selected inside an earlier envelope proof. -/
theorem firstTreePaddedThinEnvelope_all_certificates
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstIntegrationCutoff) (F : RGAdmissible Ξ)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) (c : ℝ) (hc : 0 ≤ c)
    (Cg u : ℝ) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ radius : ℝ, 0 < radius → radius ≤ 1/2 →
      ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a < c₀*Real.sqrt radius/2 →
      ∀ β : ℝ, ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
      ∀ x y : Fin (rgPlanarPatternSize P) → ℤ × ℤ,
        firstTreePaddedThinEnvelope D ζ radius a c
          (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
          (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  obtain ⟨_,c₀,_,hc₀,h⟩ := firstTreePaddedThinEnvelope_of_gram D F hζ hs hp c hc
    Cg u hCg hu W B hgram
  refine ⟨c₀,hc₀,?_⟩
  intro radius hr hr₁
  obtain ⟨K,hK,h⟩ := h radius hr hr₁
  refine ⟨K,hK,?_⟩
  intro a ha ha₁ har β hβ ξ hξ Q twist htwist P x y
  obtain ⟨R,hR⟩ := h a ha ha₁ har β hβ ξ hξ
  have hbound := hR twist htwist P x y
  rw [← (firstTreeSplitCertificate_planar_eq Q R P).1] at hbound
  exact hbound

/-- Once the actual external costs are fixed, every thin input has a
uniform size envelope. No Gevrey constant or extra radius restriction
is needed here: the parameter theorem already supplies summability of
these costs at the chosen exponent. -/
theorem firstTreePaddedThinEnvelope_fixed_costs
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstIntegrationCutoff) (F : RGAdmissible Ξ)
    (ζ : ℝ × ℝ → ℂ) (radius a c Cg u : ℝ) (hc : 0 ≤ c) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
    ∀ (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
    ∀ x y : Fin (rgPlanarPatternSize P) → ℤ × ℤ,
      firstTreePaddedThinEnvelope D ζ radius a c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
        (K*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  let we := firstNodeWhiteExternalCost D.weights ζ radius a c
  let be := firstNodeOrdinaryBlackCost D.weights ζ radius a c
  have hwe : 0 ≤ we := firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
  have hbe : 0 ≤ be := by
    unfold be firstNodeOrdinaryBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg radius)
  let K := 1+Real.sqrt (1+u^2)+we+be+Cg/u
  have hgu : 0 ≤ Cg/u := (div_pos hCg hu).le
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro β hβ ξ hξ Q twist htwist P x y
  obtain ⟨R,hR⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
  have hcoeff := (hR D.weights twist htwist P).1
  rw [← (firstTreeSplitCertificate_planar_eq Q R P).1] at hcoeff
  apply firstNode_thin_envelope_le_of_costs _ _ _ _ K (rgFermionThinRate F β) _ hK.le
    (by unfold rgFermionThinRate; positivity)
  · intro i; exact hwe
  · intro i; positivity
  · intro i; exact hbe
  · intro i; positivity
  · intro i
    have hsqrt : 1 ≤ Real.sqrt (1+u^2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have hh := max_le hsqrt (hgram.2.1 (y i))
    dsimp [K]
    linarith
  · intro i
    have hh := hgram.2.2 (.ordinary (x i))
    change ‖B (.ordinary (x i))‖ ≤ Cg/u at hh
    have hm : max 1 ‖B (.ordinary (x i))‖ ≤ 1+Cg/u := max_le (by linarith) (by linarith)
    dsimp [K]
    linarith [Real.sqrt_nonneg (1+u^2)]
  · simpa only [rgPlanarPatternSupportFinset_card,firstTreeCanonicalInputCoefficient,
      Bool.false_eq_true,ite_false] using hcoeff

end TiltedIsing.Impl.RG
