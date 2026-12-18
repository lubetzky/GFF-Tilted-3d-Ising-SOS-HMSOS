-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import all TiltedIsing.Impl.Reference.PositionTrimLiftAgreement
import TiltedIsing.Impl.Reference.PositionWrapEventually
import Mathlib.Tactic

/-! # Agreement of the signed quadratic Taylor branches in the central square -/

public section

open Filter MeasureTheory Set

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)
local notation "pin" => (Sum.inl 0 : Fin 2 ⊕ Fin 0)

/-- If the incoming quadratic lies within the central square at the first
fermion, its signed reanchoring and Taylor displacement are planar. -/
theorem nativePositionQuadraticTrim_restrict_eq_plane
    (T : ℝ) [Fact (0 < T)] (k : ℕ) (moment : (ℝ × ℝ) → ℝ)
    (hm : Measurable moment) (U : VectorMeasure Quad ℂ) [IsFiniteMeasure U.variation]
    (S : Set Quad) (hS : MeasurableSet S)
    (hClose : ∀ x ∈ S, ∀ i, ‖x i - x pin‖ ≤ T/4)
    (hInt : Integrable (fun x => moment (nativeSquareQuadraticDisplacement T x))
      (referenceUV_wrappedCoefficientReanchor T pin (U.restrict S)).variation) :
    nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor T pin)
      (nativeSquareQuadraticDisplacement T) k moment (U.restrict S) =
      nativePositionQuadraticTaylorRowP k moment (U.restrict S) := by
  let wrap := referenceUV_wrapReanchor T pin
  let rel := referenceUV_reanchor (G := ℝ × ℝ) pin
  let V := U.restrict S
  let E := referenceUV_positiveWrap T pin
  have hE : MeasurableSet E := referenceUV_positiveWrap_measurable T pin
  have hAgreement (x : Quad) (hx : x ∈ S) :
      wrap x = rel x ∧ referenceUV_wrapImages T pin x = 0 :=
    referencePlanar_wrapReanchor_eq_of_close T pin x (hClose x hx)
  have hPos : S ⊆ E := by
    intro x hx
    change referenceUV_liftSign (referenceUV_wrapImages T pin x) = 1
    rw [(hAgreement x hx).2]
    exact referenceUV_liftSign_zero
  have hv : IsFiniteMeasure V.variation := by
    dsimp only [V]
    rw [VectorMeasure.variation_restrict hS]
    infer_instance
  have hWrap : Measurable wrap := referenceUV_wrapReanchor_measurable T pin
  have hRel : Measurable rel := referenceUV_reanchor_measurable pin
  have hPin : referenceUV_wrappedCoefficientReanchor T pin V = V.map rel := by
    change ((U.restrict S).restrict E - (U.restrict S).restrict Eᶜ).map wrap = V.map rel
    rw [VectorMeasure.restrict_restrict U hE hS, VectorMeasure.restrict_restrict U hE.compl hS,
      inter_eq_right.mpr hPos, disjoint_compl_left.mono_right hPos |>.inter_eq,
      VectorMeasure.restrict_empty, sub_zero]
    ext A hA : 1
    rw [VectorMeasure.map_apply _ hWrap hA, VectorMeasure.map_apply _ hRel hA,
      VectorMeasure.restrict_apply _ hS (hWrap hA), VectorMeasure.restrict_apply _ hS (hRel hA)]
    congr 1
    ext x
    constructor <;> rintro ⟨hx, hxS⟩
    · refine ⟨?_, hxS⟩
      change rel x ∈ A
      rw [← (hAgreement x hxS).1]
      exact hx
    · refine ⟨?_, hxS⟩
      change wrap x ∈ A
      rw [(hAgreement x hxS).1]
      exact hx
  let d : Quad → ℝ × ℝ := fun x => x (.inl 1)
  let u := nativeSquareQuadraticDisplacement T
  have hd : Measurable d := measurable_pi_apply _
  have hu : Measurable u := hd.comp hWrap
  let η := V.map rel
  have hηle : η.variation ≤ V.variation.map rel := VectorMeasure.variation_map_le
  letI : IsFiniteMeasure η.variation := isFiniteMeasure_of_le _ hηle
  have hDisp : u =ᵐ[η.variation] d := by
    apply ae_mono hηle
    change ∀ᵐ x ∂V.variation.map rel, u x = d x
    apply (ae_map_iff hRel.aemeasurable (measurableSet_eq_fun hu hd)).2
    have hMem : ∀ᵐ x ∂V.variation, x ∈ S := by
      dsimp only [V]
      rw [VectorMeasure.variation_restrict hS]
      exact ae_restrict_mem hS
    filter_upwards [hMem] with x hx
    have hzero : rel x pin = 0 := sub_self _
    have hh (i : Fin 2 ⊕ Fin 0) : ‖rel x i - rel x pin‖ ≤ T/4 := by
      rw [hzero, sub_zero]
      exact hClose x hx i
    have he := congrFun (referencePlanar_wrapReanchor_eq_of_close T pin (rel x) hh).1 (.inl 1)
    change u (rel x) = d (rel x)
    change u (rel x) = d (rel x) - rel x pin at he
    simpa only [hzero, sub_zero] using he
  rw [hPin] at hInt
  change (referencePlanar_p115_taylorJetMeasure k
    (referenceUV_wrappedCoefficientReanchor T pin V) u (moment ∘ u)).map nativeQuadraticJetPin =
    (referencePlanar_p115_taylorJetMeasure k η d (moment ∘ d)).map nativeQuadraticJetPin
  rw [hPin, taylorJetMeasure_congr_ae k η u d (moment ∘ u) (moment ∘ d)
    hu hd (hm.comp hu) (hm.comp hd) hInt hDisp (hDisp.mono fun x hx => congrArg moment hx)]

end TiltedIsing.Impl.Reference.Packet7R1
