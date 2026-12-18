-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepInteractionCarrier
public import TiltedIsing.Impl.RG.BulkFirstStepPhysicalInsertionMap
import Mathlib.Tactic

/-! # The actual window insertion is the original admissible action

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. Reindexing preserves every source,
coefficient, physical endpoint and Grassmann word before integration.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The physical family enumerates the exact finite source-window index. -/
noncomputable def firstBulkInteractionEnumerationEquiv
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    FirstBulkFinitePhysicalInput (firstBulkInteractionPatterns window) J ≃
      FirstSourceInteractionWindowIndex L T J window := by
  let e : FirstBulkFinitePhysicalInput (firstBulkInteractionPatterns window) J ≃
      firstSourceInteractionWindowInputSet L T J window := by
    unfold firstSourceInteractionWindowInputSet
    exact firstBulkInteractionCarrierEquiv L T J window
  letI := firstSourceInteractionWindowInputFintype L T J window
  exact e.trans (Fintype.equivFin _)

set_option backward.isDefEq.respectTransparency false in
/-- Enumeration preserves the original combined input exactly. -/
theorem firstBulkInteractionEnumerationEquiv_input
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (i : FirstBulkFinitePhysicalInput (firstBulkInteractionPatterns window) J) :
    firstSourceFiniteInputMap J (firstSourceInteractionWindowInputEmbedding L T J window
      (firstBulkInteractionEnumerationEquiv L T J window i)) =
      firstBulkFinitePhysicalInputMap (firstBulkInteractionPatterns window) J i := by
  letI := firstSourceInteractionWindowInputFintype L T J window
  simpa only [firstSourceInteractionWindowInputSet,firstBulkInteractionEnumerationEquiv,firstSourceInteractionWindowInputEmbedding,
    Equiv.trans_apply,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Function.Embedding.subtype_apply,Equiv.symm_apply_apply,id_eq] using
    firstBulkInteractionCarrierEquiv_input L T J window i

set_option backward.isDefEq.respectTransparency false in
/-- The entire window insertion is the original unsplit admissible
interaction on Ω plus all of J, before exponentiation or Gaussian
integration. There is no source-containment premise. -/
theorem firstBulkInteractionWindowAction_eq_original
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : (HexVertex × HexVertex) → ℂ)
    (J : Finset FirstSourceEdge) (Afree : FirstSourceEdge → ℂ)
    (window : Finset HexVertex) {d : ℕ} (field : HexVertex → GeneratorSpace d) :
    let input := firstSourceFiniteInputMap J ∘ firstSourceInteractionWindowInputEmbedding L T J window
    (∑ i : FirstSourceInteractionWindowIndex L T J window,
      firstSourceCombinedCoefficient Q w twist A J Afree (input i) •
        ((firstSourceCombinedWord L T (input i)).map (fun x => ExteriorAlgebra.ι ℂ
          (firstBulkPhysicalSlotField (firstSourceCombinedData L T (input i)).2.2 field x))).prod) =
      firstBulkOriginalPhysicalAction F β ξ w twist A (firstBulkInteractionPatterns window) J Afree field := by
  dsimp only
  rw [← firstBulkCanonicalPhysicalAction_eq_original Q L T w twist A
    (firstBulkInteractionPatterns window) J Afree field]
  unfold firstBulkCanonicalPhysicalAction
  symm
  apply Fintype.sum_equiv (firstBulkInteractionEnumerationEquiv L T J window)
  intro i
  exact (congrArg (fun p : FirstSourceCombinedInput =>
    firstSourceCombinedCoefficient Q w twist A J Afree p •
      ((firstSourceCombinedWord L T p).map (fun x => ExteriorAlgebra.ι ℂ
        (firstBulkPhysicalSlotField (firstSourceCombinedData L T p).2.2 field x))).prod)
    (firstBulkInteractionEnumerationEquiv_input L T J window i)).symm

end TiltedIsing.Impl.RG
