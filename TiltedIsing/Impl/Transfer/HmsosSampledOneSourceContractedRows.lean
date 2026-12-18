-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceContractionAssembly
import Mathlib.Tactic

/-! # Exterior identities and absolute rows of the contracted step -/

public section

namespace TiltedIsing.Impl.RG

/-- The centered physical contraction is the running successor
minus the normalized carry. Consequently its rows are summable
and have the same exterior and charge identities (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceContractedStep_rows_and_exterior
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (origin : ℤ × ℤ) (j : ℕ)
    (hδ : ∀ n α x, DifferentiableAt ℂ (fun t : ℂ =>
      sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory O.initialInteraction δ₀
        j (t • a) n α x) 0)
    (hderiv : CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j) :
    let U (j : ℕ) : SourceRGRawKernel := sourceRGRawOneSource (sourceRGSourceFieldDifference D
      O.normalizedShells O.prescribedHistory O.initialInteraction δ₀ j) a
    let W (j : ℕ) : SourceRGRawKernel := fun n α x => U j n α (fun l => x l + origin)
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j).recenterSource origin
    let B := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction g V.value (W j))
    SourceRGRawExteriorField (U j) → SourceRGRawExteriorField (U (j + 1)) →
    (∀ k α, Summable (U j (2 * k + 2) α)) → (∀ k α, Summable (U (j + 1) (2 * k + 2) α)) →
    SourceRGRawExteriorField B ∧ ∀ k α, Summable (B (2 * k + 2) α) := by
  intro U W ζ g V B hj hs hrj hrs
  have hW (k : ℕ) (hk : SourceRGRawExteriorField (U k)) : SourceRGRawExteriorField (W k) :=
    ⟨fun n α x π => hk.1 n α (fun l => x l + origin) π,
      fun n α x hc => hk.2 n α (fun l => x l + origin) hc⟩
  have hrows (n : ℕ) (hn : ∀ k α, Summable (U n (2 * k + 2) α))
      (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) : Summable (W n (2 * k + 2) α) :=
    (hn k α).comp_injective (Equiv.addRight (fun _ : Fin (2 * k + 2) => origin)).injective
  have he : W (j + 1) = sourceRGRawNormalize ζ
      (sourceRGRawAdd (W j) (sourceRGRawMarkedContraction g V.value (W j))) :=
    sourceRGRawOneSource_centered_succ_of_contractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j origin hδ hderiv
  have hdiff (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      B n α x = W (j + 1) n α x - ζ⁻¹ ^ (n / 2) * W j n α x := by
    have h := congrFun (congrFun (congrFun he n) α) x
    simp only [sourceRGRawNormalize, sourceRGRawAdd, mul_add] at h
    rw [h]
    simp only [B, sourceRGRawNormalize, add_sub_cancel_left]
  refine ⟨⟨?_, ?_⟩, fun k α => ?_⟩
  · intro n α x π
    rw [hdiff, hdiff, (hW (j + 1) hs).1 n α x π, (hW j hj).1 n α x π]
    ring
  · intro n α x h
    rw [hdiff, (hW (j + 1) hs).2 n α x h, (hW j hj).2 n α x h, mul_zero, sub_zero]
  · exact ((hrows (j + 1) hrs k α).sub ((hrows j hrj k α).mul_left _)).congr
      (fun x => (hdiff _ α x).symm)

end TiltedIsing.Impl.RG
