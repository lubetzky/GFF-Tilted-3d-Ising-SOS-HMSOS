-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalFixedPoint
import Mathlib.Tactic

/-! # First-step matching fields from the signed moving kernel -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ComplexConjugate

/-- The anchored estimate for the signed first-step kernel supplies continuity,
reality, and a shared bound for the actual matching readouts. The constant
depends on the norm parameters and the fixed outer scale. It is chosen before
the coefficient slice, the packing data, and the moving chart
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgMovingFirstStep_matchingFields_of_signedBounds
    [LinearOrder FieldOccurrence]
    (a c : {u : ℝ // 0 < u}) (s : {u : ℝ // 0 < u}) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
        {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
        {b : ℝ} {C₁ : FirstStepFamilyConstants}
        (K : FirstStepFamilyData (DressedSourceParameter s.val b) C₁)
        (D : DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
        (r : {u : ℝ // 0 < u})
        (hp : ∀ y ω ω', ω ≠ ω' →
          2 * r.val < momentumTorusDistance ((D y).shell.p ω) ((D y).shell.p ω'))
        (δ : ℝ) (_hδ : 0 ≤ δ),
        let V := fun y => movingFirstStepSignedKernel Q K L T 1 sites y
        (∀ A, Continuous fun y => V y A) →
        Continuous (fun y => (D y).shell.p 0) →
        (∀ y, (D y).shell.p 1 = -(D y).shell.p 0) →
        (∀ y A, conj (V y A) = V y A) →
        ∀ hbound : ∀ y, anchoredKernelNorm (V y) a c ≤ ENNReal.ofReal δ,
        let W := fun y => movingFirstStepPhysicalInteraction Q L T K y sites a c r
          (D y).shell.p (hp y) (ne_of_lt ((hbound y).trans_lt ENNReal.ofReal_lt_top))
        let σ := fun y => (W y).toJetKernel.symbol 1 (jetQuadraticLabels 0) 0
        let g := fun y => (((W y).toJetKernel.localReadout s.val).slope 0 0,
          ((W y).toJetKernel.localReadout s.val).slope 0 1)
        Continuous σ ∧ Continuous g ∧
          (∀ y, s.val⁻¹ * ‖σ y‖ + ‖g y‖ ≤ C * δ) ∧
          ∀ y, CriticalLocalCoefficientsReal ((W y).toJetKernel.localReadout (s.val / 2)) := by
  obtain ⟨P, hP, hdata⟩ := movingFirstStep_matchingReadout_of_anchoredNorm a c
  refine ⟨(s.val⁻¹ + 1) * P, mul_pos (add_pos (inv_pos.mpr s.property) zero_lt_one) hP, ?_⟩
  intro Ξ _ F β hβ ξ hξ Q L T sites b C₁ K D r hp δ hδ V hV hp₀ hp₁ hreal hbound W σ g
  have hW y n α x : (W y).lattice.coefficient n α x =
      initialEndpoint_orderedSupport (V y) (initialEndpoint_originalTuple α (fun i => -x i)) := rfl
  obtain ⟨hσ, hg, hs⟩ := hdata W V hW hV hp₀ δ hδ hbound s.val s.property
  exact ⟨hσ, hg, fun y => by simpa only [mul_assoc] using hs y,
    fun y => movingFirstStep_localReadout_real_of_signedCoefficients (W y) (V y)
      (hW y) (hreal y) (hp₁ y) (s.val / 2)⟩

end TiltedIsing.Impl.RG
