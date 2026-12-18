-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedSubsetInversion
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticMassContact
import Mathlib.Tactic

/-! # Bare mass cancellation on the ordinary grouped plane cuts -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A phase-covariant signed plane row gives zero to either bare
diagonal mass label. The contact sign includes the exchanged word. -/
theorem nativePositionBareDiagonalContact_eq_zero_of_inversion
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (chirality : Bool)
    (hInv : μ.map Neg.neg = (∏ l, nativePositionInversionSign (β l) (dirs l)) • μ) :
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β ζ μ
      (.inl (nativePositionLocalPairColors chirality, none)) = 0 := by
  classical
  let γ := nativePositionLocalPairColors chirality
  change nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β ζ μ
    (.inl (γ, none)) = 0
  by_cases hf : f = 2
  · subst f
    by_cases hColor : β = γ ∨ (fun i => β (Equiv.swap 0 1 i)) = γ
    · apply nativePositionQuadraticMassContact_plane_eq_zero_of_inversion
      intro hOrder
      have hSum : (dirs 0).length + (dirs 1).length = 0 := by
        simpa only [ordinaryJetOrder, Fin.sum_univ_two] using hOrder
      have hd₀ : dirs 0 = [] := List.length_eq_zero_iff.mp (by omega)
      have hd₁ : dirs 1 = [] := List.length_eq_zero_iff.mp (by omega)
      have hSign : (∏ l, nativePositionInversionSign (β l) (dirs l)) = -1 := by
        rcases hColor with h | h
        · simp [h, γ, hd₀, hd₁, Fin.prod_univ_two, nativePositionInversionSign,
            nativePositionLocalPairColors]
        · have hb₁ : β 1 = (chirality, true) := by
            simpa [γ, nativePositionLocalPairColors, Equiv.swap_apply_left] using congrFun h 0
          have hb₀ : β 0 = (chirality, false) := by
            simpa [γ, nativePositionLocalPairColors, Equiv.swap_apply_right] using congrFun h 1
          simp [hb₀, hb₁, hd₀, hd₁, Fin.prod_univ_two, nativePositionInversionSign]
      simpa only [hSign, neg_one_smul] using hInv
    · rw [quadraticMassContact_eq]
      simp [nativePositionQuadraticContactSign, not_or.mp hColor |>.1, not_or.mp hColor |>.2]
  · have hdeg : ¬ f = nativePositionLocalWordLabels.degree 0 (.inl (γ, none)) := hf
    unfold nativePositionContactAmplitude
    exact dite_eq_right hdeg

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Each actual grouped plane Taylor cut has zero signed bare diagonal
contact under the incoming occurrence phases. Its history integrability
is taken on the signed product of the input rows and the tree positions. -/
theorem finiteWindowGroupedPlaneOrdinaryContact_bareDiagonal_eq_zero_of_inversion
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (U : SelectedPlaneWords) (p : Σ r, FiniteWindowGroupedCutIndex r) (chirality : Bool) :
    let K := finiteWindowGroupedCut p.2.1 p.2.2
    let f := fun i : Fin (p.1+1) => (p.2.1 i).1.val
    let β := fun i : Fin (p.1+1) => Prod.fst ∘ (p.2.1 i).2
    let dirs := fun i : Fin (p.1+1) => selectedPlaneDirections ∘ (p.2.1 i).2
    let row := fun i : Fin (p.1+1) => U (f i) 0 (p.2.1 i).2 Fin.elim0
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    (∀ i, IsFiniteMeasure (row i).variation) →
    (∀ i, (row i).map Neg.neg =
      (∏ l, nativePositionInversionSign (β i l) (dirs i l)) • row i) →
    (∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun v : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAtRatio D z j K.occurrences K.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H 0 v.1 v.2))
        ((referenceUV_coefficientProduct row).variation.prod volume)) →
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j U
      (.inl (nativePositionLocalPairColors chirality, none)) p = 0 := by
  intro K f β dirs row χ ψ hFinite hInv hInt
  let (i : Fin (p.1+1)) : IsFiniteMeasure (row i).variation := hFinite i
  exact nativePositionBareDiagonalContact_eq_zero_of_inversion (K.trim dirs (by decide))
    K.colors ζ _ chirality
    (K.coefficient_map_inversion_atRatio_of_input D z j hz 0 dirs row (fun _ => 1)
      ((p.1 + 1 : ℂ)⁻¹) hInv hInt)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
