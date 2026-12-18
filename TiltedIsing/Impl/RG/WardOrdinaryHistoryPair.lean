-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryTreePair
public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.Reference.LatticeMixedCoefficients
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- With the root left in absolute coordinates, the signed history of the
Haar-restored children is the pinned central tree integral. There is no
free area factor. The identity retains the signed Wick determinant. -/
theorem wardOrdinaryHistory_pair_eq_central
    {r q t d s : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin s → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin s)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : ((Fin t ⊕ Fin s) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (root : Fin (r+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D/2*L
    let word := nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val
      pick χ ψ dirs keepSource anchor F
    let V (i : Fin (r+1)) := if i = root then U i else referenceUV_restoreCoefficient T (U i)
    let vol := Measure.pi (fun _ : Fin H.1.val.toList.length =>
      (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
    (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      ∫ᵛ y, (∫ x, word (nativePositionHistoryPlacement A pick H root y x) ∂vol)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  intro T word V vol
  obtain ⟨hw, C, hC⟩ := mixedRestoredWordTest_measurable_bounded D g j L hL A e u H.1.val
    H.1.property H.2.val pick χ ψ dirs keepSource anchor F hF B hB
  exact wardOrdinaryHistory_pair_eq_central_of_images hf T A pick H root U word hw C hC
    (nativeMixedLabelledRestoredWordTest_add_images ht D g j L hL A e u H.1.val H.2.val
      pick χ ψ dirs keepSource anchor F)

end TiltedIsing.Impl.RG.Weak51.WardMerger
