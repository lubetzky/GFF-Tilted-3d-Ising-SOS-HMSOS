-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExport
public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import Mathlib.Tactic

/-! # The T3 export on the empty support

On the empty edge support the projected source vanishes, so the T3 export
is trivial as soon as the response is based at zero. consumes the
export only at the empty support, so
`PhysicalT3SourceAt` reduces to nonempty supports.
-/

public section

namespace TiltedIsing.Impl.RG

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The full native source response is based at zero. -/
theorem sourceLimit_zero (T : Packet8NativeTrajectoryAt hb hx w d)
    (E : Finset CoefficientRgEdge) :
    T.sourceLimit (0 : CoefficientRgFiniteSource E) = 0 := by
  change T.uvSource (0 : CoefficientRgFiniteSource E) +
    ∑' j, T.shellSource j (0 : CoefficientRgFiniteSource E) = 0
  simp only [T.uvSource_zero, T.shellSource_zero, tsum_zero, add_zero]

/-- On the empty support the native source response vanishes identically. -/
theorem sourceLimit_empty (T : Packet8NativeTrajectoryAt hb hx w d)
    (A : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) : T.sourceLimit A = 0 := by
  have hA : A = 0 := funext fun e => absurd e.property (Finset.notMem_empty _)
  rw [hA, T.sourceLimit_zero]

end Packet8NativeTrajectoryAt

namespace Packet3

open Dimers Lozenge Transfer

/-- The projection of a source on the empty support vanishes. -/
theorem torusFirstStepProjectSources_empty (T : RGTorusShape)
    (A : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) :
    torusFirstStepProjectSources T ∅ A = fun _ => 0 := by
  funext edge
  simp [torusFirstStepProjectSources]

variable {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
variable (hβ : β ∈ F.betaRange) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
variable (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
variable (S : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ)
variable (R C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)

/-- The T3 export follows from its nonempty supports when the response
vanishes on the empty support and the empty-support error constant is
nonnegative. On the empty support the two Berezin integrals coincide. -/
theorem physicalT3SourceAt_of_nonempty
    (hS : ∀ A : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge), S ∅ A = 0)
    (hC : 0 ≤ C ∅)
    (h : ∀ E : Finset CoefficientRgEdge, E.Nonempty →
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori),
      rgTorusShapeNorm T ≤ H → max (N ∅) (N E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ R E →
      ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
        ‖rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E A) -
          Complex.exp (S E A) * rgBerezin F β hβ ξ hξ T hT w y hy (fun _ => 0)‖ ≤
          C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ) :
    PhysicalT3SourceAt hβ hξ w D Δ S R C N H := by
  intro E
  by_cases hE : E.Nonempty
  · exact h E hE
  · obtain rfl : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    intro T hT _ _ A _ y hy _
    rw [torusFirstStepProjectSources_empty, hS, Complex.exp_zero, one_mul, sub_self, norm_zero]
    have hN : 0 ≤ (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    unfold hmsosCanonicalSourceNormalization
    positivity

end Packet3

end TiltedIsing.Impl.RG
