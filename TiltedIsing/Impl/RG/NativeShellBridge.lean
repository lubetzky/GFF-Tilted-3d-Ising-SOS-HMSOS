-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor

/-!
# The available inputs at a native trajectory

This bridge keeps the `.Corrected` as a named input. It extracts its
connected-correction summability and its corrected field/UV Taylor
reconstructions, and converts an independently supplied positive-radius
marked norm of `T.bulk` into the first-integration UV tuple bound. It does
not claim the source-shell pointwise induction; that still needs the fixed-mark
shell estimates for `T.correctedSource` and the connected correction.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ}
  {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
  {w : LiquidHoneycombWeights} {d : ℝ}
variable (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The missing input at the native member: one positive source
radius for the marked norm of the actual first-integration kernel. -/
def PositiveRadiusMarkedBulkInput : Prop :=
  ∃ ρ : ℝ≥0, ∃ B : ℝ, 0 < ρ ∧
    firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤ ENNReal.ofReal B

/-- The positive-radius marked norm supplies the tuple estimate for the
first-integration part of `T.uvSource` (main `CoefficientRgSourceUltravioletMarkedTaylor.lean`). -/
theorem firstIntegrationUVTupleBound
    (h : T.PositiveRadiusMarkedBulkInput) :
    ∃ ρ : ℝ≥0, ∃ B : ℝ, 0 < ρ ∧
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤ ENNReal.ofReal B ∧
      ∀ m (e : Fin m → CoefficientRgEdge),
        ‖coefficientRgSourceTupleReadout
          (coefficientRgFirstStepUltravioletSource T.bulk) e‖ ≤
          (max 1 B * (ρ : ℝ)⁻¹) ^ m *
            Real.exp (-T.spatialWeight.val *
              Real.sqrt (coefficientRgEdgeTupleDiameter e)) := by
  obtain ⟨ρ, B, hρ, hmarked⟩ := h
  refine ⟨ρ, B, hρ, hmarked, ?_⟩
  intro m e
  exact coefficientRgUltraviolet_tuple_le_of_markedNorm T.bulk T.spatialWeight
    T.fieldWeight ρ (by exact_mod_cast hρ) hmarked e

/-- The shell-facing Taylor reconstructions from `.Corrected`, stated
with an edge-set radius. The statement supplies a common radius, so choosing
that same radius for every finite `E` is valid. -/
def CorrectedTaylorByEdgeSet (r : ℝ≥0) : Prop :=
  ∀ E : Finset CoefficientRgEdge, ∃ rE : ℝ, 0 < rE ∧ rE ≤ (r : ℝ) ∧
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ < rE →
      (∀ n α p, P188.AbsSum
        (fun v : Σ m : ℕ, Fin (m + 1) → E =>
          T.correctedSource (List.ofFn fun i => (v.2 i).val) n α p *
            ∏ i, A (v.2 i))
        (T.sourceField A n α p)) ∧
      P188.AbsSum
        (fun v : Σ m : ℕ, Fin (m + 1) → E =>
          P188.uv T (fun i => (v.2 i).val) * ∏ i, A (v.2 i))
        (T.uvSource A)

/-- The corrected statement yields the source-field and full UV Taylor sums on
each support, including the connected summand already present in `T.uvSource`. -/
theorem correctedTaylorByEdgeSet_of_P188
    {a c K : P188.Pos} {r : ℝ≥0} (h : P188.Corrected T a c K r)
    (hr : 0 < r) : T.CorrectedTaylorByEdgeSet r := by
  rcases h with ⟨_, _, _, hfield, huv⟩
  intro E
  refine ⟨r, by exact_mod_cast hr, le_rfl, ?_⟩
  intro A hA
  constructor
  · intro n α p
    exact (hfield n α p).2 E A hA
  · exact huv.2 E A hA

/-- Named-input bundle for the part that can be
assembled: the corrected-source estimates, connected correction,
edge-set Taylor reconstruction, and positive-radius first integration. -/
theorem correctedSourceInputPackage
    {a c K : P188.Pos} {r : ℝ≥0} (h : P188.Corrected T a c K r)
    (hr : 0 < r) (hbulk : T.PositiveRadiusMarkedBulkInput) :
    T.CorrectedTaylorByEdgeSet r ∧
      (∀ ρ : ℝ≥0, ρ ≤ r →
        P188.mass T a c ρ ≤ ENNReal.ofReal (K.val * (d + ρ))) ∧
      (∀ l : SourceWord, l ≠ [] →
        P188.AbsSum (Packet3.connectedScalarRoot (P188.pairing T) (P188.input T) l)
          (Packet3.connectedScalar (P188.pairing T) (P188.input T) l)) ∧
      (∃ ρ : ℝ≥0, ∃ B : ℝ, 0 < ρ ∧
        firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight ρ ≤ ENNReal.ofReal B ∧
        ∀ m (e : Fin m → CoefficientRgEdge),
          ‖coefficientRgSourceTupleReadout
            (coefficientRgFirstStepUltravioletSource T.bulk) e‖ ≤
            (max 1 B * (ρ : ℝ)⁻¹) ^ m *
              Real.exp (-T.spatialWeight.val *
                Real.sqrt (coefficientRgEdgeTupleDiameter e))) := by
  refine ⟨T.correctedTaylorByEdgeSet_of_P188 h hr, h.1, h.2.2.1,
    T.firstIntegrationUVTupleBound hbulk⟩

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

end
