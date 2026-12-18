-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarLengthStatement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlaneLongMass

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- Restrict the long planar mass of a fixed labelled word to nonzero
relative source images. The restriction preserves the common rooted price. -/
theorem physicalFieldBarePlanar_nonzeroImage_mass_le_of_lengthMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {E : Finset CoefficientRgEdge} {m : ℕ}
    (e : Fin (m+1) → E) {κ ρ s H σ τ B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hLength : physicalFieldBarePlanarSmoothLengthBound D β ξ w G S O (Subtype.val ∘ e)
      κ ρ s σ τ hρ hs B) :
    let I := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner), {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let src := (fun j : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge j.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let row (i : I) :=
      physicalFieldBarePlanarSmoothChart D β ξ w G S O (Subtype.val ∘ e) i.2.1 i.2.2.1
        i.2.2.2.val (Nat.sub_add_cancel i.2.2.2.property) src κ ρ s hρ hs
    let J := {i : I // i.2.2.1.val.2 ≠ 0}
    let rate := min (τ * Real.sqrt (1 / (48*H))) (σ / (96*H))
    (∀ j : J, (T.scale : ℝ) / (24*H) ≤
      2 * (∑ v, ((j.val.2.2.1.val.1 v).edges.card : ℝ)) + j.val.2.2.2.val.selectedLength) →
    ∀ U : Finset J, ∑ j ∈ U, ‖row j.val‖ ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter (torusFirstStepModePeriodLattice T) src)) *
        Real.exp (-rate * Real.sqrt ((T.scale : ℝ)*s)) * B := by
  intro I src row J rate hCut U
  let K := {i : I // (T.scale : ℝ) / (24*H) ≤
    2 * (∑ v, ((i.2.2.1.val.1 v).edges.card : ℝ)) + i.2.2.2.val.selectedLength}
  let incl : J ↪ K :=
    ⟨fun j => ⟨j.val, hCut j⟩, fun a b h => Subtype.val_injective (congrArg (fun j : K => j.val) h)⟩
  unfold physicalFieldBarePlanarSmoothLengthBound at hLength
  obtain ⟨hSum, hTotal⟩ := physicalFieldBarePlanarSmoothChart_longSizeNorm_le_of_lengthMass
    D β ξ w hT G S O e hκ hρ hs hs₁ hH hσ hτ hLength.1 hLength.2
  change Summable (fun i : K => ‖row i.val‖) at hSum
  have hBound := (hSum.sum_le_tsum (U.map incl) (fun _ _ => norm_nonneg _)).trans hTotal
  rw [Finset.sum_map] at hBound
  exact hBound

end TiltedIsing.Impl.RG.Packet3
