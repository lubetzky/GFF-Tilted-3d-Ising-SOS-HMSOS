-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSeedCharts
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVSeedBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingBalance
import Mathlib.Tactic

/-! # Balance of the native torus restart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- The signed torus restart has balanced decoded rows on the source ball.
The existing winding budget supplies convergence before the rows are read. -/
theorem physicalT3_uvSmoothAlternatingRestartCharts_torus_decode_unbalanced_of_windingAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {κ ρ c C B : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hX : ‖X‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * C))
    (hWind : physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G S O cut r o E
      κ ρ O.shell.dStar.val c C B hκ hρ O.shell.dStar.property) :
    let Γ := torusFirstStepModePeriodLattice T
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let s := infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0
    let seed := (physicalT3_uvSmoothAlternatingRestartCharts D β ξ hT G S O cut r o X κ ρ hκ hρ).1
    ∀ n a x, ¬ InfraredBalancedLabels (fun j => (a j).1) →
      sourcedJetChartDecode Γ e 2 κ ρ s seed n a x = 0 := by
  intro Γ e s seed n a x ha
  let s₀ := O.shell.dStar.val
  have hs₀ := O.shell.dStar.property
  have hsEq : s = s₀ / 2 := by
    change (s₀ / 2) / (2 : ℝ)^0 = s₀ / 2
    rw [pow_zero, div_one]
  let I (m : ℕ) (w : Fin (m+1) → E) := PhysicalT3UVChartFibre T w
  let row (i : PhysicalT3RootedSourceIndex E I) :=
    physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o i.2.1 κ ρ s₀ hρ hs₀ i.2.2
  let u := physicalT3RootedSourceTerm row X
  let carry := sourcedJetHalfCarry Γ e 2 κ ρ s₀ hκ hρ hs₀
  have hs : 0 < s := by rw [hsEq]; exact half_pos hs₀
  change sourcedJetChartDecode Γ e 2 κ ρ s
    (sourcedJetChartAlternating Γ e 2 κ ρ s hρ hs (carry (∑' i, u i))) n a x = 0
  apply sourcedJetChartAlternating_decode_unbalanced Γ e 2 κ ρ s hρ hs _ ?_ a x ha
  intro a' x' ha'
  rw [hsEq, sourcedJetHalfCarry_decode]
  let p : SourcedJetIndex Γ := ⟨n, a', x'⟩
  letI indexOne : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let L : SourcedJetChart Γ →L[ℂ] ℂ :=
    (sourcedJetChartWeight Γ e 2 κ ρ s₀ p : ℂ)⁻¹ •
      lp.evalCLM ℂ (fun _ : SourcedJetIndex Γ => ℂ) 1 p
  have hRead (v : SourcedJetChart Γ) :
      L v = sourcedJetChartDecode Γ e 2 κ ρ s₀ v n a' x' := by
    let w : ℂ := sourcedJetChartWeight Γ e 2 κ ρ s₀ p
    change w⁻¹ * v p = v p / w
    exact (div_eq_inv_mul _ _).symm
  have hSum : Summable u :=
    (physicalT3_rootedSourceTerm_summable_norm_of_budget row hWind.1 hX).of_norm
  have hEach (i : PhysicalT3RootedSourceIndex E I) : L (u i) = 0 := by
    dsimp only [u, physicalT3RootedSourceTerm]
    rw [map_smul, hRead]
    have hRow := physicalT3_uvSmoothChartRow_decode_unbalanced D β ξ hT G S O cut r o
      i.2.1 κ ρ s₀ hρ hs₀ i.2.2 a' x' ha'
    change sourcedJetChartDecode Γ e 2 κ ρ s₀ (row i) n a' x' = 0 at hRow
    rw [hRow, smul_zero]
  rw [← hRead, L.map_tsum hSum]
  simp only [hEach, tsum_zero]

end TiltedIsing.Impl.RG.Packet3
