-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShrunkImageTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedWindingDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedInitialComparison
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- Combine the shrunk torus winding bound and the shrunk omitted planar
image mass on the same disc. An ordered comparison to an initial chart
requires its decoded rows to equal the zero-image slice. -/
theorem physicalT3_uvRestart_sub_initial_le_of_zeroImageDecode_and_shrunkLengthMass
    (H : ℝ) (hH : 0 < H) (E : Finset CoefficientRgEdge) :
    ∃ N₀ : ℕ, ∀ {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
      {T : RGTorusShape} (hT : T ∈ D.tori), D.shapeConstant ≤ H → N₀ ≤ T.scale →
    ∀ (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
      (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
      (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
      {κ ρ σ τ R B C Bfull c Cw Bw θ rate : ℝ}
      (hκ : 0 ≤ κ) (hρ : 0 < ρ), O.shell.dStar.val ≤ 1 →
    0 ≤ R → 0 ≤ B → 0 ≤ C → 0 ≤ Bw → 0 < Cw →
    0 ≤ σ → 0 ≤ τ → 0 < θ → θ < 1 → (E.card : ℝ) * R * C ≤ 1 / 2 →
    let s := O.shell.dStar.val
    let hs := O.shell.dStar.property
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I (m : ℕ) (e : Fin (m+1) → E) :=
      Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let row (i : PhysicalT3RootedSourceIndex E I) :=
      physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O (Subtype.val ∘ i.2.1)
        i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property)
        src κ ρ s hρ hs
    let keep : Set (PhysicalT3RootedSourceIndex E I) := {i | i.2.2.2.2.1.val.2 = 0}
    let cTail := min (τ * Real.sqrt (1 / (48 * H))) (σ / (96 * H))
    let Bw' := θ * (Bw * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (fun e : E => torusFirstStepModeCoordinates e.val.1))))
    let Bt := (2 * θ) * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ src)) * B
    0 ≤ rate → rate ≤ c → rate ≤ cTail →
    physicalT3_uvSmoothAlternatingWindingAt D β ξ hT G S O cut r o E κ ρ s c Cw Bw hκ hρ hs →
    (∀ m (e : Fin (m+1) → E), physicalFieldBarePlanarSmoothLengthBound D β ξ cut.cutoff.weights G S O
      (Subtype.val ∘ e) κ ρ s σ τ hρ hs (B * C^(m+1))) →
    PhysicalT3RootedSourceBudget R Bfull row →
    ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ θ * min R (1 / (2 * ((E.card : ℝ) + 1) * Cw)) →
    let seeds := physicalT3_uvSmoothAlternatingRestartCharts D β ξ hT G S O cut r o X κ ρ hκ hρ
    let zeroImage := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
      (sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs (∑' i : keep, physicalT3RootedSourceTerm row X i.val))
    ∀ initial : SourcedJetChart Γ,
      sourcedJetChartDecode Γ src 2 κ ρ (s/2) zeroImage =
        sourcedJetChartDecode Γ src 2 κ ρ (s/2) initial →
      ‖seeds.1 - initial‖ ≤ (Bw' + Bt) * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * (s/2))) := by
  let tail := physicalFieldBarePlanar_restart_zeroImage_sub_le_of_shrunkLengthMass H hH E
  refine ⟨tail.choose, ?_⟩
  intro Ξ _ D β ξ T hT hShape hN G S O cut r o κ ρ σ τ R B C Bfull c Cw Bw θ rate
    hκ hρ hs₁ hR hB hC hBw hCw hσ hτ hθ hθ₁ hPack s hs Γ src I row keep cTail Bw' Bt
    hRate hRateWind hRateTail hWind hLength hBudget X hX seeds zeroImage initial hDecode
  have hXwind := hX.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ.le)
  have hXtail := hX.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hθ.le)
  have hW := physicalT3_uvSmoothAlternatingRestartCharts_sub_le_of_shrunkDisc D β ξ hT G S O
    cut r o X hκ hρ hCw hθ hθ₁ hWind hXwind
  have hT' := tail.choose_spec D β ξ cut.cutoff.weights hT hShape hN G S O
    hκ hρ hs hs₁ hσ hτ hR hB hC hθ.le hθ₁.le hPack hLength hBudget (X := X) hXtail
  refine sourcedStopped_initialComparison_of_zeroImageDecode Γ src hρ (half_pos hs)
    (Nat.cast_nonneg _) hRate hRateWind hRateTail ?_ ?_ seeds.1 seeds.2 zeroImage initial hDecode ?_ ?_
  · dsimp only [Bw']
    positivity
  · dsimp only [Bt]
    positivity
  · simpa only [Bw', mul_assoc] using hW
  · have hScale : 2 * (s / 2) = s := by ring
    rw [hScale]
    refine hT'.trans_eq ?_
    dsimp only [Bt]
    ring

end TiltedIsing.Impl.RG.Packet3
