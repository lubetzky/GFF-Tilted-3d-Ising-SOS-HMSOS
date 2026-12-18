-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPhysicalPoint
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCommonLift
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeReserves
import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
import Mathlib.Tactic.Ring

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51
open scoped ENNReal InnerProductSpace

local instance stoppedScalarShellFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selected regular shell has the joint Gram and line reserve needed
for both the centered vacuum orders and the scalar Taylor comparisons. -/
theorem s8Stopped_scalarShellReserve_of_sampledBounds
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β d : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (critical : SourceCriticalCoordinates) (j : ℕ)
    {H I lo κ K c₁ cΓ Cp a : ℝ} (hH : 1 ≤ H) (hI : 1 ≤ I)
    (hlo : 0 < lo) (hκ : 0 ≤ κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ha : 0 < a) (hCp : 0 ≤ Cp) (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K) :
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let D := T.native
    let Γ := torusFirstStepModePeriodLattice p.T
    let g := T.shells j
    let τ := p.G.flavorTwist D
    let s := infraredScale D.shell j
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let Λ := max (c₁ / cg) ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    T.IsMatched → rgTorusShapeNorm p.T ≤ H → ‖jetAdaptedMomentumInverse D‖ ≤ I →
    lo ≤ (p.T.scale : ℝ) * s → SourceRGShellBounds D j K c₁ cΓ g →
    (∀ (l r : JetLeg) (x : ℤ × ℤ),
      ‖(sourceRGShellPairing D g).value (l, x) (r, 0)‖ *
        jetKernelOneStepLineWeight K s x ≤ Cp * s ^ (1 + (l.2.order + r.2.order))) →
    (∀ i, (physicalT3HybridSampledShells p.G A u).eigenvalue j i =
      g (p.G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (p.G.grid i))) ∧
    0 < cg ∧ 0 < Λ ∧
    (∀ l r t, ‖J (l, t) (r, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) ∧
    (∀ l r, s ^ 2 * (∑ t, ‖J (l, t) (r, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) ∧
    ∃ l r : JetLeg × ((ℤ × ℤ) ⧸ Γ) →
        PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)),
      (∀ x y, J x y = ⟪l x, r y⟫_ℂ) ∧ (∀ x, ‖l x‖ ≤ 1) ∧ (∀ y, ‖r y‖ ≤ 1) := by
  intro T A u D Γ g τ s cg Λ J hMatched hShape hInv hStop hShell hPoint
  obtain ⟨_, _, hcg, _, hLinePos, rfl, rfl, hBudget⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H I lo c₁ cΓ (zero_lt_one.trans_le hH)
      hI hlo hc₁ hcΓ
  have hSpare : 0 ≤ K - κ := sub_nonneg.mpr
    ((le_add_of_nonneg_right (mul_nonneg ha.le (Real.sqrt_nonneg _))).trans hK)
  have hShell' : SourceRGShellBounds D j (κ + (K - κ)) c₁ cΓ g := by
    rwa [show κ + (K - κ) = K by ring]
  have hτ := Packet8NativeTrajectoryAt.flavorTwist_norm p.G D
  obtain ⟨_, hLine, hGram⟩ := hBudget p.T hShape D hInv j κ (K - κ) hSpare g
    (jetWickAdaptedRadius_lt_pi D j) hShell' τ hτ hStop
  have hPoint' := (Classical.choose_spec (sourcedChart_quotientPoint_uniform hH hlo ha)).2
    p.T hShape D j hCp g hShell hPoint hStop τ hτ cg κ hcg hκ hK
  refine ⟨T.hybridSampledShells_eigenvalue_eq hMatched p.G j, hcg,
    hLinePos.trans_le (le_max_left ..), ?_, ?_, hGram⟩
  · intro l r t
    simpa only [sub_zero] using ((hPoint' (l, t) (r, 0)).trans (le_max_right (c₁ / cg) _))
  · intro l r
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have h := (le_div_iff₀ (pow_pos hs 2)).mp (hLine l r)
    rw [tsum_fintype, mul_comm] at h
    exact h.trans (le_max_left _ _)

end TiltedIsing.Impl.RG.Packet3

end
