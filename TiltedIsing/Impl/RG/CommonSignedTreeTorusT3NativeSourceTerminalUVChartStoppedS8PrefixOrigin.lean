-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BalancedRestartSelected
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedScale

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local instance stoppedPrefixOriginOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Identify the restart's source anchors and field map with the regular
stopped prefix. The lower scale guard is inherited from the actual stop. -/
theorem S8SelectorPoint.stoppedPrefix_origin_of_balancedRestart
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β d : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
    (critical : SourceCriticalCoordinates) (E : Finset CoefficientRgEdge)
    (X : CoefficientRgFiniteSource E) (rUV κ ρ lo hi : ℝ)
    (selected : Fin 2 → Fin p.G.modes) (J : ℕ)
    (P : ℕ → SourcedJetChart (torusFirstStepModePeriodLattice p.T))
    (seed : SourcedJetChart (torusFirstStepModePeriodLattice p.T)) (M : ℝ) :
    let T := p.toNativeTrajectory hm critical
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let u := PhysicalT2BulkHistory.state A T.compensated
    let D := T.native
    let s := infraredScale D.shell
    let Γ := torusFirstStepModePeriodLattice p.T
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      O (S.P.cut p.i) rUV p.G.sites E
    let project := ExteriorAlgebra.map (p.G.projection D 0)
    let diff := physicalT3NativeRegularPrepared p.G A u (UV X) 0 -
      physicalT3NativeRegularPrepared p.G A u (UV 0) 0
    let e := stoppedSourceSites p.T E
    let eQ := fun i : Fin (Fintype.card E) =>
      ((selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1 : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ)
    PhysicalT3TerminalGeometry p.G A u selected J lo hi →
    (∀ j, ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M) →
    (∀ n a z, ¬Even (n+2) → sourcedJetChartDecode Γ e 2 κ ρ (s 0) seed n a z = 0) →
    (∀ n a z, ¬InfraredBalancedLabels (fun i => (a i).1) → sourcedJetChartDecode Γ e 2 κ ρ (s 0) seed n a z = 0) →
    project diff = project (sourcedJetChartPolynomial Γ e κ ρ (s 0) (2 * p.G.modes)
      (fun a z => physicalT3SiteGenerator p.G A (a,z)) seed) →
    (∀ j ≤ J, lo ≤ (p.T.scale : ℝ) * s j ∧ ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M) ∧
    (∀ n a z, ¬Even (n+2) → sourcedJetChartDecode Γ eQ 2 κ ρ (s 0) seed n a z = 0) ∧
    (∀ n a z, ¬InfraredBalancedLabels (fun i => (a i).1) → sourcedJetChartDecode Γ eQ 2 κ ρ (s 0) seed n a z = 0) ∧
    project diff = project (sourcedJetChartPolynomial Γ eQ κ ρ (s 0) (2 * p.G.modes)
      (fun a z => finiteVolumeBBFSiteField Γ (p.G.flavorTwist D)
        (finiteVolumeBBFGridField Γ p.G.grid) a.1 a.2 z) seed) := by
  intro T O A u D s Γ UV project diff e eQ hGeo hMass hOdd hCharge hRead
  have hSite : e = eQ := stoppedSourceSites_eq_planarSiteClasses p.T E
  have hScale := T.stoppedPlanarScaleBounds_of_terminalGeometry p.G selected J lo hi hGeo
  rw [← hSite]
  exact ⟨fun j hj => ⟨(hScale j hj).1, hMass j⟩, hOdd, hCharge, hRead⟩

end TiltedIsing.Impl.RG.Packet3

end
