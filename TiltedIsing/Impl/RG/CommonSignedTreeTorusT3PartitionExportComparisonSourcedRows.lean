-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonPreparedPrefixEarlyRate

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local instance stoppedComparisonSourcedOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Shrink the prepared sourced prefix to the shared comparison disc and
put its estimates in the order consumed by the initialized source callback. -/
theorem s8Stopped_comparisonSourcedRows_of_preparedPrefix
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates) (E : Finset CoefficientRgEdge) (rUV : ℝ)
    {κ ρ L M r rChart c rate B Berr : ℝ}
    (hRadius : rChart ≤ r) (hRate : c ≤ rate) (hB : B ≤ Berr) (hBerr : 0 ≤ Berr)
    (Q Qplane : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)) :
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let u := PhysicalT2BulkHistory.state A T.compensated
    let Γ := torusFirstStepModePeriodLattice p.T
    let s := infraredScale T.native.shell
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites E
    let project j := ExteriorAlgebra.map (p.G.projection T.native j)
    let wave (l : JetLeg) z := finiteVolumeBBFSiteField Γ (p.G.flavorTwist T.native)
      (finiteVolumeBBFGridField Γ p.G.grid) l.1 l.2 z
    let aug X j := grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) j)
    let prep X j := physicalT3NativeRegularPrepared p.G A u (UV X) j
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let row (X : CoefficientRgFiniteSource E) j : SourcedJetRows Γ := fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype)
          (fun n => sourceRGSourceFieldDifference T.native T.shells T.prescription
            T.compensated T.sourceField j X (n + 2)) n a z
    let FieldRows X (P : ℕ → SourcedJetChart Γ) j :=
      sourcedJetChartDecode Γ (stoppedSourceSites p.T E) 2 κ ρ (s j) (P j) = row X j
    let Mass (P chart : ℕ → SourcedJetChart Γ) j :=
      L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1
    let Support (chart : ℕ → SourcedJetChart Γ) j := stoppedS8ChartSupport Γ
      (stoppedSourceSites p.T E) κ ρ (s j) (chart j)
    let Read X (chart : ℕ → SourcedJetChart Γ) j := project j (prep X j - prep 0 j) =
      project j (sourcedJetChartPolynomial Γ (stoppedSourceSites p.T E) κ ρ (s j)
        (2 * p.G.modes) wave (chart j))
    let Error (P chart : ℕ → SourcedJetChart Γ) b rate j :=
      ‖chart j - P j‖ ≤ (7 / 3 : ℝ) ^ j * (b * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s j)))
    (∀ X, ‖X‖ ≤ r → GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
      ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ p.frame.J,
        FieldRows X P j ∧ ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M ∧ aug 0 j ≠ 0 ∧ aug X j ≠ 0 ∧
        Support chart j ∧ Read X chart j ∧ Mass P chart j ∧ Error P chart B rate j) →
    ∀ X, ‖X‖ ≤ rChart → GrassmannEven (UV X) ∧
      ∃ P chart : ℕ → SourcedJetChart Γ, ∀ j ≤ p.frame.J,
        FieldRows X P j ∧ Mass P chart j ∧ ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M ∧
        aug X j ≠ 0 ∧ Support chart j ∧ Read X chart j ∧ Error P chart Berr c j := by
  intro T A u Γ s UV project wave aug prep χ row FieldRows Mass Support Read Error hPrefix X hX
  obtain ⟨_, hEven, P, chart, hPrefix⟩ := hPrefix X (hX.trans hRadius)
  refine ⟨hEven, P, chart, fun j hj => ?_⟩
  obtain ⟨hField, hPlanar, _, hAug, hSupport, hRead, hMass, hError⟩ := hPrefix j hj
  refine ⟨hField, hMass, hPlanar, hAug, hSupport, hRead, hError.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (mul_le_mul hB ?_ (Real.exp_pos _).le hBerr) (by positivity)
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hRate) (Real.sqrt_nonneg _))

end TiltedIsing.Impl.RG.Packet3
