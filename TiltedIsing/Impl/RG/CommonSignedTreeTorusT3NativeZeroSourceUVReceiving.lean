-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVSeedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientUVOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVJetUniform
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVVacuumMember
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveLimit
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import Mathlib.Tactic

/-! # Receiving the positive-degree cutoff-zero comparison on the native member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped ENNReal FirstSourceGaussianBanach

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

/-- The degree-two seed diagonal includes precisely the residual
quadratic in the native zero-source preparation at cutoff zero. -/
theorem physicalT3_nativeUVResidualForm_eq_preparedDiagonal
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) :
    physicalT3NativeUVResidualForm G frame O =
      bilinearForm G.modes (Matrix.diagonal (preparedUVResidualDiagonal G frame O 0)) := by
  classical
  let D := physicalNativeShellChart (movingNativeChart O)
  let q A := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist A) ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 (q O)
  let J := coefficientRgRetainedCutoffModes D 0 (q D)
  let a (i : Fin G.modes) := witnessMovingCompensatingJet (sourceFastSetup frame.family frame.member)
    (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  let den := physicalTorusUVJetFactor G frame O 0
  change ExteriorAlgebra.map (finiteVolumeActiveModeProjection J)
      (bilinearForm G.modes (Matrix.diagonal fun i => (if i ∈ I then a i else 0) / den i)) = _
  simp only [bilinearForm, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    rw [show pair i i = ExteriorAlgebra.ι ℂ (blackVector i) *
      ExteriorAlgebra.ι ℂ (whiteVector i) from rfl]
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;>
      simp [hI, hJ, I, J, q, D, a, den, preparedUVResidualDiagonal, ExteriorAlgebra.map_apply_ι]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Sample the planar absorbed compensating jet on the retained grid.
The planar covariance section and affine jet specify its reciprocal
before the sample. -/
@[expose] noncomputable def physicalT3NativePlanarUVResidualDiagonal {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    (P : PhysicalDispersionSetup) (i : Fin G.modes) : ℂ :=
  let D := physicalNativeShellChart (movingNativeChart O)
  let q A := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist A) ∘ G.grid
  let w := (G.grid i).1
  let a := vacuumPlanarSectionJet P w (q O i)
  if i ∈ coefficientRgRetainedCutoffModes D 0 (q D) then
    a / (1 + vacuumPlanarSectionDiagonal O 0 w (q O i) * a)
  else 0

/-- The finite compensating quadratic matches the sampled planar
reciprocal on the common retained grid. -/
theorem physicalT3_preparedUVResidualDiagonal_eq_planarSymbol
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup frame.family frame.member)) :
    preparedUVResidualDiagonal G frame O 0 =
      physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup frame.family frame.member) := by
  classical
  funext i
  let D := physicalNativeShellChart (movingNativeChart O)
  let q A := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist A) ∘ G.grid
  let P := sourceFastSetup frame.family frame.member
  let w := (G.grid i).1
  let I := coefficientRgRetainedCutoffModes O 0 (q O)
  let J := coefficientRgRetainedCutoffModes D 0 (q D)
  let a := vacuumPlanarSectionJet P w (q O i)
  change (if i ∈ I ∧ i ∈ J then witnessMovingCompensatingJet P
    (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) /
      physicalTorusUVJetFactor G frame O 0 i else 0) =
    if i ∈ J then a / (1 + vacuumPlanarSectionDiagonal O 0 w (q O i) * a) else 0
  by_cases hi : i ∈ J
  · have hOld : i ∈ I := vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 0 hi
    have hActive : 0 < adaptedInfraredCutoff O 0 (q O i) :=
      lt_of_le_of_ne (infraredCutoff_value_bounds O.shell _).1 (Finset.mem_filter.mp hOld).2.symm
    have hJet := frame.compensatingJet_eq_activeFlavourJet_of_chart O (congrFun hp)
      (congrFun hχ) (G.grid i) hActive
    rw [ite_eq_left ⟨hOld, hi⟩, ite_eq_left hi, hJet,
      physicalT3_nativeUVJetFactor_eq_planar_of_chart G frame O hp hχ i]
    rfl
  · rw [ite_eq_right (fun h => hi h.2), ite_eq_right hi]

private theorem nativeUVReceiving_norm_of_finsets {Γ : AddSubgroup (ℤ × ℤ)}
    (diff : ℕ → FiniteVolumeJetChart Γ) {B : ℝ}
    (hMass : ∀ W : Finset (ℕ × FiniteVolumeJetIndex Γ),
      ∑ p ∈ W, ‖diff p.1 p.2‖ ≤ B) :
    Summable (fun k => ‖diff k‖) ∧ (∑' k, ‖diff k‖) ≤ B := by
  let f (p : ℕ × FiniteVolumeJetIndex Γ) := ‖diff p.1 p.2‖
  have hF := summable_of_sum_le (f := f) (fun _ => norm_nonneg _) hMass
  have hNorm (k : ℕ) : ‖diff k‖ = ∑' i : FiniteVolumeJetIndex Γ, f (k, i) := by
    simpa only [f, ENNReal.toReal_one, Real.rpow_one, div_one] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) (diff k)
  simp_rw [hNorm]
  refine ⟨hF.prod, ?_⟩
  rw [← hF.tsum_prod]
  exact hF.tsum_le_of_sum_le hMass

/-- On the supplied member the scalar UV orders and nonzero jet factors
follow from the vacuum and free grid bounds. The residual quadratic
agrees with the sampled planar symbol. A common bound on finite
windows of the signed retained coordinates and their independent
planar readout supplies the weighted UV seed. Each chart coordinate
carries the degree factorial, derivative powers and anchored spatial weight. -/
theorem physicalT3_nativePreparedUVSeed_on_member_of_receivingWindows
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo : ℝ}
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) :
    ∃ cap > 0, ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∀ {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (Bseed rate : ℝ),
    ∀ᶠ β : ℝ in atTop, let slice := F.slice β
    ∀ (hβ : β ∈ slice.betaRange) (δ : ℝ), 0 < δ → ∃ N₀ : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ slice.parameterRange)
      (_Q : RGCoefficientSplitCertificate slice β hβ ξ hξ)
      (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let O := P.O i y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let radius := infraredScale D.shell 0
    ∀ {T : RGTorusShape} (hT : T ∈ slice.tori), N₀ ≤ T.scale → rgTorusShapeNorm T ≤ H →
    ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∀ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
    hf ▸ frame.member = y → ∀ r : ℝ, r ≠ 0 →
    ∀ (V : JetKernel A.shell.p) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    let input := PhysicalT2BulkHistory.input A V 0
    let cut := P.cut i
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let read := G.read D κ ρ 0
    let Γ := torusFirstStepModePeriodLattice T
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let vac := physicalTorusUVSiteLogOrder slice β ξ hT G frame O cut r G.sites X 0
    let field := physicalTorusUVSiteFieldLogOrder slice β ξ hT G frame O cut r G.sites X 0
    let planeJet := bilinearForm G.modes (Matrix.diagonal
      (physicalT3NativePlanarUVResidualDiagonal G O (sourceFastSetup (P.fast i) y)))
    ∀ (h₀ : input.FiniteAt κ ρ radius) (plane : ℕ → Algebra G.modes)
      (diff : ℕ → FiniteVolumeJetChart Γ),
    HasSum (fun k => proj (plane k)) (proj (read (G.periodize D hκ hρ 0 input h₀) - planeJet)) →
    (∀ k, proj (read (diff k)) = proj (field k - vac k • 1 - plane k)) →
    (∀ k, WitnessGridChartBalanced (diff k)) →
    (∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ), ∑ p ∈ I, ‖diff p.1 p.2‖ ≤
      Bseed * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * radius))) →
    PhysicalT3NativePreparedUVSeed slice β ξ hT G frame O cut V u hκ hρ Bseed rate δ := by
  obtain ⟨capVac, hCapVac, hVac⟩ :=
    physicalT3_nativeUVVacuum_on_member F hexistence hparity W hSupport hH hlo
  obtain ⟨capJet, hCapJet, hJet⟩ := physicalT3_nativeUVJetGridError_uniform_on_member support H hSupport hH
  refine ⟨min capVac capJet, lt_min hCapVac hCapJet, ?_⟩
  intro s b P hCap κ ρ hκ hρ Bseed rate
  obtain ⟨_, _, hVac⟩ := hVac P (hCap.trans (min_le_left ..))
  obtain ⟨_, _, hJet⟩ := hJet W s b P (hCap.trans (min_le_right ..))
  obtain ⟨Nmesh, hMesh⟩ := exists_nat_ge (2 * H + 1)
  filter_upwards [hVac] with β hVac
  intro slice hβ δ hδ
  obtain ⟨Nvac, hVac⟩ := hVac hβ δ hδ
  refine ⟨max Nmesh Nvac, ?_⟩
  intro ξ hξ Q i y O A D radius T hT hN hShape G hTwist frame hf hy r hr V u
    input cut proj read Γ X vac field planeJet h₀ plane diff hPlane hRead hBal hMass
  have hSize : 2 * H < (T.scale : ℝ) :=
    (lt_add_one _).trans_le (hMesh.trans (by exact_mod_cast (le_max_left Nmesh Nvac).trans hN))
  have hSetup : sourceFastSetup frame.family frame.member = sourceFastSetup (P.fast i) y := by
    cases frame with
    | mk family member n order J q scale hScale =>
      change family = P.fast i at hf
      subst family
      change member = y at hy
      subst member
      rfl
  obtain ⟨hFactor, _⟩ := hJet i y hShape hSize G frame hSetup
  have hNonzero (j : Fin G.modes) : physicalTorusUVJetFactor G frame O 0 j ≠ 0 := by
    intro hZero
    have hj : ‖physicalTorusUVJetFactor G frame O 0 j - 1‖ ≤ 1/2 := hFactor j
    rw [hZero] at hj
    norm_num at hj
  obtain ⟨hBulk, hVacDiff, _, _, _⟩ :=
    hVac ξ hξ Q i y hT ((le_max_right Nmesh Nvac).trans hN) hShape G hTwist frame hf hy r hr
  let bulk := physicalT3NativeUVPlanarOrder slice β ξ i.val
    (physicalVacuumNativeLatticeRow (P.fast i) y O 0)
  let volume : ℂ := rgTorusVolume T
  have hScaled : Summable (fun k => ‖volume * bulk k‖) := by
    simpa only [norm_mul] using hBulk.mul_left ‖volume‖
  have hScalar : Summable (fun k => ‖vac k‖) :=
    (hVacDiff.add hScaled).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      simpa only [sub_add_cancel] using norm_add_le (vac k - volume * bulk k) (volume * bulk k)
  have hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member) := by
    rw [hSetup]
    exact (P.chart i y).2.1
  have hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup frame.family frame.member) := by
    rw [hSetup]
    exact physicalTorusUVOuterCutoff_eq_of_physicalChart (P.fast i) y O (P.chart i y)
  have hJetMatch : physicalT3NativeUVResidualForm G frame O = planeJet := by
    rw [physicalT3_nativeUVResidualForm_eq_preparedDiagonal,
      physicalT3_preparedUVResidualDiagonal_eq_planarSymbol G frame O hp hχ, hSetup]
  have hZero : read (0 : FiniteVolumeJetChart Γ) = 0 := by
    have h := finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p (G.flavorTwist D) G.grid κ ρ radius 0 0
    change read (0 + 0) = read 0 + read 0 at h
    rw [zero_add] at h
    exact add_eq_left.mp h.symm
  have hBalZero : WitnessGridChartBalanced (0 : FiniteVolumeJetChart Γ) := by
    intro n a _ x
    rw [lp.coeFn_zero]
    rfl
  obtain ⟨hSum, hBound⟩ := nativeUVReceiving_norm_of_finsets diff hMass
  exact physicalT3_nativePreparedUVSeed_of_signedRows slice β ξ hT G frame O cut V u hκ hρ Bseed rate δ
    r hr hNonzero hScalar h₀ plane planeJet diff 0 hPlane hRead
    (by change proj (read 0) = proj _; rw [hZero, hJetMatch, sub_self])
    hBal hBalZero hSum (by simpa only [norm_zero, zero_add] using hBound)

end TiltedIsing.Impl.RG.Packet3
