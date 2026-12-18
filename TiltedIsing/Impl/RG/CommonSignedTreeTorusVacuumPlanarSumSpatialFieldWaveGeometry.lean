-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExteriorProfile
import all TiltedIsing.Impl.Transfer.LastModeMovingGrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVExteriorPlateau
import Mathlib.Tactic

/-! # The external Fourier plateau at the retained field modes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge MeasureTheory Transfer Weak51

/-- The unprojected plane-jet substitution in the grid units used by
the native field polynomial. The black leg includes the inverse
volume and the white leg carries the opposite Fourier phase. -/
@[expose] noncomputable def vacuumPlanarSpatial_gridEmit
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) : GeneratorSpace m →ₗ[ℂ] GeneratorSpace G.modes :=
  let Γ := torusFirstStepModePeriodLattice T
  let N : ℂ := Fintype.card (Pt ⧸ Γ)
  let q i := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
  let W (j : Fin m) (i : Fin G.modes) (sign : ℝ) :=
    if infraredLabelFlavor (ix j).1.1 = (G.grid i).1 then
      jetLegMultiplier (ix j).1.1 (ix j).1.2 (q i) *
        Complex.exp (Complex.I *
          ((sign * momentumPairing (q i) (rgIntegerDisplacement (ix j).2.val) : ℝ) : ℂ))
    else 0
  firstStepGaussianLinearGeneratorMap (fun j i => N⁻¹ * W j i 1) (fun j i => W j i (-1))

/-- The original plane wave is the product of the Fermi phase and the
relative jet wave. Passing from the relative grid to the actual
momentum does not change the wave on any integer site. -/
theorem vacuumPlanarSpatial_fieldPhysicalPhase_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (i : Fin G.modes) (x : Pt) :
    let a := G.grid i
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) a
    let k := torusFirstStepActualModeMomentum G.twist a.2⁻¹
    let wave (g : ℝ × ℝ) :=
      Complex.exp (Complex.I * (momentumPairing g (rgIntegerDisplacement x) : ℂ))
    wave k = wave (O.shell.p a.1) * wave q := by
  intro a q k wave
  have hq : q = physicalTorusChartDifference k (O.shell.p a.1) := by
    simpa only [q,k,CoefficientRgSampledPhysicalGrid.flavorTwist,inv_inv,Prod.eta] using
      lastMode_shiftedGridMomentum_eq_chartDifference T G.twist O.shell.p a.1 a.2⁻¹
  obtain ⟨m,n,hk⟩ := physicalTorusChartDifference_reconstruct_shell k (O.shell.p a.1)
  rw [← hq] at hk
  have hadd (p r : ℝ × ℝ) : wave (p+r) = wave p * wave r := by
    have he : momentumPairing (p+r) (rgIntegerDisplacement x) =
        momentumPairing p (rgIntegerDisplacement x) + momentumPairing r (rgIntegerDisplacement x) := by
      simp only [momentumPairing,Prod.fst_add,Prod.snd_add]
      ring
    simp only [wave,he,Complex.ofReal_add,mul_add,Complex.exp_add]
  have hperiod : wave (2*Real.pi*(m:ℝ),2*Real.pi*(n:ℝ)) = 1 := by
    unfold wave
    rw [← Complex.exp_int_mul_two_pi_mul_I (m*x.1+n*x.2)]
    congr 1
    simp only [momentumPairing,rgIntegerDisplacement]
    push_cast
    ring
  rw [hk,hadd,hperiod,mul_one,hadd]

/-- The selected exterior kernel is exactly one on every native
retained mode in physical momentum units. The compact Fourier
support therefore inserts no additional factor in a surviving leg. -/
theorem vacuumPlanarSpatial_fieldExternalFourier_eq_one_of_retained
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart D.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2*C.scale < firstIntegrationBoundaryScale D.weights)
    (hsep : 6*C.scale < ‖liquidRootPlus D.weights - liquidRootMinus D.weights‖)
    (hprofile : ∀ k, D.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2*C.scale) k)
    (i : Fin G.modes) :
    let Γ := torusFirstStepModePeriodLattice T
    let A := physicalNativeShellChart (movingNativeChart O)
    let q (D : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    i ∈ coefficientRgRetainedCutoffModes A 1 (q A) →
    (∑' x : Pt, D.externalKernel S.member x *
      Complex.exp (-Complex.I * (momentumPairing k (rgIntegerDisplacement x) : ℂ))) = 1 := by
  intro Γ A q k hi
  have hin := vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 1 hi
  have hχne := (Finset.mem_filter.mp hin).2
  have houter := physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hO.2.1
    (physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO) i hχne
  have hplateau : D.externalMultiplier S.member k = 1 := by
    rw [hprofile]
    exact vacuumPlanarSection_external_eq_one_of_movingSupport S.family S.member D.weights
      C.scale C.scale_pos hF hscale hboundary hsep k (houter.trans_ne hχne)
  have hMem : k ∈ momentumSquare := torusFirstStepActualModeMomentum_mem G.twist _
  exact ((vacuumPlanarSpatial_externalFourier_of_profile D S.member hboundary hprofile).2
    k ⟨abs_le.mpr hMem.1,abs_le.mpr hMem.2⟩).trans hplateau

/-- The transposed compensator sends the full incoming white jet
wave to its original onsite jet symbol times the undifferentiated
opposite wave. -/
theorem vacuumPlanarSpatial_whiteInputJet_factor
    (P : PhysicalDispersionSetup) (w : Fin 2) (q : ℝ × ℝ) (v : ℂ) :
    (∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P w a *
      (jetLegMultiplier (jetWhiteLabel w) (a.elim JetMultiIndex.zero JetMultiIndex.unit) q * v)) =
      vacuumPlanarSectionJet P w q * v := by
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  simpa only [vacuumPlanarSectionJet] using
    congrArg (· * v) (lastMode_compensatingJet_eq_onsiteSymbol P w q).symm

/-- The unabsorbed zero-jet line in the outgoing white correction
has absolute row mass directly from the shell-control hypothesis. -/
theorem vacuumPlanarSpatial_zeroJetFourierRow_summable
    (O : AdaptedInfraredCutoffData) (C : Fin 2 → ℝ × ℝ → ℂ)
    {κ s Ci Cg : ℝ}
    (G : JetKernelTreeShellControl (sourceRGShellPairing O C) κ s Ci Cg)
    (w : Fin 2) :
    Summable (fun x : Pt =>
      ‖shellInverseFourierInterpolation (C w) (rgIntegerDisplacement x)‖) := by
  let a := (jetBlackLabel w, JetMultiIndex.zero)
  let b := (jetWhiteLabel w, JetMultiIndex.zero)
  let L (x : Pt) := (sourceRGShellPairing O C).value (a,x) (b,0)
  have hs : Summable (fun x : Pt => ‖L x‖) := by
    refine (G.line_summable a b).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    apply le_mul_of_one_le_right (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))
  have hL (x : Pt) : L x =
      shellInverseFourierInterpolation (C w) (rgIntegerDisplacement x) := by
    simpa only [jetLegMultiplier_zero,one_mul] using
      vacuumPlanarSpatial_line_eq_inverse O C w JetMultiIndex.zero x
  simpa only [hL] using hs

end TiltedIsing.Impl.RG.Packet3

