-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
import TiltedIsing.Impl.RG.DiracParityFlavorExchange
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExteriorProfile
import Mathlib.Tactic

/-! # Evaluation of the absorbed zero-jet waves through the actual exterior lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

private theorem fieldBlackCharacter_apply (w : Fin 2) (q : ℝ × ℝ) (x : Pt) :
    finiteVolumeJetChargeCharacter (jetBlackLabel w) q x =
      Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)) := by
  have h : jetLabelSign (jetBlackLabel w) = 1 := by fin_cases w <;> norm_num [jetLabelSign,jetBlackLabel]
  change Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
    momentumPairing q (rgIntegerDisplacement x) : ℝ) : ℂ)) = _
  rw [h,one_mul]

/-- Successive colour-preserving generator substitutions multiply
their coefficient matrices in the order of the original site row. -/
theorem vacuumPlanarSpatial_emittedColourMap_comp
    {n m d : ℕ} (B W : Matrix (Fin n) (Fin m) ℂ)
    (R S : Matrix (Fin m) (Fin d) ℂ) :
    (firstStepGaussianLinearGeneratorMap (fun i j => R i j) (fun i j => S i j)).comp
      (firstStepGaussianLinearGeneratorMap (fun i j => B i j) (fun i j => W i j)) =
      firstStepGaussianLinearGeneratorMap (fun i j => (B*R) i j) (fun i j => (W*S) i j) := by
  apply diracGenerator_linear_ext
  · intro i
    simp only [LinearMap.comp_apply,firstStepGaussianLinearGeneratorMap_black,map_sum,map_smul,
      Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
    rw [Finset.sum_comm]
  · intro i
    simp only [LinearMap.comp_apply,firstStepGaussianLinearGeneratorMap_white,map_sum,map_smul,
      Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
    rw [Finset.sum_comm]

/-- For a retained mode, pulling either zero-jet wave through the true
outer exterior profile keeps its absorbed reciprocal and replaces
its relative momentum by the physical shifted momentum, including
the opposite phase of a white leg. -/
theorem vacuumPlanarSpatial_fieldExteriorWave_tendsto
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart D.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2*C.scale < firstIntegrationBoundaryScale D.weights)
    (hsep : 6*C.scale < ‖liquidRootPlus D.weights - liquidRootMinus D.weights‖)
    (hprofile : ∀ k, D.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2*C.scale) k)
    (i : Fin G.modes) (u w : (V : Finset Pt) → V → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ V x, ‖u V x‖ ≤ M) (hw : ∀ V x, ‖w V x‖ ≤ M) (s : Pt) :
    let Γ := torusFirstStepModePeriodLattice T
    let A := physicalNativeShellChart (movingNativeChart O)
    let q (B : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist B) ∘ G.grid
    let p := O.shell.p (G.grid i).1
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    let v (p : ℝ × ℝ) (x : Pt) :=
      Complex.exp (Complex.I * (momentumPairing p (rgIntegerDisplacement x) : ℂ))
    let r := (physicalTorusUVJetFactor G S O 1 i)⁻¹
    i ∈ coefficientRgRetainedCutoffModes A 1 (q A) →
    (∀ x, Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then u V ⟨x,hx⟩ else 0) atTop (𝓝 (r * v (q O i) x))) →
    (∀ x, Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then w V ⟨x,hx⟩ else 0) atTop (𝓝 (r * v (q O i) (-x)))) →
    Tendsto (fun V : Finset Pt =>
      ∑ x : V, D.externalKernel S.member (s-x.val) * (v p x.val * u V x))
      atTop (𝓝 (r * v k s)) ∧
    Tendsto (fun V : Finset Pt =>
      ∑ x : V, D.externalKernel S.member (x.val-s) * (v p (-x.val) * w V x))
      atTop (𝓝 (r * v k (-s))) := by
  intro Γ A q p k v r hi hu' hw'
  let χ : AddChar Pt ℂ := finiteVolumeJetChargeCharacter (jetBlackLabel (G.grid i).1) k
  let b x := D.externalKernel S.member x
  let U (V : Finset Pt) (x : V) := v p x.val * u V x
  let W (V : Finset Pt) (x : V) := v p (-x.val) * w V x
  have hχ (x : Pt) : χ x = v k x := fieldBlackCharacter_apply _ _ _
  have hphase (x : Pt) : v k x = v p x * v (q O i) x :=
    vacuumPlanarSpatial_fieldPhysicalPhase_eq G O i x
  have hn (x : Pt) : ‖v p x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hU (V : Finset Pt) (x : V) : ‖U V x‖ ≤ M := by
    simpa only [U,norm_mul,hn,one_mul] using hu V x
  have hW (V : Finset Pt) (x : V) : ‖W V x‖ ≤ M := by
    simpa only [W,norm_mul,hn,one_mul] using hw V x
  have hMul (x : Pt) : v p x * (r * v (q O i) x) = r * χ x := by
    rw [hχ,hphase]
    ring
  have hU' (x : Pt) : Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then U V ⟨x,hx⟩ else 0) atTop (𝓝 (r * χ x)) := by
    rw [← hMul]
    refine (tendsto_const_nhds.mul (hu' x)).congr' (Eventually.of_forall fun V => ?_)
    by_cases h : x ∈ V
    · simp only [U,dite_eq_left h]
    · simp only [dite_eq_right h,mul_zero]
  have hW' (x : Pt) : Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then W V ⟨x,hx⟩ else 0) atTop (𝓝 (r * χ (-x))) := by
    rw [← hMul]
    refine (tendsto_const_nhds.mul (hw' x)).congr' (Eventually.of_forall fun V => ?_)
    by_cases h : x ∈ V
    · simp only [W,dite_eq_left h]
    · simp only [dite_eq_right h,mul_zero]
  obtain ⟨hB,_⟩ := vacuumPlanarSpatial_externalFourier_of_profile D S.member hboundary hprofile
  have hFourier : (∑' x, b x * χ (-x)) = 1 := by
    have hz (x : Pt) : v k (-x) =
        Complex.exp (-Complex.I * (momentumPairing k (rgIntegerDisplacement x) : ℂ)) := by
      unfold v
      congr 1
      simp only [momentumPairing,rgIntegerDisplacement,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
      push_cast
      ring
    simp only [hχ,hz]
    exact vacuumPlanarSpatial_fieldExternalFourier_eq_one_of_retained G S O hO D hF hscale
      hboundary hsep hprofile i hi
  have h := vacuumPlanarSpatial_outgoingFourierLift_tendsto b χ r U W M hM hB hU hW hU' hW' s
  dsimp only at h
  simp only [hFourier,one_mul] at h
  simpa only [b,U,W,hχ] using h

end TiltedIsing.Impl.RG.Packet3

