-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarWhiteWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarLiftedColumns
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExteriorProfile
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import TiltedIsing.Impl.RG.DiracParityFlavorExchange
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSiteWave
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldExteriorWave
import Mathlib.Tactic

/-! # Actual cutoff-zero planar exterior columns on the shifted grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology Matrix

private theorem cutoffZeroExternalFourier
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
    i ∈ coefficientRgRetainedCutoffModes A 0 (q A) →
    (∑' x : Pt, D.externalKernel S.member x *
      Complex.exp (-Complex.I * (momentumPairing k (rgIntegerDisplacement x) : ℂ))) = 1 := by
  intro Γ A q k hi
  have hin := vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 0 hi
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

/-- For a retained mode, pulling either zero-jet wave through the true
outer exterior profile keeps its absorbed reciprocal and replaces
its relative momentum by the physical shifted momentum, including
the opposite phase of a white leg. -/
private theorem cutoffZeroExteriorWave_tendsto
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
    let r := (physicalTorusUVJetFactor G S O 0 i)⁻¹
    i ∈ coefficientRgRetainedCutoffModes A 0 (q A) →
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
    exact cutoffZeroExternalFourier G S O hO D hF hscale
      hboundary hsep hprofile i hi
  have h := vacuumPlanarSpatial_outgoingFourierLift_tendsto b χ r U W M hM hB hU hW hU' hW' s
  dsimp only at h
  simp only [hFourier,one_mul] at h
  simpa only [b,U,W,hχ] using h

/-- The actual exterior lift of the two reduced waves converges on
each retained native mode. The black and white limits have the same
jet factor before the signed physical colour normalizations. -/
private theorem cutoffZeroEmittedConvolution_tendsto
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
    {M₀ κ σ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    (gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ σ Ci Cg)
    (i : Fin G.modes) (s : Pt) :
    let Γ := torusFirstStepModePeriodLattice T
    let A := physicalNativeShellChart (movingNativeChart O)
    let q (D : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
    let w := (G.grid i).1
    let P := sourceFastSetup S.family S.member
    let d := vacuumPlanarSectionDiagonal O 0 w
    let j := vacuumPlanarSectionJet P w (q O i)
    let c (x : Pt) := shellInverseFourierInterpolation d (rgIntegerDisplacement x)
    let a (x : Pt) := shellInverseFourierInterpolation (fun k => d k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let b (p : ℝ × ℝ) (x : Pt) :=
      Complex.exp (Complex.I * (momentumPairing p (rgIntegerDisplacement x) : ℂ))
    let M (V : Finset Pt) : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let u (V : Finset Pt) := (1+M V)⁻¹ *ᵥ (fun y : V => b (q O i) y.val)
    let t (V : Finset Pt) := (1+(M V).transpose)⁻¹ *ᵥ (fun y : V => b (q O i) (-y.val))
    let v (V : Finset Pt) (x : V) := b (q O i) (-x.val) - j * ∑ y : V, c (y.val-x.val) * t V y
    let p := O.shell.p w
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    let r := (physicalTorusUVJetFactor G S O 0 i)⁻¹
    i ∈ coefficientRgRetainedCutoffModes A 0 (q A) →
      Tendsto (fun V : Finset Pt =>
        ∑ x : V, D.externalKernel S.member (s-x.val) * (b p x.val * u V x)) atTop (𝓝 (r*b k s)) ∧
      Tendsto (fun V : Finset Pt =>
        ∑ x : V, D.externalKernel S.member (x.val-s) * (b p (-x.val) * v V x)) atTop (𝓝 (r*b k (-s))) := by
  intro Γ A q w P d j c a b M u t v p k r hi
  obtain ⟨B,hB,hu,hv,hu₀,hv₀⟩ :=
    physicalT3_nativeUVPlanarWhiteZeroJet_tendsto_of_memberReserves G S O hO hM gc i
  exact cutoffZeroExteriorWave_tendsto G S O hO D hF hscale hboundary hsep hprofile
    i u v B hB hu hv s hi hu₀ hv₀

/-- The full emitted map on an original site tends to the retained
cutoff-zero bare plane wave, with reciprocal scalar units on the two
colours. All mode masks and the inverse jet factor are retained. -/
theorem physicalT3_nativeUVPlanarEmittedSiteWave_tendsto_of_memberReserves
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
    {M κ σ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ σ Ci Cg)
    (n : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (n V) ≃ JetLeg × V)
    (x : HexVertex) :
    let P := sourceFastSetup S.family S.member
    let A := physicalNativeShellChart (movingNativeChart O)
    let s := torusFirstStepModeCoordinates x.1
    let a : ℂ := Real.sqrt C.scale
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let g := torusFirstStepModeGauge G.twist
    let r := a*N⁻¹ / (-(f⁻¹*g))
    let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
      (fun (_ : Fin 1) y => a * D.externalKernel S.member (s-y.val))
    let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
      (fun (_ : Fin 1) y => a⁻¹ * D.externalKernel S.member (y.val-s))
    let L V := firstStepGaussianLinearGeneratorMap (b V) (w V)
    let J V := vacuumPlanarSpatial_windowCompensator P V (ix V)
    let H V := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
    let U V := 1 + (J V).transpose * H V
    let B V := 1 + H V * (J V).transpose
    let R V := firstStepGaussianLinearGeneratorMap
      ((B V)⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
      ((U V).transpose⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
    let emit V := (G.projection A 0).comp (vacuumPlanarSpatial_gridEmit G O V (ix V))
    Tendsto (fun V : Finset Pt =>
      ((emit V).comp ((R V).comp (L V)))
        (if x.2 then whiteVector (0 : Fin 1) else blackVector (0 : Fin 1)))
      atTop (𝓝 ((if x.2 then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 0 x)) := by
  classical
  intro P A s a N f g r b w L J H U B R emit
  let y := x.2
  let E (V : Finset Pt) := (vacuumPlanarSpatial_gridEmit G O V (ix V)).comp ((R V).comp (L V))
  let Γ := torusFirstStepModePeriodLattice T
  let q (O' : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O') ∘ G.grid
  let K := coefficientRgRetainedCutoffModes A 0 (q A)
  let χ (i : Fin G.modes) (s : Pt) := Complex.exp (Complex.I *
    (momentumPairing (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) (rgIntegerDisplacement s) : ℂ))
  let ρ (i : Fin G.modes) := (physicalTorusUVJetFactor G S O 0 i)⁻¹
  let b0 := -(f⁻¹*g)
  let w0 := -(f*N⁻¹*g⁻¹)
  have ⟨_,hb0,hw0⟩ := vacuumPlanarSpatial_originalFieldColourNormalization T G.twist C.scale C.scale_pos
  have hN : (Fintype.card (Pt ⧸ Γ) : ℂ) = N := by
    exact congrArg (fun z : ℕ => (z : ℂ))
      (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hproj (V : Finset Pt) (i : Fin G.modes) :
      ((G.projection A 0) (E V (blackVector 0))) (i.castLE (by omega)) =
        (if i ∈ K then (E V (blackVector 0)) (i.castLE (by omega)) else 0) ∧
      ((G.projection A 0) (E V (whiteVector 0))) ⟨G.modes+i.val,by omega⟩ =
        (if i ∈ K then (E V (whiteVector 0)) ⟨G.modes+i.val,by omega⟩ else 0) ∧
      ((G.projection A 0) (E V (blackVector 0))) ⟨G.modes+i.val,by omega⟩ = 0 ∧
      ((G.projection A 0) (E V (whiteVector 0))) (i.castLE (by omega)) = 0 := by
    let Z (j : Fin (n V)) (k : Fin G.modes) (sign : ℝ) :=
      if infraredLabelFlavor (ix V j).1.1 = (G.grid k).1 then
        jetLegMultiplier (ix V j).1.1 (ix V j).1.2 (q O k) *
          Complex.exp (Complex.I *
            ((sign * momentumPairing (q O k) (rgIntegerDisplacement (ix V j).2.val) : ℝ) : ℂ))
      else 0
    let EB : Matrix (Fin (n V)) (Fin G.modes) ℂ := fun j k => (Fintype.card (Pt ⧸ Γ) : ℂ)⁻¹ * Z j k 1
    let EW : Matrix (Fin (n V)) (Fin G.modes) ℂ := fun j k => Z j k (-1)
    let LB := Matrix.of (b V)
    let LW := Matrix.of (w V)
    let RB := (B V)⁻¹
    let RW := ((U V).transpose)⁻¹
    have hRL : (R V).comp (L V) = firstStepGaussianLinearGeneratorMap
        (fun j k => (LB*RB) j k) (fun j k => (LW*RW) j k) :=
      vacuumPlanarSpatial_emittedColourMap_comp LB LW RB RW
    have hE : E V = firstStepGaussianLinearGeneratorMap
        (fun j k => (LB*RB*EB) j k) (fun j k => (LW*RW*EW) j k) := by
      change (firstStepGaussianLinearGeneratorMap (fun j k => EB j k) (fun j k => EW j k)).comp
        ((R V).comp (L V)) = _
      rw [hRL]
      exact vacuumPlanarSpatial_emittedColourMap_comp (LB*RB) (LW*RW) EB EW
    rw [hE]
    exact fieldProjectedColumn _ _ K 0 i
  have hbare (i : Fin G.modes) :
      physicalFieldBarePlanarRetainedWave G S O 0 x (i.castLE (by omega)) =
        (if y then 0 else (if i ∈ K then ρ i else 0) * (b0 * χ i s)) ∧
      physicalFieldBarePlanarRetainedWave G S O 0 x ⟨G.modes+i.val,by omega⟩ =
        (if y then (if i ∈ K then ρ i else 0) * (w0 * χ i (-s)) else 0) := by
    have hm : (i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧ i ∈ K) ↔ i ∈ K :=
      ⟨And.right, fun h => ⟨vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 0 h,h⟩⟩
    have hwhite : ¬ G.modes+i.val < G.modes := by omega
    change (if h : (i.castLE (by omega : G.modes ≤ 2*G.modes)).val < G.modes then _ else _) = _ ∧
      (if h : G.modes+i.val < G.modes then _ else _) = _
    simp only [Fin.val_castLE,dite_eq_left i.isLt,dite_eq_right hwhite,Nat.add_sub_cancel_left,
      Fin.eta,ite_eq_right (show (1:Fin 2) ≠ 0 by decide)]
    change (if y then 0 else (if i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧ i ∈ K then ρ i else 0) *
         (b0 * χ i s)) = _ ∧
      (if y then (if i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧ i ∈ K then ρ i else 0) *
         (w0 * χ i (-s)) else 0) = _
    simp only [hm,true_and]
  have hpos (i : Fin G.modes) (hi : i ∈ K) :
      Tendsto (fun V => (E V (blackVector 0)) (i.castLE (by omega))) atTop
        (𝓝 (r * (ρ i * (b0 * χ i s)))) ∧
      Tendsto (fun V => (E V (whiteVector 0)) ⟨G.modes+i.val,by omega⟩) atTop
        (𝓝 (r⁻¹ * (ρ i * (w0 * χ i (-s))))) := by
    obtain ⟨hB,hW⟩ := cutoffZeroEmittedConvolution_tendsto G S O hO D
      hF hscale hboundary hsep hprofile hM gc i s hi
    have hfN : r*b0 = a*N⁻¹ := hb0
    have hwN : r⁻¹*w0 = a⁻¹ := hw0
    constructor
    · have he : r * (ρ i * (b0 * χ i s)) = (N⁻¹*a) * (ρ i * χ i s) := by
        calc
          _ = (r*b0) * (ρ i * χ i s) := by ring
          _ = _ := by rw [hfN,mul_comm a N⁻¹]
      rw [he]
      refine (hB.const_mul (N⁻¹*a)).congr' (Eventually.of_forall fun V => ?_)
      obtain ⟨h, _⟩ := physicalT3_nativeUVSectionLiftedColumns_eq G P O hM 0 V (ix V)
        (fun (_ : Fin 1) y => a * D.externalKernel S.member (s-y.val))
        (fun (_ : Fin 1) y => a⁻¹ * D.externalKernel S.member (y.val-s)) 0 i
      change _ = (E V (blackVector 0)) (i.castLE (by omega))
      rw [show (E V (blackVector 0)) (i.castLE (by omega)) = _ from h, hN]
      simp only [Finset.mul_sum,mul_assoc,Function.comp_apply,P]
    · have he : r⁻¹ * (ρ i * (w0 * χ i (-s))) = a⁻¹ * (ρ i * χ i (-s)) := by
        calc
          _ = (r⁻¹*w0) * (ρ i * χ i (-s)) := by ring
          _ = _ := by rw [hwN]
      rw [he]
      refine (hW.const_mul a⁻¹).congr' (Eventually.of_forall fun V => ?_)
      obtain ⟨_, h⟩ := physicalT3_nativeUVSectionLiftedColumns_eq G P O hM 0 V (ix V)
        (fun (_ : Fin 1) y => a * D.externalKernel S.member (s-y.val))
        (fun (_ : Fin 1) y => a⁻¹ * D.externalKernel S.member (y.val-s)) 0 i
      change _ = (E V (whiteVector 0)) ⟨G.modes+i.val,by omega⟩
      rw [show (E V (whiteVector 0)) ⟨G.modes+i.val,by omega⟩ = _ from h]
      simp only [Finset.mul_sum,mul_assoc,Function.comp_apply,P]
  change Tendsto (fun V => (G.projection A 0) (E V (if y then whiteVector 0 else blackVector 0)))
    atTop (𝓝 ((if y then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 0 x))
  apply tendsto_siteWaves_of_components
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,(hbare i).1]
    by_cases hy : y = true
    · simp only [hy,ite_true,mul_zero]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun V => (hproj V i).2.2.2.symm)
    · have hy' : y = false := Bool.eq_false_of_not_eq_true hy
      simp only [hy',Bool.false_eq_true,ite_false]
      by_cases hi : i ∈ K
      · simpa only [ite_eq_left hi] using (hpos i hi).1.congr'
          (Eventually.of_forall fun V => by rw [(hproj V i).1,ite_eq_left hi])
      · simp only [ite_eq_right hi,zero_mul,mul_zero]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun V => by
          simpa only [ite_eq_right hi] using (hproj V i).1.symm)
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,(hbare i).2]
    by_cases hy : y = true
    · simp only [hy,ite_true]
      by_cases hi : i ∈ K
      · simpa only [ite_eq_left hi] using (hpos i hi).2.congr'
          (Eventually.of_forall fun V => by rw [(hproj V i).2.1,ite_eq_left hi])
      · simp only [ite_eq_right hi,zero_mul,mul_zero]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun V => by
          simpa only [ite_eq_right hi] using (hproj V i).2.1.symm)
    · have hy' : y = false := Bool.eq_false_of_not_eq_true hy
      simp only [hy',Bool.false_eq_true,ite_false,mul_zero]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun V => (hproj V i).2.2.1.symm)

/-- The absorbed maps on the windows share the same section inverse as
the one-site map. Each physical column therefore has the bare wave
limit with its original reciprocal colour units. -/
theorem physicalT3_nativeUVPlanarEmittedColumn_tendsto_of_memberReserves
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
    {M κ σ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ σ Ci Cg)
    (n : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (n V) ≃ JetLeg × V)
    {d : ℕ} (sites : Fin d → HexCoord) (j : Fin d) (colour : Bool) :
    let P := sourceFastSetup S.family S.member
    let A := physicalNativeShellChart (movingNativeChart O)
    let s (i : Fin d) := torusFirstStepModeCoordinates (sites i)
    let a : ℂ := Real.sqrt C.scale
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let g := torusFirstStepModeGauge G.twist
    let r := a*N⁻¹ / (-(f⁻¹*g))
    let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
      (fun i y => a * D.externalKernel S.member (s i-y.val))
    let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
      (fun i y => a⁻¹ * D.externalKernel S.member (y.val-s i))
    let L V := firstStepGaussianLinearGeneratorMap (b V) (w V)
    let J V := vacuumPlanarSpatial_windowCompensator P V (ix V)
    let H V := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
    let U V := 1 + (J V).transpose * H V
    let B V := 1 + H V * (J V).transpose
    let R V := firstStepGaussianLinearGeneratorMap
      ((B V)⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
      ((U V).transpose⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
    let emit V := (G.projection A 0).comp (vacuumPlanarSpatial_gridEmit G O V (ix V))
    Tendsto (fun V : Finset Pt =>
      ((emit V).comp ((R V).comp (L V)))
        (if colour then whiteVector j else blackVector j))
      atTop (𝓝 ((if colour then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 0 (sites j,colour))) := by
  intro P A s a N f g r b w L J H U B R emit
  let x : HexVertex := (sites j,colour)
  have h := physicalT3_nativeUVPlanarEmittedSiteWave_tendsto_of_memberReserves G S O hO D
    hF hscale hboundary hsep hprofile hM gc n ix x
  let b₁ V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
    (fun (_ : Fin 1) y => a * D.externalKernel S.member (s j-y.val))
  let w₁ V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
    (fun (_ : Fin 1) y => a⁻¹ * D.externalKernel S.member (y.val-s j))
  let L₁ V := firstStepGaussianLinearGeneratorMap (b₁ V) (w₁ V)
  change Tendsto (fun V : Finset Pt => ((emit V).comp ((R V).comp (L₁ V)))
    (if colour then whiteVector (0 : Fin 1) else blackVector (0 : Fin 1))) atTop
    (𝓝 ((if colour then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 0 x)) at h
  refine h.congr' (Eventually.of_forall (fun V => ?_))
  simp only [LinearMap.comp_apply]
  apply congrArg (fun y => emit V (R V y))
  cases colour
  · simp only [Bool.false_eq_true, ite_false, L₁, L, firstStepGaussianLinearGeneratorMap_black]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  · simp only [ite_true, L₁, L, firstStepGaussianLinearGeneratorMap_white]
    exact Finset.sum_congr rfl (fun _ _ => rfl)

end TiltedIsing.Impl.RG.Packet3
