-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldLiftedColumn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldReducedWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
import Mathlib.Tactic

/-! # The outgoing site waves at the native cutoff-one projection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology Matrix

private theorem gridBlackVector_at {n : ℕ} (i j : Fin n) :
    blackVector j (i.castLE (by omega)) = if j = i then 1 else 0 := by
  simp [blackVector,Pi.single_apply,Fin.ext_iff,eq_comm]

private theorem gridWhiteVector_at {n : ℕ} (i j : Fin n) :
    whiteVector j ⟨n+i.val,by omega⟩ = if j = i then 1 else 0 := by
  simp [whiteVector,Pi.single_apply,Fin.ext_iff,eq_comm]

private theorem gridBlackVector_other {n : ℕ} (i j : Fin n) :
    blackVector j ⟨n+i.val,by omega⟩ = 0 := by
  simp [blackVector,Pi.single_apply,Fin.ext_iff,show n+i.val ≠ j.val by omega]

private theorem gridWhiteVector_other {n : ℕ} (i j : Fin n) :
    whiteVector j (i.castLE (by omega)) = 0 := by
  simp [whiteVector,Pi.single_apply,Fin.ext_iff,show i.val ≠ n+j.val by omega]

private theorem fieldProjectedColumn {n d : ℕ}
    (B W : Fin n → Fin d → ℂ) (K : Finset (Fin d)) (u : Fin n) (i : Fin d) :
    let E := firstStepGaussianLinearGeneratorMap B W
    let P := finiteVolumeActiveModeProjection K
    (P (E (blackVector u))) (i.castLE (by omega)) =
      (if i ∈ K then (E (blackVector u)) (i.castLE (by omega)) else 0) ∧
    (P (E (whiteVector u))) (⟨d+i.val,by omega⟩) =
      (if i ∈ K then (E (whiteVector u)) ⟨d+i.val,by omega⟩ else 0) ∧
    (P (E (blackVector u))) ⟨d+i.val,by omega⟩ = 0 ∧
    (P (E (whiteVector u))) (i.castLE (by omega)) = 0 := by
  classical
  intro E P
  have hB := firstStepGaussianLinearGeneratorMap_black B W u
  have hW := firstStepGaussianLinearGeneratorMap_white B W u
  constructor
  · simp only [E,P,hB,map_sum,map_smul,
      finiteVolumeActiveModeProjection_black,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp only [ite_apply,Pi.zero_apply,gridBlackVector_at,mul_ite,mul_one,mul_zero]
    by_cases hi : i ∈ K
    · simp [hi,Finset.sum_ite_eq']
    · simp [hi,Finset.sum_ite_eq']
  constructor
  · simp only [E,P,hW,map_sum,map_smul,
      finiteVolumeActiveModeProjection_white,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp only [ite_apply,Pi.zero_apply,gridWhiteVector_at,mul_ite,mul_one,mul_zero]
    by_cases hi : i ∈ K
    · simp [hi,Finset.sum_ite_eq']
    · simp [hi,Finset.sum_ite_eq']
  constructor
  · simp [E,P,hB,map_sum,map_smul,ite_apply,gridBlackVector_other]
  · simp [E,P,hW,map_sum,map_smul,ite_apply,gridWhiteVector_other]

private theorem tendsto_siteWaves_of_components {d : ℕ} {α : Type*} {F : Filter α}
    {u : α → GeneratorSpace d} {v : GeneratorSpace d}
    (hB : ∀ i : Fin d, Tendsto (fun x => u x (i.castLE (by omega))) F
      (𝓝 (v (i.castLE (by omega)))))
    (hW : ∀ i : Fin d, Tendsto (fun x => u x ⟨d+i.val,by omega⟩) F
      (𝓝 (v ⟨d+i.val,by omega⟩))) : Tendsto u F (𝓝 v) := by
  apply tendsto_pi_nhds.2
  intro i
  by_cases h : i.val < d
  · let j : Fin d := ⟨i.val,h⟩
    have e : j.castLE (by omega : d ≤ 2*d) = i := Fin.ext rfl
    simpa only [e] using hB j
  · let j : Fin d := ⟨i.val-d,by omega⟩
    have e : (⟨d+j.val,by omega⟩ : Fin (2*d)) = i := Fin.ext (by dsimp [j]; omega)
    simpa only [e] using hW j

/-- The full emitted map on an original site tends to the retained
cutoff-one bare plane wave, with reciprocal scalar units on the two
colours. All mode masks and the inverse jet factor are retained. -/
theorem vacuumPlanarSpatial_cutoffOneEmittedSiteWave_tendsto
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
    {M κ Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (hShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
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
    let H V := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V (ix V)
    let U V := 1 + (J V).transpose * H V
    let B V := 1 + H V * (J V).transpose
    let R V := firstStepGaussianLinearGeneratorMap
      ((B V)⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
      ((U V).transpose⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
    let emit V := (G.projection A 1).comp (vacuumPlanarSpatial_gridEmit G O V (ix V))
    Tendsto (fun V : Finset Pt =>
      ((emit V).comp ((R V).comp (L V)))
        (if x.2 then whiteVector (0 : Fin 1) else blackVector (0 : Fin 1)))
      atTop (𝓝 ((if x.2 then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 1 x)) := by
  classical
  intro P A s a N f g r b w L J H U B R emit
  let y := x.2
  let E (V : Finset Pt) := (vacuumPlanarSpatial_gridEmit G O V (ix V)).comp ((R V).comp (L V))
  let Γ := torusFirstStepModePeriodLattice T
  let q (O' : AdaptedInfraredCutoffData) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O') ∘ G.grid
  let K := coefficientRgRetainedCutoffModes A 1 (q A)
  let χ (i : Fin G.modes) (s : Pt) := Complex.exp (Complex.I *
    (momentumPairing (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) (rgIntegerDisplacement s) : ℂ))
  let ρ (i : Fin G.modes) := (physicalTorusUVJetFactor G S O 1 i)⁻¹
  let b0 := -(f⁻¹*g)
  let w0 := -(f*N⁻¹*g⁻¹)
  have ⟨_,hb0,hw0⟩ := vacuumPlanarSpatial_originalFieldColourNormalization T G.twist C.scale C.scale_pos
  have hN : (Fintype.card (Pt ⧸ Γ) : ℂ) = N := by
    exact congrArg (fun z : ℕ => (z : ℂ))
      (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hproj (V : Finset Pt) (i : Fin G.modes) :
      ((G.projection A 1) (E V (blackVector 0))) (i.castLE (by omega)) =
        (if i ∈ K then (E V (blackVector 0)) (i.castLE (by omega)) else 0) ∧
      ((G.projection A 1) (E V (whiteVector 0))) ⟨G.modes+i.val,by omega⟩ =
        (if i ∈ K then (E V (whiteVector 0)) ⟨G.modes+i.val,by omega⟩ else 0) ∧
      ((G.projection A 1) (E V (blackVector 0))) ⟨G.modes+i.val,by omega⟩ = 0 ∧
      ((G.projection A 1) (E V (whiteVector 0))) (i.castLE (by omega)) = 0 := by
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
      physicalFieldBarePlanarRetainedWave G S O 1 x (i.castLE (by omega)) =
        (if y then 0 else (if i ∈ K then ρ i else 0) * (b0 * χ i s)) ∧
      physicalFieldBarePlanarRetainedWave G S O 1 x ⟨G.modes+i.val,by omega⟩ =
        (if y then (if i ∈ K then ρ i else 0) * (w0 * χ i (-s)) else 0) := by
    have hm : (i ∈ coefficientRgRetainedCutoffModes O 0 (q O) ∧ i ∈ K) ↔ i ∈ K :=
      ⟨And.right, fun h => ⟨vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 1 h,h⟩⟩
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
    obtain ⟨hB,hW⟩ := vacuumPlanarSpatial_cutoffOneEmittedConvolution_tendsto G S O hO D
      hF hscale hboundary hsep hprofile hM hShell i s hi
    have hfN : r*b0 = a*N⁻¹ := hb0
    have hwN : r⁻¹*w0 = a⁻¹ := hw0
    constructor
    · have he : r * (ρ i * (b0 * χ i s)) = (N⁻¹*a) * (ρ i * χ i s) := by
        calc
          _ = (r*b0) * (ρ i * χ i s) := by ring
          _ = _ := by rw [hfN,mul_comm a N⁻¹]
      rw [he]
      refine (hB.const_mul (N⁻¹*a)).congr' (Eventually.of_forall fun V => ?_)
      obtain ⟨h, _⟩ := vacuumPlanarSpatial_cutoffOneLiftedColumns_eq G P O hM V (ix V)
        (fun (_ : Fin 1) y => a * D.externalKernel S.member (s-y.val))
        (fun (_ : Fin 1) y => a⁻¹ * D.externalKernel S.member (y.val-s)) 0 i
      change _ = (E V (blackVector 0)) (i.castLE (by omega))
      rw [show (E V (blackVector 0)) (i.castLE (by omega)) = _ from h, hN]
      simp only [Finset.mul_sum,mul_assoc,Function.comp_apply,P] <;> rfl
    · have he : r⁻¹ * (ρ i * (w0 * χ i (-s))) = a⁻¹ * (ρ i * χ i (-s)) := by
        calc
          _ = (r⁻¹*w0) * (ρ i * χ i (-s)) := by ring
          _ = _ := by rw [hwN]
      rw [he]
      refine (hW.const_mul a⁻¹).congr' (Eventually.of_forall fun V => ?_)
      obtain ⟨_, h⟩ := vacuumPlanarSpatial_cutoffOneLiftedColumns_eq G P O hM V (ix V)
        (fun (_ : Fin 1) y => a * D.externalKernel S.member (s-y.val))
        (fun (_ : Fin 1) y => a⁻¹ * D.externalKernel S.member (y.val-s)) 0 i
      change _ = (E V (whiteVector 0)) ⟨G.modes+i.val,by omega⟩
      rw [show (E V (whiteVector 0)) ⟨G.modes+i.val,by omega⟩ = _ from h]
      simp only [Finset.mul_sum,mul_assoc,Function.comp_apply,P] <;> rfl
  change Tendsto (fun V => (G.projection A 1) (E V (if y then whiteVector 0 else blackVector 0)))
    atTop (𝓝 ((if y then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 1 x))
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

end TiltedIsing.Impl.RG.Packet3

