-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowRatioLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine

/-! # Absorb the actual cutoff-one spatial section before taking its field readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Matrix

/-- At each fixed spatial section, the actual outer lift, correction,
and cutoff-one native projection give the original site moment with
the absorbed site matrix and the full emitted substitution. The
finite determinant is nonzero by the supplied member's inverse reserve. -/
theorem vacuumPlanarSpatial_cutoffOneProjectedFieldMoment_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {n m : ℕ} (s : Fin n → Pt) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (X : Algebra n) :
    let P := sourceFastSetup S.family S.member
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => D.covariance.kernel S.member (s u-s v)
    let b := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u x => (Real.sqrt C.scale : ℂ) * D.externalKernel S.member (s u-x.val))
    let w := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u x => (Real.sqrt C.scale : ℂ)⁻¹ * D.externalKernel S.member (x.val-s u))
    let L := firstStepGaussianLinearGeneratorMap b w
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let g := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let h := vacuumPlanarSpatial_nativeSectionMatrix O V ix
    let A := physicalNativeShellChart (movingNativeChart O)
    let emit := (G.projection A 1).comp (vacuumPlanarSpatial_gridEmit G O V ix)
    let C₁ := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V ix
    let U := 1 + J.transpose * C₁
    let B := 1 + C₁ * J.transpose
    let K := C₁ * U⁻¹
    let R := firstStepGaussianLinearGeneratorMap (B⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (U.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let Q := J - J * K.transpose * J
    let site := fast + Matrix.of (fun u v => ∑ i, ∑ j, b u i * K i j * w v j)
    U.det ≠ 0 ∧
      finiteVolumeShellMoment h LinearMap.id emit
        (finiteVolumeShellMoment g LinearMap.id LinearMap.id
          (finiteVolumeShellMoment fast LinearMap.id L X * bilinearExp m J)) =
        U.det • (ExteriorAlgebra.map emit (bilinearExp m Q) *
          finiteVolumeShellMoment site LinearMap.id ((emit.comp R).comp L) X) := by
  intro P fast b w L J g h A emit C₁ U B K R Q site
  have hDet : U.det ≠ 0 :=
    (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM 1
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 1) V ix).1
  have hC : C₁ = g + h := vacuumPlanarSpatial_sectionCutoffMatrix_one P O hM V ix
  have hDet' : (1 + J.transpose * (g+h)).det ≠ 0 := by
    rw [← hC]
    exact hDet
  refine ⟨hDet,?_⟩
  have he := vacuumPlanarSpatial_compensatedFieldMoment_eq_pulledBack fast g h J b w emit X hDet'
  simpa only [← hC] using he

/-- Restrict the full mixed-jet outgoing inverse to the black
zero-jet sites, and retain the full white correction. Both formulas
use the same reduced denominator indexed by site and flavour. -/
theorem vacuumPlanarSpatial_sectionFieldInverse_eq_reduced
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (C : Matrix (Fin m) (Fin m) ℂ)
    (black white : Fin m → ℂ) :
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let w (x : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2,a),x.1)
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let L : Matrix (V × Fin 2) (Fin m) ℂ := fun x u => if u = b x then 1 else 0
    let R : Matrix (Fin m) (V × Fin 2) ℂ := fun u x => ∑ a : Option (Fin 2),
      if u = w x (a.elim JetMultiIndex.zero JetMultiIndex.unit) then
        lastMode_compensatingJetCoefficient P x.2 a else 0
    let D := 1 + (L*C)*R
    (1 + J.transpose*C).det ≠ 0 →
    D.det ≠ 0 ∧
      L *ᵥ ((1 + C*J.transpose)⁻¹ *ᵥ black) = D⁻¹ *ᵥ (L *ᵥ black) ∧
      (1 + (J.transpose*C).transpose)⁻¹ *ᵥ white =
        white - (L*C).transpose *ᵥ (D.transpose⁻¹ *ᵥ (R.transpose *ᵥ white)) := by
  classical
  intro b w J L R D hA
  have hJ : J.transpose = R * L := by
    ext u v
    rw [Matrix.transpose_apply]
    change (vacuumPlanarSpatial_windowCompensator P V ix) v u = ∑ x, R u x * L x v
    simp only [vacuumPlanarSpatial_windowCompensator,Matrix.sum_apply,R,L,Finset.sum_mul]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    exact vacuumPlanarSpatial_single_eq_insert_select (b (x,f))
      (w (x,f) (a.elim JetMultiIndex.zero JetMultiIndex.unit)) u v
      (lastMode_compensatingJetCoefficient P f a)
  have hD : D.det ≠ 0 := by
    change (1 + (L*C)*R).det ≠ 0
    rw [Matrix.det_one_add_mul_comm (L*C) R, ← Matrix.mul_assoc, ← hJ]
    exact hA
  have hd : (1 + L * (C * R)).det ≠ 0 := by rwa [← Matrix.mul_assoc]
  refine ⟨hD,?_,?_⟩
  · rw [hJ, ← Matrix.mul_assoc]
    simpa only [D,Matrix.mul_assoc] using vacuumPlanarSpatial_inverseWave_select (C*R) L black hd
  · rw [hJ]
    exact (vacuumPlanarSpatial_jetOutgoing_mulVec_of_reducedDenominator L R C black white hD).2

/-- The site-and-flavour denominator of the emitted maps has the
same individual flavour blocks as the vacuum inverse. This
identification holds before any wave is passed through the blocks. -/
theorem vacuumPlanarSpatial_cutoffOneFieldReduced_eq_blocks
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves P O M)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V ix
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let w (x : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2,a),x.1)
    let L : Matrix (V × Fin 2) (Fin m) ℂ := fun x u => if u = b x then 1 else 0
    let R : Matrix (Fin m) (V × Fin 2) ℂ := fun u x => ∑ a : Option (Fin 2),
      if u = w x (a.elim JetMultiIndex.zero JetMultiIndex.unit) then
        lastMode_compensatingJetCoefficient P x.2 a else 0
    let f (a : Fin 2) (x : Pt) := shellInverseFourierInterpolation
      (fun q => vacuumPlanarSectionDiagonal O 1 a q * vacuumPlanarSectionJet P a q)
      (rgIntegerDisplacement x)
    let block (a : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y => f a (x.val-y.val))
    let D := 1 + (L*C)*R
    D = Matrix.blockDiagonal block ∧ D⁻¹ = Matrix.blockDiagonal (fun a => (block a)⁻¹) := by
  classical
  intro C b w L R f block D
  let G := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 1)
  have hL (x : V × Fin 2) (u : Fin m) : (L*C) x u = C (b x) u := by
    change (∑ i, L x i * C i u) = _
    simp [L,ite_mul]
  have hR (x y : V × Fin 2) :
      ((L*C)*R) x y = ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P y.2 a *
        C (b x) (w y (a.elim JetMultiIndex.zero JetMultiIndex.unit)) := by
    change (∑ i, (L*C) x i * R i y) = _
    simp only [R,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hL]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  have hb (u : Fin 2) : infraredLabelFlavor (jetBlackLabel u) = u := by fin_cases u <;> decide
  have hw (u : Fin 2) : infraredLabelFlavor (jetWhiteLabel u) = u := by fin_cases u <;> decide
  have hCol (x y : V) (u v : Fin 2) (a : JetMultiIndex) (h : u ≠ v) :
      C (b (x,u)) (w (y,v) a) = 0 := by
    simp only [C,b,w,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply,
      sourceRGShellPairing,jetKernelOneStepShellPairingData,jetKernelOneStepShellPairing,
      hb,hw,h,and_false,ite_false]
  have hSame (x y : V) (u : Fin 2) :
      ((L*C)*R) (x,u) (y,u) = f u (x.val-y.val) := by
    rw [hR]
    simp only [C,b,w,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply]
    have htrans (a : JetMultiIndex) :
        G.value ((jetBlackLabel u,JetMultiIndex.zero),x.val) ((jetWhiteLabel u,a),y.val) =
          G.value ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val) ((jetWhiteLabel u,a),0) := by
      simpa only [sub_add_cancel,zero_add] using
        G.translate y.val ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val) ((jetWhiteLabel u,a),0)
    change (∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P u a *
      G.value ((jetBlackLabel u,JetMultiIndex.zero),x.val)
        ((jetWhiteLabel u,a.elim JetMultiIndex.zero JetMultiIndex.unit),y.val)) = _
    simp_rw [htrans]
    exact vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O 1)
      P u (x.val-y.val) (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 1 u)
  have hD : D = Matrix.blockDiagonal block := by
    ext ⟨x,u⟩ ⟨y,v⟩
    change ((1 : Matrix (V × Fin 2) (V × Fin 2) ℂ) + (L*C)*R) (x,u) (y,v) = _
    rw [Matrix.add_apply, Matrix.blockDiagonal_apply]
    by_cases h : u = v
    · subst v
      simp [hSame,block,Matrix.one_apply,Matrix.of_apply]
    · have hxy : (x,u) ≠ (y,v) := fun e => h (congrArg Prod.snd e)
      rw [hR]
      simp [Matrix.one_apply,hxy,hCol x y u v _ h,h]
  have hn (a : Fin 2) : (block a).det ≠ 0 := ((hM 1 a).2.2.2.2.2.2 V).1
  refine ⟨hD,?_⟩
  rw [hD]
  exact vacuumPlanarSpatial_blockDiagonal_inv block hn

end TiltedIsing.Impl.RG.Packet3

