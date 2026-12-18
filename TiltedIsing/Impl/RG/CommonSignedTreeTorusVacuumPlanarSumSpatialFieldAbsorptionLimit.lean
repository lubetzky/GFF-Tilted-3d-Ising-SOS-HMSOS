-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldAbsorption
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMatrixAbsorption
import TiltedIsing.Impl.RG.TorusFirstTreesLocalCumulantContinuity
import Mathlib.Tactic

/-! # Field absorption at singular finite-section covariances -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

noncomputable local instance fieldAbsorptionRing (n : ℕ) :
    IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance fieldAbsorptionJointRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

noncomputable local instance fieldAbsorptionSMul (n : ℕ) :
    ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

noncomputable local instance fieldAbsorptionJointSMul (n d : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra n d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.jointAlgebra n d).norm_smul_le).continuousSMul

private theorem fieldGeneratorMap_continuousAt {X : Type*} [TopologicalSpace X]
    {n d : ℕ} (B W : X → Matrix (Fin n) (Fin d) ℂ) {x : X}
    (hB : ContinuousAt B x) (hW : ContinuousAt W x) (v : GeneratorSpace n) :
    ContinuousAt (fun t => firstStepGaussianLinearGeneratorMap (B t) (W t) v) x := by
  classical
  let b := Pi.basisFun ℂ (Fin (2*n))
  have he (t : X) :
      firstStepGaussianLinearGeneratorMap (B t) (W t) v =
      ∑ i, b.repr v i •
        (if h : i.val < n then ∑ j, B t ⟨i.val,h⟩ j • blackVector j
        else ∑ j, W t ⟨i.val-n, by omega⟩ j • whiteVector j) := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum,map_smul,b,firstStepGaussianLinearGeneratorMap, Module.Basis.constr_basis]
  simp only [he]
  apply tendsto_finsetSum
  intro i _
  by_cases hi : i.val < n
  · simp only [dite_eq_left hi]
    have h : ContinuousAt (fun t => ∑ j, B t ⟨i.val,hi⟩ j • blackVector j) x := by
      apply tendsto_finsetSum
      intro j _
      exact ((continuous_apply_apply _ _).continuousAt.comp hB).smul continuousAt_const
    exact h.const_smul (b.repr v i)
  · simp only [dite_eq_right hi]
    have h : ContinuousAt (fun t => ∑ j, W t ⟨i.val-n,by omega⟩ j • whiteVector j) x := by
      apply tendsto_finsetSum
      intro j _
      exact ((continuous_apply_apply _ _).continuousAt.comp hW).smul continuousAt_const
    exact h.const_smul (b.repr v i)

private theorem fieldExteriorMap_continuousAt {X : Type*} [TopologicalSpace X] {n : ℕ}
    (R : X → GeneratorSpace n →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace n))
    (Z : Algebra n) {x : X} (hR : ∀ v, ContinuousAt (fun t => R t v) x) :
    ContinuousAt (fun t => ExteriorAlgebra.map (R t) Z) x := by
  induction Z using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact continuousAt_const
  | ι v =>
    let J : GeneratorSpace n × GeneratorSpace n →ₗ[ℂ] GaussianExternalAlgebra n n :=
      ExteriorAlgebra.ι ℂ
    simp only [ExteriorAlgebra.map_apply_ι]
    exact J.continuous_of_finiteDimensional.continuousAt.comp (hR v)
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul hb
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

private theorem fieldShellMoment_continuousAt {X : Type*} [TopologicalSpace X]
    {n : ℕ} (C : X → Matrix (Fin n) (Fin n) ℂ)
    (R : X → GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (Z : Algebra n) {x : X}
    (hC : ContinuousAt C x) (hR : ∀ v, ContinuousAt (fun t => R t v) x) :
    ContinuousAt (fun t => finiteVolumeShellMoment (C t) LinearMap.id (R t) Z) x := by
  let P (t : X) := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod (R t)
  have hP (v : GeneratorSpace n) : ContinuousAt (fun t => P t v) x := by
    have hc : ContinuousAt (fun _ : X => v) x := continuousAt_const
    exact hc.prodMk (hR v)
  have hZ := fieldExteriorMap_continuousAt P Z hP
  let L (u : Matrix (Fin n) (Fin n) ℂ × GaussianExternalAlgebra n n) :=
    externalCovarianceFunctional u.1 u.2
  have hL : Continuous L :=
    torusFirstTrees_continuous_externalCovarianceFunctional (n := n) (d := n)
  let E (t : X) := (C t, ExteriorAlgebra.map (P t) Z)
  have hE : ContinuousAt E x := hC.prodMk hZ
  have hLE : ContinuousAt (L ∘ E) x := hL.continuousAt.comp hE
  exact hLE

private theorem fieldBilinearExp_continuous (n : ℕ) :
    Continuous (fun J : Matrix (Fin n) (Fin n) ℂ => bilinearExp n J) := by
  simp only [bilinearExp,finiteExp]
  have hForm : Continuous (fun J : Matrix (Fin n) (Fin n) ℂ => bilinearForm n J) := by
    unfold bilinearForm
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    have hEntry : Continuous (fun J : Matrix (Fin n) (Fin n) ℂ => J i j) :=
      continuous_apply_apply i j
    have hPair : Continuous (fun _ : Matrix (Fin n) (Fin n) ℂ => pair i j) :=
      continuous_const
    exact hEntry.smul hPair
  apply continuous_finsetSum
  intro k _
  have hk : Continuous (fun J : Matrix (Fin n) (Fin n) ℂ => bilinearForm n J ^ k) :=
    hForm.pow k
  have hc : Continuous (fun _ : Matrix (Fin n) (Fin n) ℂ => (k.factorial : ℂ)⁻¹) :=
    continuous_const
  exact hc.smul hk

/-- Absorb a finite compensating quadratic when its denominator is
invertible, including on singular shell covariances. Each emitted
black or white leg carries its own full inverse matrix. -/
theorem vacuumPlanarSpatial_absorbField_of_denominator
    {n : ℕ} (C J : Matrix (Fin n) (Fin n) ℂ) (Z : Algebra n)
    (hA : (1 + J.transpose * C).det ≠ 0) :
    let A := 1 + J.transpose * C
    let B := 1 + C * J.transpose
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap (B⁻¹ : Matrix (Fin n) (Fin n) ℂ)
      (A.transpose⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    let Q := J - J * K.transpose * J
    finiteVolumeShellMoment C LinearMap.id LinearMap.id (Z * bilinearExp n J) =
      A.det • (bilinearExp n Q * finiteVolumeShellMoment K LinearMap.id R Z) := by
  intro A B K R Q
  let C' (t : ℂ) := Matrix.scalar (Fin n) t + C
  let A' (t : ℂ) := 1 + J.transpose * C' t
  let B' (t : ℂ) := 1 + C' t * J.transpose
  let K' (t : ℂ) := C' t * (A' t)⁻¹
  let R' (t : ℂ) := firstStepGaussianLinearGeneratorMap ((B' t)⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    ((A' t).transpose⁻¹ : Matrix (Fin n) (Fin n) ℂ)
  let Q' (t : ℂ) := J - J * (K' t).transpose * J
  have hC'0 : C' 0 = C := by simp [C']
  have hA'0 : A' 0 = A := by simp only [A',A,hC'0]
  have hB'0 : B' 0 = B := by simp only [B',B,hC'0]
  have hA0 : (A' 0).det ≠ 0 := hA'0 ▸ hA
  have hAt0 : (A' 0).transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hBt0 : (B' 0).det ≠ 0 := by
    rw [show (B' 0).det = (A' 0).det from Matrix.det_one_add_mul_comm _ _]
    exact hA0
  have hC' : Continuous C' := by
    unfold C'
    apply Continuous.add _ continuous_const
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst j
      have he : (fun t : ℂ => Matrix.scalar (Fin n) t i i) = id := by
        funext t
        exact Matrix.diagonal_apply_eq _ _
      rw [he]
      exact continuous_id
    · simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h] using
        (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
  have hAc : Continuous A' := by unfold A'; fun_prop
  have hBc : Continuous B' := by unfold B'; fun_prop
  have hAd : Continuous (fun t => (A' t).det) := by fun_prop
  have hAt : Continuous (fun t => (A' t).transpose) :=
    continuous_matrix (fun i j => (continuous_apply_apply j i).comp hAc)
  have hiA : ContinuousAt (fun t => (A' t)⁻¹) 0 :=
    (vacuumPlanarMatrix_inverse_continuousAt hA0).comp hAc.continuousAt
  have hiB : ContinuousAt (fun t => (B' t)⁻¹) 0 :=
    (vacuumPlanarMatrix_inverse_continuousAt hBt0).comp hBc.continuousAt
  have hiAt : ContinuousAt (fun t => (A' t).transpose⁻¹) 0 := by
    have hInv : ContinuousAt (fun K : Matrix (Fin n) (Fin n) ℂ => K⁻¹) ((A' 0).transpose) :=
      vacuumPlanarMatrix_inverse_continuousAt hAt0
    exact hInv.comp (x := (0 : ℂ)) hAt.continuousAt
  have hK' : ContinuousAt K' 0 := hC'.continuousAt.mul hiA
  have hKt : ContinuousAt (fun t => (K' t).transpose) 0 :=
    (continuous_matrix (fun i j => continuous_apply_apply j i)).continuousAt.comp hK'
  have hQ' : ContinuousAt Q' 0 := continuousAt_const.sub
    ((continuousAt_const.mul hKt).mul continuousAt_const)
  let P := (-C).charpoly
  have hP : P ≠ 0 := (Matrix.charpoly_monic (-C)).ne_zero
  let bad : Set ℂ := {t | P.IsRoot t} \ {0}
  have hbad : IsClosed bad := ((Polynomial.finite_setOfPred_isRoot hP).subset
    (Set.sdiff_subset : bad ⊆ {t | P.IsRoot t})).isClosed
  have havoid : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∉ bad :=
    mem_nhdsWithin_of_mem_nhds (hbad.isOpen_compl.mem_nhds (by simp [bad]))
  have hDet : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (C' t).det ≠ 0 := by
    filter_upwards [havoid, self_mem_nhdsWithin (s := {0}ᶜ)] with t ht htn
    intro h
    apply ht
    refine ⟨?_, htn⟩
    change (-C).charpoly.eval t = 0
    rw [Matrix.eval_charpoly, sub_neg_eq_add]
    exact h
  have hDa : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (A' t).det ≠ 0 :=
    (hAd.continuousAt.eventually_ne hA0).filter_mono nhdsWithin_le_nhds
  let left t := finiteVolumeShellMoment (C' t) LinearMap.id LinearMap.id (Z * bilinearExp n J)
  let right t := (A' t).det •
    (bilinearExp n (Q' t) * finiteVolumeShellMoment (K' t) LinearMap.id (R' t) Z)
  have he : left =ᶠ[𝓝[≠] 0] right := by
    filter_upwards [hDet, hDa] with t hc ha
    exact vacuumPlanarSpatial_absorbField_of_det_ne_zero (C' t) J Z hc ha
  have hl : ContinuousAt left 0 :=
    fieldShellMoment_continuousAt C' (fun _ => LinearMap.id) _ hC'.continuousAt (fun _ => continuousAt_const)
  have hr₁ : ContinuousAt (fun t => finiteVolumeShellMoment (K' t) LinearMap.id (R' t) Z) 0 :=
    fieldShellMoment_continuousAt K' R' Z hK' (fieldGeneratorMap_continuousAt _ _ hiB hiAt)
  have hr : ContinuousAt right 0 :=
    hAd.continuousAt.smul (((fieldBilinearExp_continuous n).continuousAt.comp hQ').mul hr₁)
  have h := tendsto_nhds_unique hl.continuousWithinAt (hr.continuousWithinAt.congr' he.symm)
  simpa only [left,right,Q',K',R',hA'0,hB'0,hC'0] using h

end TiltedIsing.Impl.RG.Packet3

