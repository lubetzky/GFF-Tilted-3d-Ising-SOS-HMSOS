-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumAllFast
public import TiltedIsing.Impl.Reference.C3WardShellVacuumCompensation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedBBF
import TiltedIsing.Impl.RG.FirstTreesUnbalancedChoices
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge

/-! # Signed tree expansion of an occupied C.3 scalar shell -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem wardVacuumFast_component (c L T : ℝ) (a : ℂ)
    (β : Bool × Bool) (x : ℝ × ℝ) :
    xiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β x)) = ∑ u,
      packet7C3RetainedPositionProbe c L T a β x (phiIdx u (!β.2)) •
        (if β.2 then blackVector u else whiteVector u) := by
  classical
  rw [← (irEquiv c L).sum_comp, packet7C3WardRetainedPositionProbe_allFast]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_smul]
  congr 1
  simp only [packet7C3RetainedPositionProbe, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro w _ hw
    have hne : phiIdx (irEquiv c L v) (!β.2) ≠ phiIdx (irEquiv c L w) (!β.2) :=
      fun h => hw ((irEquiv c L).injective (phiIdx_inj.mp h).1.symm)
    simp [hne]
  · simp

/-- Projecting a retained word to all fast fields amounts to a colour-linear
change on its original ordered occurrences. -/
private theorem wardVacuumCumulant_eq_pullback
    {n : ℕ} {f : Fin n → ℕ} (P : GMT20Parameters) (c L T : ℝ)
    (j : ℕ) (z a : ℂ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let σ := jetKernelOneStepInputEnum f
    let role := referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))
    let probe := fun k =>
      packet7C3RetainedPositionProbe c L T a (β (σ.symm k).1 (σ.symm k).2)
        (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C := Matrix.of fun b w => ∑ k,
      probe b (phiIdx k false) * packet7C3WardShellVacuumCovariance P c L j z k *
        probe w (phiIdx k true)
    let V (i : Fin n) := ExteriorAlgebra.ιMulti ℂ (f i)
      (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x i (.inl k)))
    ExteriorAlgebra.algebraMapInv (gaussianCovarianceJointCumulant
      (Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z))
      (fun i => splitAlg (substitute (V i)))) =
    ExteriorAlgebra.algebraMapInv (gaussianCovarianceJointCumulant (d := 0) C
      ((jetKernelOneStepInputFamily f).insertion
        (firstTreeRoleVectors role id id (fun _ => 0)))) := by
  intro σ role probe C V
  let B := fun b k => probe b (phiIdx k false)
  let W := fun w k => probe w (phiIdx k true)
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace 0 →ₗ[ℂ] GeneratorSpace 0)
  let F := firstTreeRoleVectors role id id (fun _ => (0 : GeneratorSpace 0))
  let D := Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z)
  have hC : Matrix.of (fun b w => ∑ u, ∑ v, B b u * D u v * W w v) = C := by
    ext b w
    simp only [Matrix.of_apply, D, Matrix.diagonal_apply, B, W, C]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [Ne.symm hik]
    · simp
  have hprobe (i : Fin n) (k : Fin (f i)) :
      G (F (σ ⟨i,k⟩)) = (xiGen (shiftGen (probe (σ ⟨i,k⟩))), 0) := by
    have hs : σ.symm (σ ⟨i,k⟩) = ⟨i,k⟩ := σ.symm_apply_apply _
    have hr : role (σ ⟨i,k⟩) =
        if (β i k).2 then FirstTreeFieldRole.fastBlack else .fastWhite := by
      simp only [role, referenceUV_torusPlacedRole]
      change (if (β (σ.symm (σ ⟨i,k⟩)).1 (σ.symm (σ ⟨i,k⟩)).2).2
        then FirstTreeFieldRole.fastBlack else .fastWhite) = _
      rw [hs]
    have hcomponent := wardVacuumFast_component c L T a
      (β (σ.symm (σ ⟨i,k⟩)).1 (σ.symm (σ ⟨i,k⟩)).2)
      (x (σ.symm (σ ⟨i,k⟩)).1 (.inl (σ.symm (σ ⟨i,k⟩)).2))
    change xiGen (shiftGen (probe (σ ⟨i,k⟩))) = ∑ u,
      probe (σ ⟨i,k⟩) (phiIdx u (!(β (σ.symm (σ ⟨i,k⟩)).1 (σ.symm (σ ⟨i,k⟩)).2).2)) •
        (if (β (σ.symm (σ ⟨i,k⟩)).1 (σ.symm (σ ⟨i,k⟩)).2).2 then blackVector u else whiteVector u)
      at hcomponent
    rw [hs] at hcomponent
    cases hβ : (β i k).2
    · simp only [F, G, hr, hβ, Bool.false_eq_true, ite_false, firstTreeRoleVectors,
        LinearMap.prodMap_apply, LinearMap.id_apply, firstStepGaussianLinearGeneratorMap_white, W]
      rw [hβ] at hcomponent
      simp only [Bool.not_false, Bool.false_eq_true, ite_false] at hcomponent
      rw [hcomponent]
      rfl
    · simp only [F, G, hr, hβ, ite_true, firstTreeRoleVectors,
        LinearMap.prodMap_apply, LinearMap.id_apply, firstStepGaussianLinearGeneratorMap_black, B]
      rw [hβ] at hcomponent
      simp only [Bool.not_true, ite_true] at hcomponent
      rw [hcomponent]
      rfl
  have hword (i : Fin n) :
      ExteriorAlgebra.map G ((jetKernelOneStepInputFamily f).insertion F i) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace (irDim c L)) (GeneratorSpace 0))
          (gmt20NativeUVBareColourMap _ (V i)) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.map_ofFn, ExteriorAlgebra.ιMulti_apply,
      V, gmt20NativeUVBareColourMap, map_list_prod, Function.comp_def,
      ExteriorAlgebra.map_apply_ι]
    congr 1
    apply congrArg List.ofFn
    funext k
    apply congrArg (ExteriorAlgebra.ι ℂ)
    rw [hprobe]
    simp only [probe, LinearMap.inl_apply, LinearMap.comp_apply]
    rw [σ.symm_apply_apply ⟨i,k⟩]
  rw [packet7C3WardVacuumCumulant_eq_allFast]
  simp_rw [← hword]
  rw [referenceUV_covarianceCumulant_linear, hC]

/-- The scalar of the occupied shell vanishes at a colour imbalance. In the
balanced case it is the signed BBF sum on the ordered black and white slots
with their actual contracted Fourier probes. -/
theorem packet7C3WardVacuumCumulant_eq_markedTree
    {n : ℕ} [Nonempty (Fin n)] {f : Fin n → ℕ}
    (P : GMT20Parameters) (c L T : ℝ) (j : ℕ) (z a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let σ := jetKernelOneStepInputEnum f
    let role := referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))
    let probe := fun k =>
      packet7C3RetainedPositionProbe c L T a (β (σ.symm k).1 (σ.symm k).2)
        (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C := Matrix.of fun b w => ∑ k,
      probe b (phiIdx k false) * packet7C3WardShellVacuumCovariance P c L j z k *
        probe w (phiIdx k true)
    let V (i : Fin n) := ExteriorAlgebra.ιMulti ℂ (f i)
      (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x i (.inl k)))
    ExteriorAlgebra.algebraMapInv (gaussianCovarianceJointCumulant
      (Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z))
      (fun i => splitAlg (substitute (V i)))) =
      if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
        let m := firstTreeRoleCount role .fastBlack
        let t := firstTreeRoleCount role .external
        let e := firstTreeBalancedRoleEnum role h
        gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e)
          (fun b : Fin m => e (Fin.castAdd t (Fin.castAdd m b)))
          (fun w : Fin m => e (Fin.castAdd t (Fin.natAdd m w)))
          (fun _ => (0 : GeneratorSpace 0)) C ∅
      else 0 := by
  classical
  intro σ role probe C V
  rw [wardVacuumCumulant_eq_pullback P c L T j z a β x]
  split_ifs with h
  · rw [firstTreeBalancedChoice_cumulant C (jetKernelOneStepInputFamily f) role h id id (fun _ => 0)]
    have he := firstTreeOccurrenceRelabel_even (jetKernelOneStepInputFamily f)
      (firstTreeBalancedRoleEnum role h)
      (fun i => by simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
        List.length_ofFn] using hf i)
    rw [SiteCluster.algebraMapInv_eq_coord_empty, GaussianOccurrenceFamily.physical_tree_expansion _ _ _ _ _ he]
    simp only [map_sum, gaussianMarkedTreeCoefficient, id_eq]
  · rw [firstTreeUnbalancedChoice_cumulant C (jetKernelOneStepInputFamily f) role id id
      (fun _ => 0) (Ne.symm h), map_zero]

/-- Every occupied generator belongs to exactly one black or white
slot. The compatible histories thus see the full incoming arity at
each occupied vertex. -/
theorem packet7C3WardVacuumTree_capacity
    {n : ℕ} {f : Fin n → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))) .fastBlack)
    (i : Fin n) :
    let role := referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role h)
    Nat.card {j : Fin m ⊕ Fin m // Sum.elim A.blackVertex A.whiteVertex j = i} = f i := by
  simpa [referenceUV_placedSlots] using
    referenceUV_torusPlaced_capacity β (fun _ _ => none (α := Fin 0)) h i

end TiltedIsing.Impl.Reference
