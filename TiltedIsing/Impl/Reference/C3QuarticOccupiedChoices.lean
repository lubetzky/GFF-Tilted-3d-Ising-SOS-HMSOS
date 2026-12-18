-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumTree
import all TiltedIsing.Impl.Reference.C3WardVacuumTree
import TiltedIsing.Impl.RG.FirstTreesBalancedChoices

/-! # Signed slow-field choices in the occupied C.3 shell -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The occupied C.3 shell cumulant at a slow coordinate is the signed
sum over balanced fast choices with the prescribed number of slow slots.
The slow probes keep the phases and order of the original position word. -/
theorem packet7C3OccupiedCumulant_coord_eq_markedTrees
    {n : ℕ} [Nonempty (Fin n)] {f : Fin n → ℕ}
    (c L T : ℝ) (a : ℂ) (D : Fin (irDim c L) → ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
    (u : Finset (Fin (2 * irDim c L))) :
    let σ := jetKernelOneStepInputEnum f
    let black := fun k => (β (σ.symm k).1 (σ.symm k).2).2
    let probe := fun k =>
      packet7C3RetainedPositionProbe c L T a (β (σ.symm k).1 (σ.symm k).2)
        (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C := Matrix.of fun b w => ∑ k,
      probe b (phiIdx k false) * D k *
        probe w (phiIdx k true)
    let E := fun k => phiGen (shiftGen (probe k))
    let V (i : Fin n) := ExteriorAlgebra.ιMulti ℂ (f i)
      (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x i (.inl k)))
    (monomialBasis _).coord u (gaussianCovarianceJointCumulant
      (Matrix.diagonal D)
      (fun i => splitAlg (substitute (V i)))) =
      ∑ S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f))),
        let role := firstTreeChoiceRole black S
        if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
          if firstTreeRoleCount role .external = u.card then
            let m := firstTreeRoleCount role .fastBlack
            let t := firstTreeRoleCount role .external
            let e := firstTreeBalancedRoleEnum role h
            gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e)
              (fun b : Fin m => e (Fin.castAdd t (Fin.castAdd m b)))
              (fun w : Fin m => e (Fin.castAdd t (Fin.natAdd m w)))
              (fun k : Fin t => E (e (Fin.natAdd (m+m) k))) C u
          else 0
        else 0 := by
  classical
  intro σ black probe C E V
  let B := fun b k => probe b (phiIdx k false)
  let W := fun w k => probe w (phiIdx k true)
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace (irDim c L) →ₗ[ℂ] GeneratorSpace (irDim c L))
  let F := firstTreeOriginalFastVectors black id id + (fun k => (0,E k))
  have hC : Matrix.of (fun b w => ∑ k, ∑ l, B b k * Matrix.diagonal D k l * W w l) = C := by
    ext b w
    simp only [Matrix.of_apply, Matrix.diagonal_apply, B, W, C]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ h
      simp [Ne.symm h]
    · simp
  have hGen (k : Fin (Fintype.card (JetKernelOneStepInputSlots f))) :
      G (F k) = (xiGen (shiftGen (probe k)), E k) := by
    have hFast := wardVacuumFast_component c L T a (β (σ.symm k).1 (σ.symm k).2)
      (x (σ.symm k).1 (.inl (σ.symm k).2))
    change xiGen (shiftGen (probe k)) = ∑ l, probe k (phiIdx l (!black k)) •
      (if black k then blackVector l else whiteVector l) at hFast
    cases h : black k <;>
      simp [hFast, F, G, h, firstTreeOriginalFastVectors, B, W,
        firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white]
  have hWord (i : Fin n) :
      ExteriorAlgebra.map G ((jetKernelOneStepInputFamily f).insertion F i) =
        splitAlg (substitute (V i)) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, V, splitAlg, substitute,
      map_list_prod, List.map_ofFn, Function.comp_def, ExteriorAlgebra.map_apply_ι]
    congr 1
    apply congrArg List.ofFn
    funext k
    apply congrArg (ExteriorAlgebra.ι ℂ)
    change G (F (σ ⟨i,k⟩)) = _
    rw [hGen]
    dsimp only [E, probe, Function.prod]
    rw [σ.symm_apply_apply]
    rfl
  simp_rw [← hWord]
  rw [referenceUV_covarianceCumulant_linear, hC]
  change (monomialBasis _).coord u (gaussianCovarianceJointCumulant C
    ((jetKernelOneStepInputFamily f).insertion F)) = _
  unfold F
  rw [firstTreeActualCoefficient_balanced_choices, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  let role := firstTreeChoiceRole black S
  by_cases h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · have h' : firstTreeRoleCount role .fastBlack = firstTreeRoleCount role .fastWhite := h.symm
    change (if firstTreeRoleCount role .fastBlack = firstTreeRoleCount role .fastWhite then _ else 0) =
      if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then _ else 0
    rw [ite_eq_left h', dite_eq_left h]
    rw [firstTreeBalancedChoice_cumulant C (jetKernelOneStepInputFamily f) role h id id E]
    let e := firstTreeBalancedRoleEnum role h
    have he := firstTreeOccurrenceRelabel_even (jetKernelOneStepInputFamily f) e
      (fun i => by simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
        List.length_ofFn] using hf i)
    rw [GaussianOccurrenceFamily.physical_tree_expansion _ _ _ _ _ he]
    by_cases hu : firstTreeRoleCount role .external = u.card
    · rw [ite_eq_left hu]
      simp only [map_sum, gaussianMarkedTreeCoefficient, id_eq, role, e]
    · rw [ite_eq_right hu]
      simp only [map_sum, map_smul]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      have hZero (Y : Fin (firstTreeRoleCount role .external) → GeneratorSpace (irDim c L)) :
          (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ _ Y) = 0 :=
        monomialBasis_repr_eq_zero_of_mem_exteriorPower _
          (ExteriorAlgebra.ιMulti_range _ _ ⟨Y, rfl⟩) _ hu
      rw [hZero, smul_zero]
  · have h' : firstTreeRoleCount role .fastBlack ≠ firstTreeRoleCount role .fastWhite := Ne.symm h
    change (if firstTreeRoleCount role .fastBlack = firstTreeRoleCount role .fastWhite then _ else 0) =
      if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then _ else 0
    rw [ite_eq_right h', dite_eq_right h]

end TiltedIsing.Impl.Reference
