-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.Tactic

/-! # Square symmetries of the signed tree lift -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference.GMT20Parameters

private def imageTurn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.2,p.1)
  invFun p := (p.2,-p.1)
  left_inv p := by simp
  right_inv p := by simp

private def pointTurn (p : ℝ × ℝ) : ℝ × ℝ := (-p.2,p.1)

private theorem images_turn_iff {f q : ℕ} (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) : imageTurn ∘ a ∈ images o ↔ a ∈ images o := by
  classical
  simp only [images, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    Finset.mem_Icc, Function.comp_apply]
  simp only [imageTurn, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨h,ho⟩
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h i
      exact ⟨⟨h₃,h₄⟩,⟨by omega,by omega⟩⟩
    · have hFst := congrArg Prod.fst ho
      have hSnd := congrArg Prod.snd ho
      exact Prod.ext hSnd (neg_eq_zero.mp hFst)
  · rintro ⟨h,ho⟩
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h i
      exact ⟨⟨by omega,by omega⟩,⟨h₁,h₂⟩⟩
    · simp [ho]

private theorem moved_turn {f q : ℕ} (L : ℝ) (a : Slots f q → ℤ × ℤ) (x : Pos f q) :
    moved L (imageTurn ∘ a) (pointTurn ∘ x) = pointTurn ∘ moved L a x := by
  funext i
  apply Prod.ext <;>
    simp [moved, referenceUV_imageDisplacement, pointTurn, imageTurn, Prod.fst_add, Prod.snd_add, add_comm]

private theorem cost_turn {f q : ℕ} (x : Pos f q) (t : Finset (ForestPair (Fin (f+q)))) :
    cost t (pointTurn ∘ x) = cost t x := by
  unfold cost
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply, planeNorm, pointTurn, Prod.fst_sub, Prod.snd_sub]
  congr 2
  ring

private theorem best_image_map_iff {f q : ℕ} (L : ℝ) (o : Slots f q) (x : Pos f q)
    (a : Slots f q → ℤ × ℤ) (image : (ℤ × ℤ) ≃ (ℤ × ℤ)) (turn : Pos f q → Pos f q)
    (hImages : ∀ b : Slots f q → ℤ × ℤ, image ∘ b ∈ images o ↔ b ∈ images o)
    (hCost : ∀ b t, cost t (moved L (image ∘ b) (turn x)) = cost t (moved L b x)) :
    image ∘ a ∈ best L o (turn x) ↔ a ∈ best L o x := by
  classical
  simp only [best, Finset.mem_filter, hImages]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨t,ht,hMin⟩
    refine ⟨t,ht,fun b hb u hu => ?_⟩
    simpa only [hCost] using
      hMin (image ∘ b) ((hImages b).mpr hb) u hu
  · rintro ⟨t,ht,hMin⟩
    refine ⟨t,ht,fun b hb u hu => ?_⟩
    let b₀ := image.symm ∘ b
    have hEq : image ∘ b₀ = b := funext fun i => image.apply_symm_apply (b i)
    have hb₀ : b₀ ∈ images o := (hImages b₀).mp (hEq ▸ hb)
    rw [← hEq, hCost, hCost]
    exact hMin b₀ hb₀ u hu

private theorem liftSign_turn {f q : ℕ} (a : Slots f q → ℤ × ℤ) :
    referenceUV_liftSign (imageTurn ∘ a) = referenceUV_liftSign a := by
  unfold referenceUV_liftSign
  apply Finset.prod_congr rfl
  intro i _
  unfold referenceDensityTorusImageSign
  have h : Even (-(a (.inl i)).2 + (a (.inl i)).1) ↔
      Even ((a (.inl i)).1 + (a (.inl i)).2) := by
    simp only [even_iff_two_dvd]
    omega
  by_cases hEven : Even ((a (.inl i)).1 + (a (.inl i)).2)
  · simp [Function.comp_apply, imageTurn, hEven, h.mpr hEven]
  · simp [Function.comp_apply, imageTurn, hEven, mt h.mp hEven]

private theorem treeLift_map_of_minimizer_equiv
    {f q : ℕ} (L : ℝ) (o : Slots f q) (μ : VM f q) [IsFiniteMeasure μ.variation]
    (image : (ℤ × ℤ) ≃ (ℤ × ℤ)) (turn : Pos f q → Pos f q) (hm : Measurable turn)
    (hImage : ∀ a : Slots f q → ℤ × ℤ, image ∘ a ∈ images o ↔ a ∈ images o)
    (hMin : ∀ x (a : Slots f q → ℤ × ℤ),
      image ∘ a ∈ best L o (turn x) ↔ a ∈ best L o x)
    (hSign : ∀ a : Slots f q → ℤ × ℤ, referenceUV_liftSign (image ∘ a) = referenceUV_liftSign a)
    (hAction : ∀ (a : Slots f q → ℤ × ℤ) x,
      moved L (image ∘ a) (turn x) = turn (moved L a x)) :
    (treeLift L o μ).map turn = treeLift L o (μ.map turn) := by
  classical
  let E : (Slots f q → ℤ × ℤ) ≃ (Slots f q → ℤ × ℤ) := Equiv.piCongrRight (fun _ => image)
  have hImages : (images o).map E.toEmbedding = images o := by
    ext a
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp h
      exact (hImage b).mpr hb
    · intro h
      refine Finset.mem_map.mpr ⟨E.symm a, (hImage (E.symm a)).mp ?_, E.apply_symm_apply a⟩
      change E (E.symm a) ∈ images o
      rwa [E.apply_symm_apply]
  have hBest (x : Pos f q) : (best L o x).map E.toEmbedding = best L o (turn x) := by
    ext a
    constructor
    · intro h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp h
      exact (hMin x b).mpr hb
    · intro h
      refine Finset.mem_map.mpr ⟨E.symm a, (hMin x (E.symm a)).mp ?_, E.apply_symm_apply a⟩
      change E (E.symm a) ∈ best L o (turn x)
      rwa [E.apply_symm_apply]
  have hWeight (a : Slots f q → ℤ × ℤ) (x : Pos f q) :
      packet9_liftWeight L o (E a) (turn x) = packet9_liftWeight L o a x := by
    have hCard := congrArg Finset.card (hBest x)
    rw [Finset.card_map] at hCard
    simp only [packet9_liftWeight, show E a ∈ best L o (turn x) ↔ a ∈ best L o x from
      hMin x a, show referenceUV_liftSign (E a) = referenceUV_liftSign a from
      hSign a, ← hCard]
  have hmove (a : Slots f q → ℤ × ℤ) : Measurable (moved L a) :=
    Measurable.of_eval fun _ => (measurable_pi_apply _).add measurable_const
  unfold treeLift
  conv_rhs => rw [← hImages, Finset.sum_map]
  rw [vmap_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ((μ.withDensity (packet9_liftWeight L o a) (ContinuousLinearMap.mul ℝ ℂ)).map
    (moved L a)).map turn = ((μ.map turn).withDensity (packet9_liftWeight L o (E a))
      (ContinuousLinearMap.mul ℝ ℂ)).map (moved L (E a))
  have hBound (x : Pos f q) : ‖packet9_liftWeight L o (E a) x‖ ≤ 1 := by
    have h : ‖packet9_liftWeight L o (E a) x‖ₑ ≤ 1 := by
      rw [packet9_liftWeight_enorm]
      split_ifs with hb
      · have hcard : (1 : ℝ≥0∞) ≤ (best L o x).card := by
          exact_mod_cast Finset.card_pos.mpr ⟨_, hb⟩
        exact (ENNReal.inv_le_one).2 hcard
      · exact zero_le
    rw [← ofReal_norm, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  have hPullback : packet9_liftWeight L o (E a) ∘ turn = packet9_liftWeight L o a :=
    funext (hWeight a)
  rw [referenceUV_map_withDensity_pullback μ _ hm _
    (packet9_liftWeight_measurable L o (E a)) 1 hBound, hPullback,
    vmap_map _ (hmove a) hm, vmap_map _ hm (hmove (E a))]
  exact congrArg (fun f => (μ.withDensity (packet9_liftWeight L o a) (ContinuousLinearMap.mul ℝ ℂ)).map f)
    (funext fun x => (hAction a x).symm)

/-- The tree lift commutes with the square's quarter-turn in the
adapted position coordinates. All minimizing images are transported,
including ties, and their antiperiodic signs are preserved. -/
theorem finiteWindowTreeLift_map_quarterTurn {f q : ℕ} (L : ℝ)
    (o : Slots f q) (μ : VM f q) [IsFiniteMeasure μ.variation] :
    let turn (x : Pos f q) (i : Slots f q) : ℝ × ℝ := (-(x i).2,(x i).1)
    (treeLift L o μ).map turn = treeLift L o (μ.map turn) := by
  intro turn
  exact treeLift_map_of_minimizer_equiv L o μ imageTurn turn
    (Measurable.of_eval fun i => ((measurable_pi_apply i).snd.neg).prodMk (measurable_pi_apply i).fst)
    (images_turn_iff o) (fun x a => best_image_map_iff L o x a imageTurn turn
      (images_turn_iff o) (fun b t => by rw [show moved L (imageTurn ∘ b) (turn x) =
        pointTurn ∘ moved L b x from moved_turn L b x, cost_turn]))
    liftSign_turn (moved_turn L)

private def imageReflect : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv p := by simp
  right_inv p := by simp

private def pointReflect (p : ℝ × ℝ) : ℝ × ℝ := (p.1,-p.2)

private theorem images_reflect_iff {f q : ℕ} (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) : imageReflect ∘ a ∈ images o ↔ a ∈ images o := by
  classical
  simp only [images, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product,
    Finset.mem_Icc, Function.comp_apply, imageReflect, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨h,ho⟩
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h i
      exact ⟨⟨h₁,h₂⟩,⟨by omega,by omega⟩⟩
    · have hFst := congrArg Prod.fst ho
      have hSnd := congrArg Prod.snd ho
      exact Prod.ext hFst (neg_eq_zero.mp hSnd)
  · rintro ⟨h,ho⟩
    refine ⟨fun i => ?_, by simp [ho]⟩
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h i
    exact ⟨⟨h₁,h₂⟩,⟨by omega,by omega⟩⟩

private theorem moved_reflect {f q : ℕ} (L : ℝ) (a : Slots f q → ℤ × ℤ) (x : Pos f q) :
    moved L (imageReflect ∘ a) (pointReflect ∘ x) = pointReflect ∘ moved L a x := by
  funext i
  apply Prod.ext <;> simp [moved, referenceUV_imageDisplacement, pointReflect, imageReflect,
    Prod.fst_add, Prod.snd_add, add_comm]

private theorem cost_reflect {f q : ℕ} (x : Pos f q) (t : Finset (ForestPair (Fin (f+q)))) :
    cost t (pointReflect ∘ x) = cost t x := by
  unfold cost
  apply Finset.sum_congr rfl
  intro e _
  simp only [Function.comp_apply, planeNorm, pointReflect, Prod.fst_sub, Prod.snd_sub]
  congr 2
  ring

private theorem liftSign_reflect {f q : ℕ} (a : Slots f q → ℤ × ℤ) :
    referenceUV_liftSign (imageReflect ∘ a) = referenceUV_liftSign a := by
  unfold referenceUV_liftSign
  apply Finset.prod_congr rfl
  intro i _
  unfold referenceDensityTorusImageSign
  have h : Even ((a (.inl i)).1 + -(a (.inl i)).2) ↔
      Even ((a (.inl i)).1 + (a (.inl i)).2) := by
    simp only [even_iff_two_dvd]
    omega
  by_cases hEven : Even ((a (.inl i)).1 + (a (.inl i)).2)
  · simp [Function.comp_apply, imageReflect, hEven, h.mpr hEven]
  · simp [Function.comp_apply, imageReflect, hEven, mt h.mp hEven]

/-- The position reflection used with chirality exchange commutes with
the tree lift and preserves each antiperiodic image sign. -/
theorem finiteWindowTreeLift_map_secondReflection {f q : ℕ} (L : ℝ)
    (o : Slots f q) (μ : VM f q) [IsFiniteMeasure μ.variation] :
    let reflect (x : Pos f q) (i : Slots f q) : ℝ × ℝ := ((x i).1,-(x i).2)
    (treeLift L o μ).map reflect = treeLift L o (μ.map reflect) := by
  intro reflect
  exact treeLift_map_of_minimizer_equiv L o μ imageReflect reflect
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst.prodMk (measurable_pi_apply i).snd.neg)
    (images_reflect_iff o) (fun x a => best_image_map_iff L o x a imageReflect reflect
      (images_reflect_iff o) (fun b t => by rw [show moved L (imageReflect ∘ b) (reflect x) =
        pointReflect ∘ moved L b x from moved_reflect L b x, cost_reflect]))
    liftSign_reflect (moved_reflect L)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
