-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShape
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowBareExpansion
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import all TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import Mathlib.Tactic

/-! # The single uncontracted plaquette in the clipped coefficient -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

private theorem plaquetteOffset_diam_le (x : Position) :
    Metric.diam (Set.range fun i => realPosition (x + plaquetteOffset i)) ≤ 1 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [dist_eq_norm]
  have h (y z : Position) : realPosition (x + y) - realPosition (x + z) = realPosition (y - z) := by
    ext <;> simp [realPosition, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
  rw [h, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  fin_cases i <;> fin_cases j <;>
    norm_num [realPosition, plaquetteOffset, e₁, e₂, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub]

private noncomputable def plaquetteSelectionEquiv :
    PlaneTopColoredSelection (PlaneSlot (fun _ : Fin 1 => 1)) 4 ≃ Equiv.Perm (Fin 4) where
  toFun u := Equiv.ofBijective ((oneContourIndex 1).toEmbedding ∘ u.1)
    ⟨(oneContourIndex 1).injective.comp u.1.injective,
      Finite.surjective_of_injective ((oneContourIndex 1).injective.comp u.1.injective)⟩
  invFun σ :=
    ⟨σ.toEmbedding.trans (oneContourIndex 1).symm.toEmbedding, fun b =>
      False.elim (b.property ⟨σ.symm (oneContourIndex 1 b.val), by simp⟩)⟩
  left_inv u := by
    have he : (Equiv.ofBijective ((oneContourIndex 1).toEmbedding ∘ u.1)
        ⟨(oneContourIndex 1).injective.comp u.1.injective,
          Finite.surjective_of_injective ((oneContourIndex 1).injective.comp u.1.injective)⟩).toEmbedding.trans
        (oneContourIndex 1).symm.toEmbedding = u.1 :=
      Function.Embedding.ext fun i => (oneContourIndex 1).symm_apply_apply (u.1 i)
    rcases u with ⟨e,z⟩
    apply Sigma.ext
    · exact he
    · have hEmpty (b : {b // b ∉ Set.range e}) : False := by
        obtain ⟨i, hi⟩ := Finite.surjective_of_injective
          ((oneContourIndex 1).injective.comp e.injective) (oneContourIndex 1 b.val)
        exact b.property ⟨i, (oneContourIndex 1).injective hi⟩
      have htail (f : Fin 4 ↪ PlaneSlot (fun _ : Fin 1 => 1)) (h : f = e)
          (y : {b // b ∉ Set.range f} → Fin 4) : HEq y z := by
        subst f
        exact heq_of_eq (funext fun b => (hEmpty b).elim)
      exact htail _ he _
  right_inv σ := Equiv.ext fun i => (oneContourIndex 1).apply_symm_apply _

private theorem planeTopFlatSign_fin4 (σ : Equiv.Perm (Fin 4)) :
    planeTopFlatSign σ = (Equiv.Perm.sign σ : ℤ) := by
  revert σ
  decide

/-- With no fast legs the clipped, ordered single-plaquette coefficient
is its bare determinant with the output phases restored. -/
theorem planeTopShapeBoxSelected_plaquette_carry {N : ℕ} (x : Fin 1 → ↥(topReadoutBox N))
    (w : Fin 4 → Leg) {d : ℝ} (hd : 2 < d) :
    ((4 : ℕ).factorial : ℂ)⁻¹ *
      planeTopShapeBoxSelected (s := 0) (m := 1) (degree := fun _ => 1)
        (planeCovariance 0 0) (fun b => plaquetteOffset b.2) w d x =
      planeBareWordKernel (fun j => (x 0).val + plaquetteOffset j) w *
        ∏ j, fermiPhase (w j).2 (w j).1 := by
  let E := oneContourIndex 1
  let p₀ (j : Fin 4) := (x 0).val + plaquetteOffset j
  let p (b : PlaneSlot (fun _ : Fin 1 => 1)) := p₀ (E b)
  have hx (b : PlaneSlot (fun _ : Fin 1 => 1)) :
      (x b.1).val + plaquetteOffset b.2 = p b := by
    rw [show b.1 = 0 from Subsingleton.elim _ _]
    rfl
  unfold planeTopShapeBoxSelected
  simp_rw [hx]
  have hR : Set.range (realPosition ∘ p) = Set.range (realPosition ∘ p₀) := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨E b, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨b, rfl⟩ := E.surjective j
      exact ⟨b, rfl⟩
  have hdiam : Metric.diam (Set.range (realPosition ∘ p)) < d := by
    rw [hR]
    exact (plaquetteOffset_diam_le (x 0).val).trans_lt (by linarith)
  simp only [ite_eq_left hdiam]
  have hphase : (∏ j, fermiPhase (w j).2 (w j).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => Complex.exp_ne_zero _)
  have hbare : planeBareWordKernel p₀ w * (∏ j, fermiPhase (w j).2 (w j).1) =
      ((4 : ℕ).factorial : ℂ)⁻¹ *
        (Matrix.of fun i j => if p₀ i = (w j).1 then constantSiteVector (p₀ i) (w j).2 else 0).det := by
    rw [planeBareWordKernel, Finset.prod_inv_distrib]
    field_simp
  change _ = planeBareWordKernel p₀ w * _
  rw [hbare]
  rw [Matrix.det_apply']
  congr 1
  refine Fintype.sum_equiv plaquetteSelectionEquiv _ _ fun u => ?_
  let σ := plaquetteSelectionEquiv u
  let D := planeTopColoredWickDatum (m := 1) p u
  have hσ (j : Fin 4) : σ j = E (u.1 j) := rfl
  have hsurj : Function.Surjective u.1 := fun b => by
    obtain ⟨j, hj⟩ := σ.surjective (E b)
    exact ⟨j, E.injective ((hσ j).symm.trans hj)⟩
  have hf : planeInternalSlots D = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact (planeInternalSlots_mem D b).mp hb (hsurj b)
  have hsgn : planeExternalSign D = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [planeExternalSign_eq_flat D E (oneContourIndex_slots 1)]
    exact congrArg Int.cast (planeTopFlatSign_fin4 σ)
  have hpf : planeConnectedPfaffian (planeCovariance 0 0) D w = 1 := by
    rw [planeConnectedPfaffian_one, hf]
    rfl
  have he (j : Fin 4) : planeDatumLeg D w (u.1 j) = w j := planeDatumLeg_external D w j
  have hb (j : Fin 4) : p (u.1 j) = p₀ (σ j) := rfl
  change (if ∀ j, p (u.1 j) = (w j).1 then
      (planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D w) *
        ∏ b, constantSiteVector (p b) (planeDatumLeg D w b).2
    else 0) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * _
  by_cases hpos : ∀ j, p (u.1 j) = (w j).1
  · simp only [ite_eq_left hpos, hsgn, hpf, mul_one]
    congr 1
    let e := Equiv.ofBijective u.1 ⟨u.1.injective, hsurj⟩
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    change constantSiteVector (p (u.1 j)) (planeDatumLeg D w (u.1 j)).2 =
      if p₀ (σ j) = (w j).1 then constantSiteVector (p₀ (σ j)) (w j).2 else 0
    rw [he j, ← hb j, ite_eq_left (hpos j)]
  · obtain ⟨j, hj⟩ := not_forall.mp hpos
    rw [ite_eq_right hpos, Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    change (if p₀ (σ j) = (w j).1 then _ else _) = 0
    exact ite_eq_right (fun h => hj ((hb j).trans h))

end TiltedIsing.Impl.Reference.GMT17Native
