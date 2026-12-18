-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowAssignments
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowAssignments
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowSelected
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowOutputCount
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # Signed evaluation of a fixed geometric plane contour tuple -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG Classical

/-- Read a colored selection at the prescribed input positions. -/
noncomputable def planeTopColoredWickDatum {s m : ℕ} {degree : Fin s → ℕ}
    (p : PlaneSlot degree → Position)
    (u : PlaneTopColoredSelection (PlaneSlot degree) (2 * (m + 1))) : PlaneWickDatum s m :=
  ⟨degree, u.1, fun b => (p b.val, u.2 b)⟩

private theorem planeTopCumulant_zero_of_occurrence_zero {s q m : ℕ} (degree : Fin s → ℕ)
    (C : Matrix (Fin q) (Fin q) ℂ) (u : PlaneSlot degree → GeneratorSpace q × GeneratorSpace m)
    (b : PlaneSlot degree) (hu : u b = 0) :
    gaussianCovarianceJointCumulant C (fun i : Fin s =>
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => u ⟨i,j⟩)) = 0 := by
  let E := Fintype.equivFin (PlaneSlot degree)
  let M := firstTreeCumulantMultilinear (d := m) C (planeTopOccurrenceFamily degree E)
  have he : M (u ∘ E.symm) = gaussianCovarianceJointCumulant C (fun i : Fin s =>
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => u ⟨i,j⟩)) := by
    rw [show M (u ∘ E.symm) = gaussianCovarianceJointCumulant C
      ((planeTopOccurrenceFamily degree E).insertion (u ∘ E.symm)) from
        firstTreeCumulantMultilinear_apply C _ _]
    congr 1
    funext i
    rw [planeTopOccurrenceFamily_insertion]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← he]
  exact M.map_coord_zero (E b) (by simpa only [Function.comp_apply, E.symm_apply_apply] using hu)

/-- For fixed geometric positions, the top coefficient is exactly the
ordered retained embeddings and independent fast colors, with the
Pfaffian shuffle already signed. -/
theorem planeTopContourCoefficient_eq_coloredSelections {s m q : ℕ}
    (degree : Fin (s + 1) → ℕ) (p : PlaneSlot degree → Position)
    (w : Fin (2 * (m + 1)) → Leg)
    (C : Leg → Leg → ℂ) (hC : ∀ a b, C a b = -C b a)
    (a : Fin q → Leg) (idx : PlaneSlot degree → Fin 4 → Fin q)
    (hidx : ∀ b γ, a (idx b γ) = (p b, γ)) :
    let W (i : Fin (s + 1)) := ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j =>
      (∑ γ : Fin 4, constantSiteVector (p ⟨i,j⟩) γ •
        duplicateMajorana q (Pi.single (idx ⟨i,j⟩ γ) 1),
      fun t => if p ⟨i,j⟩ = (w t).1 then constantSiteVector (p ⟨i,j⟩) (w t).2 else 0))
    topCoefficient (m + 1) (gaussianCovarianceJointCumulant
      (Matrix.of fun i j => C (a i) (a j) / 2) W) =
      ∑ u : PlaneTopColoredSelection (PlaneSlot degree) (2 * (m + 1)),
        if ∀ j, p (u.1 j) = (w j).1 then
          let D := planeTopColoredWickDatum p u
          (planeExternalSign D * planeConnectedPfaffian C D w) *
            ∏ b, constantSiteVector (p b) (planeDatumLeg D w b).2
        else 0 := by
  classical
  intro W
  let A : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => C (a i) (a j) / 2
  let I := Fin 4 ⊕ Fin (2 * (m + 1))
  let u (b : PlaneSlot degree) (i : I) : GeneratorSpace q × GeneratorSpace (m + 1) :=
    match i with
    | .inl γ => (constantSiteVector (p b) γ • duplicateMajorana q (Pi.single (idx b γ) 1), 0)
    | .inr t => (0, (if p b = (w t).1 then constantSiteVector (p b) (w t).2 else 0) • Pi.single t 1)
  let U (f : PlaneSlot degree → I) (i : Fin (s + 1)) :=
    ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun k => u ⟨i,k⟩ (f ⟨i,k⟩))
  let F (f : PlaneSlot degree → I) := topCoefficient (m + 1) (gaussianCovarianceJointCumulant A (U f))
  have hW : W = fun i =>
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => ∑ c, u ⟨i,j⟩ c) := by
    funext i
    dsimp only [W]
    congr 1
    funext j
    rw [Fintype.sum_sum_type]
    apply Prod.ext
    · simp only [u, Prod.fst_add, Prod.fst_sum, Finset.sum_const_zero, add_zero]
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp only [u, Finset.sum_const_zero, zero_add]
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
        mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hW, planeTopCumulant_sum_slotChoices, map_sum]
  change (∑ f, F f) = _
  have hzero (f : PlaneSlot degree → I) (hf : ¬ ∀ t, ∃! b, f b = Sum.inr t) : F f = 0 := by
    obtain ⟨t, ht⟩ := not_forall.mp hf
    let out (b : PlaneSlot degree) : Option (Fin (2 * (m + 1))) := (f b).elim (fun _ => none) some
    refine planeTopSelectedCoefficient_eq_zero_of_count_ne_one degree A out (fun b => u b (f b))
      ?_ ?_ t ?_
    · intro b hb
      cases h : f b with
      | inl γ => simp [u]
      | inr j => simp [out, h] at hb
    · intro b j hb
      cases h : f b with
      | inl γ => simp [out, h] at hb
      | inr k =>
        have e : k = j := by simpa [out, h] using hb
        subst k
        refine ⟨if p b = (w j).1 then constantSiteVector (p b) (w j).2 else 0, ?_⟩
        rfl
    · intro h
      apply ht
      have he (b : PlaneSlot degree) : out b = some t ↔ f b = Sum.inr t := by
        cases hh : f b with
        | inl c => simp [out, hh]
        | inr j =>
          dsimp only [out]
          rw [hh]
          change some j = some t ↔ (Sum.inr j : I) = Sum.inr t
          exact ⟨fun h => congrArg Sum.inr (Option.some.inj h),
            fun h => congrArg some (Sum.inr.inj h)⟩
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h
      have hb' : b ∈ Finset.univ.filter (fun x => out x = some t) := by rw [hb]; simp
      refine ⟨b, (he b).mp (Finset.mem_filter.mp hb').2, fun c hc => ?_⟩
      have hc' : c ∈ Finset.univ.filter (fun x => out x = some t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he c).mpr hc⟩
      rw [hb] at hc'
      exact Finset.mem_singleton.mp hc'
  let S : Finset (PlaneSlot degree → I) := Finset.univ.filter (fun f => ∀ t, ∃! b, f b = Sum.inr t)
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun f _ hf => hzero f (by simpa [S] using hf))]
  have hsub : (∑ f ∈ S, F f) = ∑ f : PlaneTopExactAssignment (PlaneSlot degree) (2 * (m + 1)), F f.val := by
    exact Finset.sum_subtype S (by simp [S]) F
  rw [hsub]
  refine Fintype.sum_equiv planeTopExactAssignmentEquiv _ _ ?_
  intro f
  let z := planeTopExactAssignmentEquiv f
  let D := planeTopColoredWickDatum p z
  have hExt (j : Fin (2 * (m + 1))) : f.val (z.1 j) = Sum.inr j :=
    planeTopAssignmentEmbedding_apply f j
  by_cases hp : ∀ j, p (z.1 j) = (w j).1
  · rw [ite_eq_left hp]
    let l (b : PlaneSlot degree) := idx b (planeDatumLeg D w b).2
    have hl (b : PlaneSlot degree) : a (l b) = planeDatumLeg D w b := by
      change a (idx b (planeDatumLeg D w b).2) = planeDatumLeg D w b
      rw [hidx b]
      refine Prod.ext ?_ rfl
      by_cases h : b ∈ Set.range z.1
      · obtain ⟨j, rfl⟩ := h
        exact (hp j).trans (congrArg Prod.fst (planeDatumLeg_external D w j)).symm
      · rw [planeDatumLeg_internal D w ⟨b,h⟩]
        rfl
    let E (j : Fin (2 * (m + 1))) : GeneratorSpace (m + 1) := Pi.single j 1
    let V (b : PlaneSlot degree) : GeneratorSpace q × GeneratorSpace (m + 1) :=
      if h : b ∈ Set.range z.1 then (0, E (Classical.choose h)) else
        (duplicateMajorana q (Pi.single (l b) 1), 0)
    have hv (b : PlaneSlot degree) : u b (f.val b) =
        constantSiteVector (p b) (planeDatumLeg D w b).2 • V b := by
      by_cases h : b ∈ Set.range z.1
      · obtain ⟨j, rfl⟩ := h
        have hleg : planeDatumLeg D w (z.1 j) = w j := planeDatumLeg_external D w j
        rw [hExt, hleg]
        simp only [u, hp j, ite_true, V, dite_eq_left (Set.mem_range_self j),
          z.1.injective (Classical.choose_spec (Set.mem_range_self j)), E, Prod.smul_mk, smul_zero]
      · have he := planeDatumLeg_internal D w ⟨b,h⟩
        cases hb : f.val b with
        | inl γ =>
          have hz : (planeDatumLeg D w b).2 = γ := by
            rw [he]
            simp [D, planeTopColoredWickDatum, z, planeTopExactAssignmentEquiv, planeTopAssignmentColor, hb]
          simp only [u, V, dite_eq_right h, hz, l, Prod.smul_mk, smul_zero]
        | inr j => exact False.elim (h ⟨j, (planeTopAssignmentEmbedding_unique f hb).symm⟩)
    have hdet : (Matrix.of E).det = 1 := by
      rw [show Matrix.of E = 1 by ext j k; simp [E, Pi.single_apply, Matrix.one_apply, eq_comm], Matrix.det_one]
    change F f.val = _
    simp only [F, U, hv]
    rw [planeTopCumulant_smul_slots degree A (fun b => constantSiteVector (p b) (planeDatumLeg D w b).2) V,
      map_smul, smul_eq_mul]
    have hsel := planeSelectedChargedTopCoefficient_eq D w a l hl E C hC
    change topCoefficient (m + 1) (gaussianCovarianceJointCumulant A (fun i =>
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => V ⟨i,j⟩))) = _ at hsel
    rw [hsel, hdet, mul_one, mul_comm]
  · obtain ⟨j, hj⟩ := not_forall.mp hp
    rw [ite_eq_right hp]
    change F f.val = 0
    have hz : u (z.1 j) (f.val (z.1 j)) = 0 := by rw [hExt]; simp [u, hj]
    dsimp only [F, U]
    rw [planeTopCumulant_zero_of_occurrence_zero degree A (fun b => u b (f.val b)) (z.1 j) hz,
      map_zero]

end TiltedIsing.Impl.Reference.GMT17Native
