-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedTopFastColors
import TiltedIsing.Impl.Reference.GMT17NativeKineticTranslation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import all TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Moving the pin of the ordered native top contraction -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private def translateTopLeg (t : Position) (v : Leg) : Leg := (v.1 + t, v.2)

private theorem planeBareWordKernel_translate {n : ℕ}
    (p : Fin n → Position) (w : Fin n → Leg) (t : Position) :
    planeBareWordKernel (fun i => p i + t) (translateTopLeg t ∘ w) = planeBareWordKernel p w := by
  classical
  unfold planeBareWordKernel
  let M := Matrix.of fun i j => if p i = (w j).1 then constantSiteVector (p i) (w j).2 else 0
  let phase (i : Fin n) := fermiPhase (w i).2 t
  have hM :
      (Matrix.of fun i j => if p i + t = ((translateTopLeg t ∘ w) j).1
        then constantSiteVector (p i + t) ((translateTopLeg t ∘ w) j).2 else 0) =
      Matrix.of fun i j => phase j * M i j := by
    ext i j
    simp only [M, phase, Matrix.of_apply, Function.comp_apply, translateTopLeg, add_left_inj]
    split_ifs
    · simp only [constantSiteVector, fermiPhase_add]
      ring
    · rw [mul_zero]
  rw [hM, Matrix.det_mul_row]
  simp only [Function.comp_apply, translateTopLeg, fermiPhase_add, mul_inv_rev]
  rw [Finset.prod_mul_distrib]
  have hphase : (∏ i, (phase i)⁻¹) * ∏ i, phase i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (Complex.exp_ne_zero _)
  linear_combination hphase * (((n.factorial : ℂ)⁻¹) *
    (∏ i, (fermiPhase (w i).2 (w i).1)⁻¹) * M.det)

private theorem planeBare_top_translationInvariant (a : ℝ) :
    PlaneTranslationInvariant (planeBare a) := by
  intro d w t
  have hw : (fun i => ((w i).1 + t, (w i).2)) = translateTopLeg t ∘ w := rfl
  rw [hw]
  rcases d with _ | _ | d
  · rfl
  · simp only [planeBare, planeBareQuarticKernel]
    refine congrArg ((2 * plaquetteActivity (bareCoordinate a)) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    let site (j : Fin 4) := (w 0).1 - plaquetteOffset i + plaquetteOffset j
    have he : (fun j => ((translateTopLeg t ∘ w) 0).1 - plaquetteOffset i + plaquetteOffset j) =
        fun j => site j + t := by
      funext j
      simp only [site, Function.comp_apply, translateTopLeg]
      abel
    rw [he, planeBareWordKernel_translate]
  · simp only [planeBare, planeBareHigherKernel]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine congrArg (((-1 : ℂ) ^ (d + 3) * plaquetteActivity (bareCoordinate a) ^
      (d + 3 - 1) * bondPrefactor b ^ (d + 3)) * ·) (Finset.sum_congr rfl fun i _ => ?_)
    let site (j : Fin (2 * (d + 3))) := (w 0).1 - contourOffset b (d + 3) i + contourOffset b (d + 3) j
    have he : (fun j => ((translateTopLeg t ∘ w) 0).1 - contourOffset b (d + 3) i +
        contourOffset b (d + 3) j) = fun j => site j + t := by
      funext j
      simp only [site, Function.comp_apply, translateTopLeg]
      abel
    rw [he, planeBareWordKernel_translate]

private noncomputable def topPhasedLine (C : Leg → Leg → ℂ) (x y : Leg) : ℂ :=
  (fermiPhase x.2 x.1 * fermiPhase y.2 y.1) * C x y

private theorem topPhasedLine_translation (t : Position) (x y : Leg) :
    topPhasedLine (planeCovariance 0 0) (translateTopLeg t x) (translateTopLeg t y) =
      topPhasedLine (planeCovariance 0 0) x y := by
  rcases x with ⟨x, γ⟩
  rcases y with ⟨y, β⟩
  by_cases h : γ = β
  · subst β
    simp only [topPhasedLine, translateTopLeg, planeCovariance, ite_true,
      add_sub_add_right_eq_sub, fermiPhase_add]
    let g : ℂ := ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
      ∫ p, positionCharacter (-p) (x - y) * covarianceLift 0 0 γ p
    change (fermiPhase γ x * fermiPhase γ t * (fermiPhase γ y * fermiPhase γ t)) * g =
      (fermiPhase γ x * fermiPhase γ y) * g
    calc
      _ = fermiPhase γ t ^ 2 * ((fermiPhase γ x * fermiPhase γ y) * g) := by ring
      _ = _ := by rw [fermiPhase_sq, one_mul]
  · simp [topPhasedLine, translateTopLeg, planeCovariance, h]

private theorem planeConnectedPfaffian_topPhasedLine {s d : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum s d) (w : Fin (2 * (d + 1)) → Leg) :
    planeConnectedPfaffian (topPhasedLine C) D w =
      (∏ b : {b : PlaneSlot D.degree // b ∉ Set.range D.external},
        fermiPhase (planeDatumLeg D w b.val).2 (planeDatumLeg D w b.val).1) *
      planeConnectedPfaffian C D w := by
  classical
  let fast := planeInternalSlots D
  let phase (b : PlaneSlot D.degree) := fermiPhase (planeDatumLeg D w b).2 (planeDatumLeg D w b).1
  have hprod : (fast.map phase).prod =
      ∏ b : {b : PlaneSlot D.degree // b ∉ Set.range D.external}, phase b.val := by
    have hn : fast.Nodup := (planeSlots_nodup D.degree).filter _
    rw [← List.prod_toFinset phase hn]
    exact Finset.prod_subtype _ (by
      intro b
      simp only [fast, List.mem_toFinset, planeInternalSlots, List.mem_filter, planeSlots_mem,
        true_and, decide_eq_true_eq]) _
  unfold planeConnectedPfaffian
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  let C' (b c : PlaneSlot D.degree) := if P.part b.1 = P.part c.1
    then C (planeDatumLeg D w b) (planeDatumLeg D w c) else 0
  have hC : (fun b c : PlaneSlot D.degree => if P.part b.1 = P.part c.1
      then topPhasedLine C (planeDatumLeg D w b) (planeDatumLeg D w c) else 0) =
      fun b c => (phase b * phase c) * C' b c := by
    funext b c
    simp [C', topPhasedLine, phase, mul_ite]
  rw [hC, planePfaffian_mul_weights, hprod]
  change _ * (_ * planePfaffian C' _ _) = _ * (_ * planePfaffian C' _ _)
  ring

private theorem planeWickTerm_eq_topPhasedLine {s d : ℕ} (C : Leg → Leg → ℂ) (K : PlaneKernel)
    (D : PlaneWickDatum s d) (w : Fin (2 * (d + 1)) → Leg) :
    planeWickTerm C K w D =
      if (planeInternalSlots D).isEmpty then 0 else
        ((2 * (d + 1)).factorial : ℂ)⁻¹ * planeExternalSign D *
        planeConnectedPfaffian (topPhasedLine C) D w *
        ∏ i, K (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) := by
  classical
  let phase (b : PlaneSlot D.degree) := fermiPhase (planeDatumLeg D w b).2 (planeDatumLeg D w b).1
  let E := Equiv.ofInjective D.external D.external.injective
  have houter : (∏ b : Set.range D.external, phase b.val) = ∏ j, fermiPhase (w j).2 (w j).1 := by
    symm
    refine Fintype.prod_equiv E _ _ fun j => ?_
    change _ = fermiPhase (planeDatumLeg D w (D.external j)).2
      (planeDatumLeg D w (D.external j)).1
    rw [planeDatumLeg_external]
  have hinner :
      (∏ j, fermiPhase (w j).2 (w j).1) *
        (∏ b : {b : PlaneSlot D.degree // b ∉ Set.range D.external}, phase b.val) = ∏ b, phase b := by
    rw [← houter]
    convert Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range D.external) phase using 2
    congr 1
    exact congrArg (fun F : Fintype (Set.range D.external) => @Finset.univ _ F) (Subsingleton.elim _ _)
  have hphase :
      (∏ j, (fermiPhase (w j).2 (w j).1)⁻¹) * ∏ b, phase b =
        ∏ b : {b : PlaneSlot D.degree // b ∉ Set.range D.external}, phase b.val := by
    rw [← hinner, ← mul_assoc, ← Finset.prod_mul_distrib]
    have h : (∏ j, (fermiPhase (w j).2 (w j).1)⁻¹ * fermiPhase (w j).2 (w j).1) = 1 :=
      Finset.prod_eq_one fun _ _ => inv_mul_cancel₀ (Complex.exp_ne_zero _)
    rw [h, one_mul]
  unfold planeWickTerm
  split_ifs
  · rfl
  · rw [planeConnectedPfaffian_topPhasedLine, Finset.prod_mul_distrib]
    have hh : ∏ i : Fin s, ∏ b : Fin (2 * (D.degree i + 1)), phase ⟨i, b⟩ = ∏ b, phase b :=
      (Fintype.prod_sigma _).symm
    change _ * _ * _ * (_ * ∏ i : Fin s, ∏ b : Fin (2 * (D.degree i + 1)), phase ⟨i, b⟩) = _
    rw [hh]
    linear_combination hphase * (((2 * (d + 1)).factorial : ℂ)⁻¹ *
      planeExternalSign D * planeConnectedPfaffian C D w *
      ∏ i, K (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩))

private def translateTopDatum {s d : ℕ} (t : Position) (D : PlaneWickDatum s d) :
    PlaneWickDatum s d := ⟨D.degree, D.external, translateTopLeg t ∘ D.internal⟩

private def translateTopDatumEquiv {s d : ℕ} (t : Position) : Equiv.Perm (PlaneWickDatum s d) where
  toFun := translateTopDatum t
  invFun := translateTopDatum (-t)
  left_inv D := by
    obtain ⟨degree, e, c⟩ := D
    apply congrArg (fun co => (⟨degree, e, co⟩ : PlaneWickDatum s d))
    funext b
    apply Prod.ext
    · change (c b).1 + t + (-t) = (c b).1
      abel
    · rfl
  right_inv D := by
    obtain ⟨degree, e, c⟩ := D
    apply congrArg (fun co => (⟨degree, e, co⟩ : PlaneWickDatum s d))
    funext b
    apply Prod.ext
    · change (c b).1 + (-t) + t = (c b).1
      abel
    · rfl

private theorem planeDatumLeg_translate {s d : ℕ} (t : Position) (D : PlaneWickDatum s d)
    (w : Fin (2 * (d + 1)) → Leg) (b : PlaneSlot D.degree) :
    planeDatumLeg (translateTopDatum t D) (translateTopLeg t ∘ w) b =
      translateTopLeg t (planeDatumLeg D w b) := by
  classical
  by_cases h : b ∈ Set.range D.external
  · obtain ⟨i, rfl⟩ := h
    exact (planeDatumLeg_external (translateTopDatum t D) _ i).trans
      (congrArg (translateTopLeg t) (planeDatumLeg_external D w i)).symm
  · exact (planeDatumLeg_internal (translateTopDatum t D) _ ⟨b, h⟩).trans
      (congrArg (translateTopLeg t) (planeDatumLeg_internal D w ⟨b, h⟩)).symm

private theorem planeWickTerm_top_translate {s d : ℕ} (a : ℝ) (t : Position)
    (D : PlaneWickDatum (s + 1) d) (w : Fin (2 * (d + 1)) → Leg) :
    planeWickTerm (planeCovariance 0 0) (planeBare a) (translateTopLeg t ∘ w)
      (translateTopDatum t D) =
    planeWickTerm (planeCovariance 0 0) (planeBare a) w D := by
  rw [planeWickTerm_eq_topPhasedLine, planeWickTerm_eq_topPhasedLine]
  let C := topPhasedLine (planeCovariance 0 0)
  let E := translateTopDatum t D
  have hC : planeConnectedPfaffian C E (translateTopLeg t ∘ w) = planeConnectedPfaffian C D w := by
    unfold planeConnectedPfaffian
    refine Finset.sum_congr rfl fun P _ => ?_
    apply congrArg (((-1 : ℂ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℂ)) * ·)
    apply congrArg (fun L => planePfaffian L (planeInternalSlots D).length (planeInternalSlots D))
    funext b c
    have hb := planeDatumLeg_translate t D w b
    have hc := planeDatumLeg_translate t D w c
    exact congrArg (fun v => if P.part b.1 = P.part c.1 then v else 0)
      ((congrArg₂ C hb hc).trans (topPhasedLine_translation t _ _))
  have hK (i : Fin (s + 1)) :
      planeBare a (E.degree i) (fun b => planeDatumLeg E (translateTopLeg t ∘ w) ⟨i, b⟩) =
        planeBare a (D.degree i) (fun b => planeDatumLeg D w ⟨i, b⟩) := by
    have hh (b : Fin (2 * (D.degree i + 1))) :
        planeDatumLeg E (translateTopLeg t ∘ w) ⟨i, b⟩ =
          translateTopLeg t (planeDatumLeg D w ⟨i, b⟩) := planeDatumLeg_translate t D w _
    exact (congrArg (planeBare a (D.degree i)) (funext hh)).trans
      (planeBare_top_translationInvariant a _ (fun b => planeDatumLeg D w ⟨i, b⟩) t)
  change (if (planeInternalSlots D).isEmpty then 0 else
    _ * planeExternalSign D * planeConnectedPfaffian C E (translateTopLeg t ∘ w) *
      ∏ i, planeBare a (E.degree i) (fun b => planeDatumLeg E (translateTopLeg t ∘ w) ⟨i, b⟩)) = _
  simp_rw [hC, hK]
  rfl

/-- The explicit signed top contraction is translation invariant in
the phase-stripped coordinates. This permits repinning the first
ordered slot after a quartic probe permutation. -/
theorem planeFastContribution_top_translationInvariant (a : ℝ) :
    PlaneTranslationInvariant (planeFastContribution 0 (planeBare a)) := by
  intro d w t
  unfold planeFastContribution
  refine tsum_congr fun s => ?_
  simp only [planeRawConnectedOrder, planeRatio_bare, planePrepared_bare]
  refine congrArg ((((s + 1).factorial : ℂ)⁻¹) * ·) ?_
  calc
    _ = ∑' D : PlaneWickDatum (s + 1) d,
        planeWickTerm (planeCovariance 0 0) (planeBare a) (translateTopLeg t ∘ w)
          (translateTopDatumEquiv t D) := ((translateTopDatumEquiv t).tsum_eq _).symm
    _ = _ := tsum_congr fun D => planeWickTerm_top_translate a t D w

end TiltedIsing.Impl.Reference.GMT17Printed
