-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowBoxColors
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # The exact clipped signed sum at one tuple of contour shapes -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- The fixed output probe at one canonical boxed placement, with the
full diameter clipping applied to the input sites. -/
noncomputable def planeTopShapeBoxSelected {s m N : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (w : Fin (2 * (m + 1)) → Leg) (d : ℝ)
    (x : Fin (s + 1) → ↥(topReadoutBox N)) : ℂ :=
  let p (b : PlaneSlot degree) := (x b.1).val + offset b
  if Metric.diam (Set.range (realPosition ∘ p)) < d then
    ∑ u : PlaneTopColoredSelection (PlaneSlot degree) (2 * (m + 1)),
      if ∀ j, p (u.1 j) = (w j).1 then
        let D := planeTopColoredWickDatum p u
        (planeExternalSign D * planeConnectedPfaffian C D w) *
          ∏ b, constantSiteVector (p b) (planeDatumLeg D w b).2
      else 0
  else 0

private theorem topBoxPlacement_probe_color_sum {s m N : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (w : Fin (2 * (m + 1)) → Leg) (d : ℝ)
    (x : Fin (s + 1) → ↥(topReadoutBox N)) :
    (∑ f : PlaneSlot degree → Fin 4, ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot degree,
        let q := TopBoxContourPlacement.word offset (x, f, e)
        if planeTopContourDiameter q < d then
          planeTopContourTerm C offset (fun v => if v = w then 1 else 0) (fun _ => 1) q
        else 0) = planeTopShapeBoxSelected C offset w d x := by
  let p (b : PlaneSlot degree) := (x b.1).val + offset b
  let q (f : PlaneSlot degree → Fin 4) (e : Fin (2 * (m + 1)) ↪ PlaneSlot degree) :
      PlaneTopContourDatum degree m := ⟨fun b => (p b, f b), e⟩
  let weight (v : Fin (2 * (m + 1)) → Leg) : ℂ := if v = w then 1 else 0
  have hdiam f e : planeTopContourDiameter (q f e) = Metric.diam (Set.range (realPosition ∘ p)) := rfl
  change (∑ f, ∑ e, if planeTopContourDiameter (q f e) < d then
      planeTopContourTerm C offset weight (fun _ => 1) (q f e) else 0) = _
  simp_rw [hdiam]
  unfold planeTopShapeBoxSelected
  change _ = if Metric.diam (Set.range (realPosition ∘ p)) < d then _ else 0
  split_ifs with hd
  · rw [Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    change _ = ∑ z : {b : PlaneSlot degree // b ∉ Set.range e} → Fin 4,
      if ∀ j, p (e j) = (w j).1 then
        let D := planeTopColoredWickDatum p ⟨e,z⟩
        (planeExternalSign D * planeConnectedPfaffian C D w) *
          ∏ b, constantSiteVector (p b) (planeDatumLeg D w b).2
      else 0
    by_cases hpos : ∀ j, p (e j) = (w j).1
    · simp only [ite_eq_left hpos]
      let c (j : Fin (2 * (m + 1))) := (w j).2
      let F (f : PlaneSlot degree → Fin 4) :=
        (planeExternalSign (planeTopContourWick (q f e)) *
          planeConnectedPfaffian C (planeTopContourWick (q f e)) w) *
          ∏ b, constantSiteVector (p b) (f b)
      have H (f : PlaneSlot degree → Fin 4) :
          planeTopContourTerm C offset weight (fun _ => 1) (q f e) =
            if ∀ j, f (e j) = c j then F f else 0 := by
        have hsupport : ∃ a : Fin (s + 1) → Position, ∀ b,
            ((q f e).1 b).1 = a b.1 + offset (Equiv.sigmaCongrRight (fun _ => 1) b) :=
          ⟨fun i => (x i).val, fun b => by simp [q, p]⟩
        have he : planeTopContourOutput (q f e) = w ↔ ∀ j, f (e j) = c j :=
          ⟨fun h j => congrArg Prod.snd (congrFun h j),
            fun h => funext fun j => Prod.ext (hpos j) (h j)⟩
        by_cases hf : ∀ j, f (e j) = c j
        · have h := he.mpr hf
          simp only [planeTopContourTerm, ite_eq_left hsupport, h, weight, ite_true,
            map_one, Units.val_one, Int.cast_one, Finset.prod_const_one, one_mul, F, q, ite_eq_left hf]
        · have hh : planeTopContourOutput (q f e) ≠ w := fun h => hf (he.mp h)
          simp [planeTopContourTerm, weight, hh, hf, F]
      trans ∑ z : {b : PlaneSlot degree // b ∉ Set.range e} → Fin 4,
          F ((planeTopColorsOnComplement e c).symm z).val
      · calc
          _ = ∑ f, if ∀ j, f (e j) = c j then F f else 0 :=
            Finset.sum_congr rfl fun f _ => H f
          _ = _ := planeTopColorSum_eq_fastColors e c F
      refine Finset.sum_congr rfl fun z _ => ?_
      let f := ((planeTopColorsOnComplement e c).symm z).val
      let D := planeTopColoredWickDatum p ⟨e,z⟩
      have hD : planeTopContourWick (q f e) = D := by
        dsimp only [planeTopContourWick, planeTopColoredWickDatum, q]
        congr 1
        funext b
        have hfb : f b.val = z b := dite_eq_right b.property
        exact congrArg (fun k => (p b.val, k)) hfb
      have hcolors (b : PlaneSlot degree) : (planeDatumLeg D w b).2 = f b := by
        by_cases hb : b ∈ Set.range e
        · obtain ⟨j, rfl⟩ := hb
          have hleg : planeDatumLeg D w (e j) = w j := planeDatumLeg_external D w j
          rw [hleg]
          exact (((planeTopColorsOnComplement e c).symm z).property j).symm
        · have hleg : planeDatumLeg D w b = (p b, z ⟨b,hb⟩) :=
            planeDatumLeg_internal D w ⟨b,hb⟩
          rw [hleg]
          have hfb : f b = z ⟨b,hb⟩ := dite_eq_right hb
          exact hfb.symm
      change F f = (planeExternalSign D * planeConnectedPfaffian C D w) *
        ∏ b, constantSiteVector (p b) (planeDatumLeg D w b).2
      simp only [F, hD, hcolors]
    · have hzero (f : PlaneSlot degree → Fin 4) :
          planeTopContourOutput (q f e) ≠ w := fun h =>
        hpos (fun j => congrArg Prod.fst (congrFun h j))
      simp [planeTopContourTerm, weight, hzero, hpos]
  · simp

/-- At a fixed tuple of offsets, the clipped determinant sum on the
plane equals its original-order boxed contour and fast-color sum. -/
theorem planeTopClippedShape_eq_boxSelections {s m N : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hC : ∀ a b, C a b = -C b a)
    (offset : PlaneSlot degree → Position) (hstart : ∀ i, offset ⟨i, 0⟩ = 0)
    (hinj : ∀ i, Function.Injective (fun b => offset ⟨i, b⟩))
    (w : Fin (2 * (m + 1)) → Leg) (hw : (w 0).1 = 0) {d : ℝ} (hd : d ≤ N) :
    (∑' q : PlaneTopContourDatum degree m,
      if planeTopContourDiameter q < d then
        (if planeTopContourOutput q = w then (1 : ℂ) else 0) *
          (planeExternalSign (planeTopContourWick q) *
            planeConnectedPfaffian C (planeTopContourWick q) (planeTopContourOutput q)) *
          ∏ i, planeTopRestoredBareContour (fun b => offset ⟨i,b⟩) 0 (fun b => q.1 ⟨i,b⟩)
      else 0) =
      ∑ x : Fin (s + 1) → ↥(topReadoutBox N), planeTopShapeBoxSelected C offset w d x := by
  let weight (v : Fin (2 * (m + 1)) → Leg) : ℂ := if v = w then 1 else 0
  have hr (v : Fin (2 * (m + 1)) → Leg) (hv : (v 0).1 ≠ 0) : weight v = 0 := by
    exact ite_eq_right (fun h : v = w => hv (h.symm ▸ hw))
  rw [planeTopRestoredBareContour_clipped_tsum C hC offset hinj weight hr d,
    planeTopClippedCanonicalContour_eq_boxPlacement C offset hstart weight hr hd]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  exact topBoxPlacement_probe_color_sum C offset w d x

end TiltedIsing.Impl.Reference.GMT17Native
