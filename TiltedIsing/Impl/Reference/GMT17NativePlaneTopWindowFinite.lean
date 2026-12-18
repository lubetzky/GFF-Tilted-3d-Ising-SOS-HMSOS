-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowExhaustion
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # Finite sums for clipped top-shell plane terms -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The finite part of the Wick index with bounded degrees and internal labels. -/
abbrev PlaneTopBoxDatum (N s m : ℕ) :=
  Σ degree : Fin s → Fin ((topReadoutBox N).card + 1),
    Σ external : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (degree i).val),
      {b : PlaneSlot (fun i => (degree i).val) // b ∉ Set.range external} →
        {a : Leg // a.1 ∈ topReadoutBox N}

noncomputable instance planeTopBoxDatumFintype (N s m : ℕ) :
    Fintype (PlaneTopBoxDatum N s m) := by
  classical
  let legEquiv : {a : Leg // a.1 ∈ topReadoutBox N} ≃ (↥(topReadoutBox N) × Fin 4) :=
    { toFun := fun a => (⟨a.val.1, a.property⟩, a.val.2)
      invFun := fun a => ⟨(a.1.val, a.2), a.1.property⟩
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  letI boxedLegFintype : Fintype {a : Leg // a.1 ∈ topReadoutBox N} :=
    Fintype.ofEquiv _ legEquiv.symm
  unfold PlaneTopBoxDatum
  infer_instance

/-- Forget the window restrictions on an ordered Wick index. -/
noncomputable def PlaneTopBoxDatum.toWick {N s m : ℕ}
    (B : PlaneTopBoxDatum N s m) : PlaneWickDatum s m :=
  ⟨fun i => (B.1 i).val, B.2.1, fun b => (B.2.2 b).val⟩

theorem PlaneTopBoxDatum.toWick_injective (N s m : ℕ) :
    Function.Injective (PlaneTopBoxDatum.toWick (N := N) (s := s) (m := m)) := by
  rintro ⟨p, e, u⟩ ⟨q, f, v⟩ h
  have hp : p = q := funext fun i => Fin.ext (congrFun (congrArg PlaneWickDatum.degree h) i)
  subst q
  have he : e = f := by
    have h' : (PlaneWickDatum.mk (fun i => (p i).val) e (fun b => (u b).val)) =
        PlaneWickDatum.mk (fun i => (p i).val) f (fun b => (v b).val) := h
    injection h' with _ he _
  subst f
  have hu : u = v := by
    funext b
    apply Subtype.ext
    change (u b).val = (v b).val
    have h' : (PlaneWickDatum.mk (fun i => (p i).val) e (fun b => (u b).val)) =
        PlaneWickDatum.mk (fun i => (p i).val) e (fun b => (v b).val) := h
    injection h' with _ _ hu
    exact congrFun hu b
  subst v
  rfl

/-- A clipped ordered word with an occurrence at the origin lies in the common box. -/
theorem planeTopInput_mem_box {s m N : ℕ} {d : ℝ}
    (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg)
    (i : Fin (2 * (m + 1))) (hi : (w i).1 = 0)
    (hd : d ≤ N) (hclip : planeTopInputDiameter D w < d) (b : PlaneSlot D.degree) :
    (planeDatumLeg D w b).1 ∈ topReadoutBox N := by
  classical
  let p : PlaneSlot D.degree → ℝ × ℝ := fun b => realPosition (planeDatumLeg D w b).1
  have hroot : p (D.external i) = 0 := by
    simp [p, planeDatumLeg_external, hi, realPosition]
  have h := Metric.dist_le_diam_of_mem (Set.finite_range p).isBounded
    (Set.mem_range_self b) (Set.mem_range_self (D.external i))
  change dist (p b) (p (D.external i)) ≤ planeTopInputDiameter D w at h
  rw [hroot, dist_zero_right] at h
  have hb := (h.trans hclip.le).trans hd
  change ‖realPosition (planeDatumLeg D w b).1‖ ≤ (N : ℝ) at hb
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hb
  simp only [realPosition, ← Int.cast_abs, ← Int.cast_natCast (R := ℝ), Int.cast_le] at hb
  exact (mem_topReadoutBox N _).mpr hb

/-- A contributing clipped datum has bounded incoming degree at every
vertex. The bare determinant forces distinct sites within a vertex. -/
theorem planeTopBoxDatum_exists_of_clipped_ne_zero {s m N : ℕ} {d a : ℝ}
    (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg)
    (i : Fin (2 * (m + 1))) (hi : (w i).1 = 0)
    (hd : d ≤ N) (hclip : planeTopInputDiameter D w < d)
    (hn : planeWickTerm (planeCovariance 0 0) (planeBare a) w D ≠ 0) :
    ∃ B : PlaneTopBoxDatum N s m, B.toWick = D := by
  classical
  have hm := planeTopInput_mem_box D w i hi hd hclip
  have hunit : planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0 := by
    intro hz
    apply hn
    simpa only [planeRatio_bare, planePrepared_bare, hz, mul_zero] using
      (planeTopWickTerm_factor a w D)
  have hc (v : Fin s) : D.degree v < (topReadoutBox N).card + 1 := by
    let F : Fin (2 * (D.degree v + 1)) → {x // x ∈ topReadoutBox N} :=
      fun j => ⟨(planeDatumLeg D w ⟨v, j⟩).1, hm ⟨v,j⟩⟩
    have hF : Function.Injective F := fun j k h =>
      planeBareUnit_injective_positions (planeBareUnit_vertex_ne_zero_of_wickTerm hunit v)
        (congrArg Subtype.val h)
    have h := Fintype.card_le_of_injective F hF
    rw [Fintype.card_fin, Fintype.card_coe] at h
    omega
  exact ⟨⟨fun v => ⟨D.degree v, hc v⟩, D.external, fun b => ⟨D.internal b,
    by simpa only [planeDatumLeg_internal] using hm b.val⟩⟩, by cases D; rfl⟩

/-- For each rooted output word the clipped bare plane contraction is
a finite sum. The finiteness is uniform in the bare coupling. -/
theorem planeTopClippedWord_eq_sum_box {s m N : ℕ} {d : ℝ} (a : ℝ)
    (w : Fin (2 * (m + 1)) → Leg) (i : Fin (2 * (m + 1))) (hi : (w i).1 = 0)
    (hd : d ≤ N) :
    (∑' D : PlaneWickDatum s m, if planeTopInputDiameter D w < d
      then planeWickTerm (planeCovariance 0 0) (planeBare a) w D else 0) =
    ∑ B : PlaneTopBoxDatum N s m, if planeTopInputDiameter B.toWick w < d
      then planeWickTerm (planeCovariance 0 0) (planeBare a) w B.toWick else 0 := by
  classical
  let F (D : PlaneWickDatum s m) := if planeTopInputDiameter D w < d
    then planeWickTerm (planeCovariance 0 0) (planeBare a) w D else 0
  change (∑' D, F D) = ∑ B, F (PlaneTopBoxDatum.toWick B)
  rw [← Finset.sum_image (f := F) (g := PlaneTopBoxDatum.toWick (N := N) (s := s) (m := m))
    (PlaneTopBoxDatum.toWick_injective N s m).injOn]
  apply tsum_eq_sum
  intro D hD
  by_contra hn
  have hclip : planeTopInputDiameter D w < d := by
    by_contra h
    exact hn (ite_eq_right h)
  have hw : planeWickTerm (planeCovariance 0 0) (planeBare a) w D ≠ 0 := by
    simpa only [F, ite_eq_left hclip] using hn
  obtain ⟨B, rfl⟩ := planeTopBoxDatum_exists_of_clipped_ne_zero D w i hi hd hclip hw
  exact hD (Finset.mem_image_of_mem _ (Finset.mem_univ B))

/-- A clipped probe readout is a finite sum over the same fixed
outgoing and incoming window. -/
theorem planeTopClippedProbeOrder_eq_box_sum {ι : Type*} {m N : ℕ} {d : ℝ} (a : ℝ)
    (probe : ι → Fin (2 * (m + 1)) → Leg) (weight : ι → ℂ) (s : ℕ)
    (S : Finset ι) (hroot : ∀ x, (probe x 0).1 = 0)
    (hS : ∀ x, (∀ i, (probe x i).1 ∈ topReadoutBox N) → x ∈ S) (hd : d ≤ N) :
    planeTopClippedProbeOrder a probe weight s d =
      ∑ x ∈ S, ∑ B : PlaneTopBoxDatum N (s + 1) m,
        if planeTopInputDiameter B.toWick (probe x) < d
        then planeTopWeightedWickDatum a probe weight s (x, B.toWick) else 0 := by
  classical
  let F (i : ι × PlaneWickDatum (s + 1) m) :=
    if planeTopInputDiameter i.2 (probe i.1) < d
    then planeTopWeightedWickDatum a probe weight s i else 0
  let g (i : ι × PlaneTopBoxDatum N (s + 1) m) : ι × PlaneWickDatum (s + 1) m :=
    (i.1, i.2.toWick)
  have hg : Function.Injective g := fun x y e =>
    Prod.ext (congrArg (fun j : ι × PlaneWickDatum (s + 1) m => j.1) e)
      (PlaneTopBoxDatum.toWick_injective N (s + 1) m
        (congrArg (fun j : ι × PlaneWickDatum (s + 1) m => j.2) e))
  have hsum :
      (∑ i ∈ S ×ˢ (Finset.univ : Finset (PlaneTopBoxDatum N (s + 1) m)), F (g i)) =
      ∑ x ∈ S, ∑ B : PlaneTopBoxDatum N (s + 1) m, F (g (x, B)) :=
    Finset.sum_product _ _ _
  change (∑' i, F i) = ∑ x ∈ S, ∑ B : PlaneTopBoxDatum N (s + 1) m, F (g (x, B))
  rw [← hsum, ← Finset.sum_image (f := F) hg.injOn]
  apply tsum_eq_sum
  rintro ⟨x, D⟩ hout
  by_contra hn
  have hclip : planeTopInputDiameter D (probe x) < d := by
    by_contra h
    exact hn (ite_eq_right h)
  have hw : planeWickTerm (planeCovariance 0 0) (planeBare a) (probe x) D ≠ 0 := by
    intro hz
    apply hn
    simp only [F, ite_eq_left hclip, planeTopWeightedWickDatum, planeRatio_bare,
      planePrepared_bare, hz, mul_zero]
  have hx : x ∈ S := hS x fun i => by
    rw [← planeDatumLeg_external D (probe x) i]
    exact planeTopInput_mem_box D (probe x) 0 (hroot x) hd hclip (D.external i)
  obtain ⟨B, rfl⟩ := planeTopBoxDatum_exists_of_clipped_ne_zero D (probe x) 0 (hroot x) hd hclip hw
  exact hout (Finset.mem_image.mpr ⟨(x, B), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)

end TiltedIsing.Impl.Reference.GMT17Native
