-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShapeActivity
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourReadout
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPinnedPlacement
import TiltedIsing.Impl.Reference.GMT17NativePlaneBareReadout
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import Mathlib.Tactic

/-! # Bare plane contractions at fixed incoming degrees -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- The clipped sector with its incoming degrees fixed. Its
normalization includes the outgoing factorial and reciprocal phases. -/
noncomputable def planeTopClippedWickSector {s m : ℕ} (degree : Fin (s + 1) → ℕ)
    (v d : ℝ) (w : Fin (2 * (m + 1)) → Leg) : ℂ :=
  ∑' D : {D : PlaneWickDatum (s + 1) m // D.degree = degree},
    if planeTopInputDiameter D.val w < d
    then planeWickTerm (planeCovariance 0 0) (planeBare (plaquetteParameter v)) w D.val else 0

private theorem clippedRootedWord_support_finite {s m : ℕ}
    {degree : Fin (s + 1) → ℕ} (w : Fin (2 * (m + 1)) → Leg) (hw : (w 0).1 = 0)
    (d : ℝ) (F : PlaneTopContourDatum degree m → ℂ) :
    (Function.support fun q => if planeTopContourDiameter q < d then
      if planeTopContourOutput q = w then F q else 0 else 0).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge d
  let S : Finset (PlaneTopContourDatum degree m) :=
    (Fintype.piFinset (fun _ : PlaneSlot degree => topReadoutBox N ×ˢ (Finset.univ : Finset (Fin 4)))) ×ˢ
      Finset.univ
  refine S.finite_toSet.subset ?_
  intro q hq
  change (if planeTopContourDiameter q < d then if planeTopContourOutput q = w then F q else 0
    else 0) ≠ 0 at hq
  have hc : planeTopContourDiameter q < d := by
    by_contra h
    exact hq (ite_eq_right h)
  have he : planeTopContourOutput q = w := by
    by_contra h
    exact hq (by simp [hc, h])
  have heq : planeTopInputDiameter (planeTopContourWick q) (planeTopContourOutput q) =
      planeTopContourDiameter q := by
    simp only [planeTopInputDiameter, planeTopContourWick_restore, planeTopContourDiameter]
  apply Finset.mem_coe.mpr
  refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_, Finset.mem_univ _⟩
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
  have hh := planeTopInput_mem_box (planeTopContourWick q) (planeTopContourOutput q)
    0 (he.symm ▸ hw) hN (heq.symm ▸ hc) b
  simpa only [planeTopContourWick_restore] using hh

private theorem planeTopClippedWickSector_eq_restore {s m : ℕ} (degree : Fin (s + 1) → ℕ)
    (v d : ℝ) (w : Fin (2 * (m + 1)) → Leg)
    (hdegree : 2 * (m + 1) < (planeSlots degree).length) :
    planeTopClippedWickSector degree v d w =
      (((2 * (m + 1)).factorial : ℂ)⁻¹ * ∏ j, (fermiPhase (w j).2 (w j).1)⁻¹) *
        ∑' q : PlaneTopContourDatum degree m, if planeTopContourDiameter q < d then
          if planeTopContourOutput q = w then
            (planeExternalSign (planeTopContourWick q) *
              planeConnectedPfaffian (planeCovariance 0 0) (planeTopContourWick q) w) *
              ∏ i, planeBare (plaquetteParameter v) (degree i) (fun j => q.1 ⟨i,j⟩) *
                ∏ j, fermiPhase (q.1 ⟨i,j⟩).2 (q.1 ⟨i,j⟩).1
          else 0 else 0 := by
  let probe : Unit → Fin (2 * (m + 1)) → Leg := fun _ => w
  let F (q : PlaneTopContourDatum degree m) :=
    if planeTopContourDiameter q < d then if planeTopContourOutput q = w then
      (planeExternalSign (planeTopContourWick q) *
        planeConnectedPfaffian (planeCovariance 0 0) (planeTopContourWick q) w) *
        ∏ i, planeBare (plaquetteParameter v) (degree i) (fun j => q.1 ⟨i,j⟩) *
          ∏ j, fermiPhase (q.1 ⟨i,j⟩).2 (q.1 ⟨i,j⟩).1
    else 0 else 0
  have hzero (q : PlaneTopContourDatum degree m)
      (h : planeTopContourOutput q ∉ Set.range probe) : F q = 0 := by
    have hn : planeTopContourOutput q ≠ w := fun he => h ⟨(), he.symm⟩
    simp [F, hn]
  rw [planeTopContourRestore_tsum_of_supported probe (fun x y _ => Subsingleton.elim x y) F hzero,
    ← tsum_mul_left, planeTopClippedWickSector]
  let e : {D : PlaneWickDatum (s + 1) m // D.degree = degree} ≃
      Unit × {D : PlaneWickDatum (s + 1) m // D.degree = degree} :=
    { toFun := fun D => ((), D)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩, D⟩; rfl }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro D
  let q := planeTopContourRestore probe ((), D)
  have hq : planeTopContourOutput q = w := planeTopContourRestore_output probe _
  have hD : planeTopContourWick q = D.val := planeTopContourRestore_wick probe _
  have hd : planeTopContourDiameter q = planeTopInputDiameter D.val w := by
    rw [← hD, ← hq]
    simp [planeTopContourDiameter, planeTopInputDiameter, planeTopContourWick_restore]
  have hnon : ¬ (planeInternalSlots D.val).isEmpty := by
    intro he
    have hel := (planeSlots_perm_selected D.val).length_eq
    rw [List.isEmpty_iff_length_eq_zero] at he
    simp only [List.length_append, List.length_ofFn, he, add_zero] at hel
    rw [D.property] at hel
    exact (Nat.ne_of_lt hdegree) hel.symm
  change (if planeTopInputDiameter D.val w < d then _ else 0) = _ * F q
  simp only [F, hd, hq, ite_true]
  split_ifs
  · rw [planeWickTerm, ite_eq_right hnon, hD]
    obtain ⟨⟨p, e', T⟩, hp⟩ := D
    change p = degree at hp
    subst p
    let D₀ : PlaneWickDatum (s + 1) m := ⟨degree, e', T⟩
    have hleg : planeDatumLeg D₀ w = q.1 := rfl
    change _ * _ * _ * (∏ i, planeBare _ (degree i) (fun j => planeDatumLeg D₀ w ⟨i,j⟩) *
      ∏ j, fermiPhase (planeDatumLeg D₀ w ⟨i,j⟩).2 (planeDatumLeg D₀ w ⟨i,j⟩).1) = _
    simp only [hleg]
    ring
  · rw [mul_zero]

/-- On each positive fast sector, the clipped physical coefficient
is the signed boxed contour sum over the actual bare orientations. -/
theorem planeTopClippedWickSector_eq_shapeSelections {s m N : ℕ}
    (degree : Fin (s + 1) → ℕ) (v d : ℝ) (hv : v < 32) (hd : d ≤ N)
    (w : Fin (2 * (m + 1)) → Leg) (hw : (w 0).1 = 0)
    (hpos : ∀ i, 0 < degree i) (hdegree : 2 * (m + 1) < (planeSlots degree).length) :
    planeTopClippedWickSector degree v d w =
      (((2 * (m + 1)).factorial : ℂ)⁻¹ * ∏ j, (fermiPhase (w j).2 (w j).1)⁻¹) *
        ∑ b : Fin (s + 1) → Bool, (∏ i, planeTopBareShapeActivity v (degree i) (b i)) *
          ∑ x : Fin (s + 1) → ↥(topReadoutBox N), planeTopShapeBoxSelected
            (planeCovariance 0 0) (fun z => planeTopBareShapeOffset (degree z.1) (b z.1) z.2) w d x := by
  let C := planeCovariance 0 0
  let off (b : Fin (s + 1) → Bool) (z : PlaneSlot degree) :=
    planeTopBareShapeOffset (degree z.1) (b z.1) z.2
  let a (b : Fin (s + 1) → Bool) := ∏ i, planeTopBareShapeActivity v (degree i) (b i)
  let X (q : PlaneTopContourDatum degree m) :=
    planeExternalSign (planeTopContourWick q) * planeConnectedPfaffian C (planeTopContourWick q) w
  let R (q : PlaneTopContourDatum degree m) (b : Fin (s + 1) → Bool) :=
    ∏ i, planeTopRestoredBareContour (fun z => off b ⟨i,z⟩) 0 (fun j => q.1 ⟨i,j⟩)
  let F (b : Fin (s + 1) → Bool) (q : PlaneTopContourDatum degree m) :=
    if planeTopContourDiameter q < d then if planeTopContourOutput q = w then X q * R q b else 0
    else 0
  let G (q : PlaneTopContourDatum degree m) :=
    if planeTopContourDiameter q < d then if planeTopContourOutput q = w then
      X q * ∏ i, planeBare (plaquetteParameter v) (degree i) (fun j => q.1 ⟨i,j⟩) *
        ∏ j, fermiPhase (q.1 ⟨i,j⟩).2 (q.1 ⟨i,j⟩).1
    else 0 else 0
  rw [planeTopClippedWickSector_eq_restore degree v d w hdegree]
  change _ * (∑' q, G q) = _
  congr 1
  have hG (q : PlaneTopContourDatum degree m) : G q = ∑ b, a b * F b q := by
    by_cases hc : planeTopContourDiameter q < d
    · by_cases he : planeTopContourOutput q = w
      · simp only [G, F, ite_eq_left hc, ite_eq_left he, planeBare_restored_eq_shapeSum hv]
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.prod_mul_distrib]
        dsimp only [R, a, off]
        ring
      · simp [G, F, he]
    · simp [G, F, hc]
  simp_rw [hG]
  rw [Summable.tsum_finsetSum (fun b _ =>
    (summable_of_hasFiniteSupport (clippedRootedWord_support_finite w hw d
      (fun q => X q * R q b))).mul_left (a b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tsum_mul_left]
  congr 1
  have hC := planeCovariance_skew_of_norm_lt_one 0 (z := 0) (by simp)
  rw [← planeTopClippedShape_eq_boxSelections C hC (off b)
    (fun i => planeTopBareShapeOffset_zero _ _)
    (fun i => planeTopBareShapeOffset_injective_of_positive (hpos i) (b i)) w hw hd]
  apply tsum_congr
  intro q
  by_cases hc : planeTopContourDiameter q < d
  · by_cases he : planeTopContourOutput q = w <;> simp [X, R, hc, he]
  · simp [hc]

end TiltedIsing.Impl.Reference.GMT17Native
