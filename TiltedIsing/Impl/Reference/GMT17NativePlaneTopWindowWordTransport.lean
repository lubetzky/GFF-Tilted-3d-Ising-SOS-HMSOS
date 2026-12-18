-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowDegreeSum
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShapeSum
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowSector
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowPlaquetteCarry
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowBareExpansion
import TiltedIsing.Impl.Reference.GMT17NativePlaneBareReadout
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Exact clipped transport of the two rooted plane coefficients -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

private theorem length_planeSlots (s : ℕ) (degree : Fin s → ℕ) :
    (planeSlots degree).length = ∑ i, 2 * (degree i + 1) := by
  simp only [planeSlots, List.length_flatMap, List.map_map, List.length_map, List.length_finRange]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ, List.map_map]
    exact congrArg (fun n => 2 * (degree 0 + 1) + n) (ih (degree ∘ Fin.succ))

private theorem planeBareQuarticKernel_word_mem_box_of_root_zero {N : ℕ}
    (hN : 0 < N) (v : ℝ) (w : Fin 4 → Leg) (hw : (w 0).1 = 0)
    (hK : planeBareQuarticKernel v w ≠ 0) : ∀ j, (w j).1 ∈ topReadoutBox N := by
  have hdiff : ∀ i j : Fin 4, |(plaquetteOffset i - plaquetteOffset j).1| ≤ (1 : ℤ) ∧
      |(plaquetteOffset i - plaquetteOffset j).2| ≤ (1 : ℤ) := by decide
  obtain ⟨i, hi⟩ : ∃ i : Fin 4,
      planeBareWordKernel (fun j => (w 0).1 - plaquetteOffset i + plaquetteOffset j) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hK (by simp [planeBareQuarticKernel, h])
  obtain ⟨σ, hσ⟩ := planeBareWordKernel_exists_perm_of_ne_zero hi
  intro j
  rw [← hσ j, hw, zero_sub, add_comm, ← sub_eq_add_neg]
  exact (mem_topReadoutBox N _).mpr ⟨(hdiff (σ j) i).1.trans (by exact_mod_cast hN),
    (hdiff (σ j) i).2.trans (by exact_mod_cast hN)⟩

private theorem topReadoutBox_mem_of_rooted_clipped_shape {m N : ℕ} {d : ℝ} {α : Type*}
    (p : α → Position) (e : Fin (2 * (m + 1)) ↪ α)
    (w : Fin (2 * (m + 1)) → Leg) (hw : (w 0).1 = 0) (hd : d ≤ N)
    (hc : Metric.diam (Set.range (realPosition ∘ p)) < d)
    (hu : ∀ j, p (e j) = (w j).1) (j : Fin (2 * (m + 1)))
    (hDist : dist (realPosition (p (e j))) (realPosition (p (e 0))) ≤
      Metric.diam (Set.range (realPosition ∘ p))) :
    p (e j) ∈ topReadoutBox N := by
  have hzero : realPosition (p (e 0)) = 0 := by simp [hu 0, hw, realPosition]
  rw [hzero, dist_zero_right] at hDist
  have hNorm := (hDist.trans hc.le).trans hd
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hNorm
  simp only [realPosition, ← Int.cast_abs, ← Int.cast_natCast (R := ℝ), Int.cast_le] at hNorm
  exact (mem_topReadoutBox N _).mpr hNorm

private theorem planeTopClippedWickSector_eq_zero_of_no_fast {s m : ℕ}
    (degree : Fin (s + 1) → ℕ) (v d : ℝ) (w : Fin (2 * (m + 1)) → Leg)
    (hdegree : (planeSlots degree).length ≤ 2 * (m + 1)) :
    planeTopClippedWickSector degree v d w = 0 := by
  have h (D : {D : PlaneWickDatum (s + 1) m // D.degree = degree}) :
      planeWickTerm (planeCovariance 0 0) (planeBare (plaquetteParameter v)) w D.val = 0 := by
    have hel := (planeSlots_perm_selected D.val).length_eq
    simp only [List.length_append, List.length_ofFn] at hel
    have he : (planeSlots D.val.degree).length = (planeSlots degree).length :=
      congrArg (fun k => (planeSlots k).length) D.property
    have hz : (planeInternalSlots D.val).length = 0 := by omega
    simp only [planeWickTerm, List.isEmpty_iff_length_eq_zero.mpr hz, ite_true]
  simp only [planeTopClippedWickSector, h, ite_self, tsum_zero]

/-- After restoring the output phases, the ordered contour coefficient
is exactly the clipped plane fast coefficient and its bare carry. -/
theorem topBoxPlaneClippedWord_eq_plane {s m N : ℕ} (hm : m ≤ 1) (v : ℝ) (hv : v < 32)
    {d : ℝ} (hd : d ≤ N) (hd₂ : 2 < d) (w : Fin (2 * (m + 1)) → Leg) (hw : (w 0).1 = 0) :
    topBoxPlaneClippedWord (m := m + 1) N v d s w =
      (∏ j, fermiPhase (w j).2 (w j).1) *
        (((s + 1).factorial : ℂ)⁻¹ *
          (∑' D : PlaneWickDatum (s + 1) m, if planeTopInputDiameter D w < d then
            planeWickTerm (planeCovariance 0 0) (planeBare (plaquetteParameter v)) w D else 0) +
          if s = 0 then planeBare (plaquetteParameter v) m w else 0) := by
  have hN : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  rw [topBoxPlaneClippedWord_eq_shape_sum v d hN (by linarith),
    planeTopClippedWord_eq_bounded_sectors hN hd v w hw]
  let K := Fin (s + 1) → Fin (2 * N)
  let deg (k : K) (i : Fin (s + 1)) := (k i).val + 1
  let A (k : K) := ∑ b : Fin (s + 1) → Bool,
    (∏ i, planeTopBareShapeActivity v (deg k i) (b i)) *
      ∑ x : Fin (s + 1) → ↥(topReadoutBox N), planeTopShapeBoxSelected (planeCovariance 0 0)
        (fun z => planeTopBareShapeOffset (deg k z.1) (b z.1) z.2) w d x
  let W (k : K) := planeTopClippedWickSector (deg k) v d w
  let c := (((2 * (m + 1)).factorial : ℂ)⁻¹ * ((s + 1).factorial : ℂ)⁻¹)
  let P := ∏ j, fermiPhase (w j).2 (w j).1
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => Complex.exp_ne_zero _)
  change c * (∑ k, A k) = P * (((s + 1).factorial : ℂ)⁻¹ * (∑ k, W k) + _)
  have hmatch (k : K) (h : 2 * (m + 1) < (planeSlots (deg k)).length) :
      c * A k = P * (((s + 1).factorial : ℂ)⁻¹ * W k) := by
    have H := planeTopClippedWickSector_eq_shapeSelections (deg k) v d hv hd w hw
      (fun i => Nat.succ_pos _) h
    change W k = (((2 * (m + 1)).factorial : ℂ)⁻¹ *
      (∏ j, (fermiPhase (w j).2 (w j).1)⁻¹)) * A k at H
    rw [Finset.prod_inv_distrib] at H
    change W k = (((2 * (m + 1)).factorial : ℂ)⁻¹ * P⁻¹) * A k at H
    rw [H]
    dsimp only [c]
    field_simp
  have hlength (k : K) : 4 * (s + 1) ≤ (planeSlots (deg k)).length := by
    rw [length_planeSlots]
    calc
      _ = ∑ _ : Fin (s + 1), (4 : ℕ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by dsimp [deg]; omega
  by_cases hcases : s = 0 ∧ m = 1
  · obtain ⟨rfl, rfl⟩ := hcases
    let z : K := fun _ => ⟨0, by omega⟩
    have hz (k : K) (hk : k ≠ z) : 4 < (planeSlots (deg k)).length := by
      rw [length_planeSlots, Fin.sum_univ_one]
      have he : (k 0).val ≠ 0 := by
        intro he
        apply hk
        funext i
        change Fin 1 at i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact Fin.ext he
      dsimp only [deg]
      omega
    have hW : W z = 0 := by
      apply planeTopClippedWickSector_eq_zero_of_no_fast
      rw [length_planeSlots, Fin.sum_univ_one]
    have hcarry : c * A z = P * planeBare (plaquetteParameter v) 1 w := by
      have hb : (∀ j, (w j).1 ∈ topReadoutBox N) →
          c * A z = P * planeBare (plaquetteParameter v) 1 w := by
        intro hb
        have hA : A z = (2 * plaquetteActivity v) *
            ∑ x : Fin 1 → ↥(topReadoutBox N), planeTopShapeBoxSelected (s := 0) (m := 1)
              (degree := fun _ => 1) (planeCovariance 0 0) (fun b => plaquetteOffset b.2) w d x := by
          unfold A
          rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
          simp [deg, z, planeTopBareShapeActivity, planeTopBareShapeOffset]
        rw [hA]
        have hc : c = ((4 : ℕ).factorial : ℂ)⁻¹ := by norm_num [c]
        rw [hc, mul_left_comm, Finset.mul_sum]
        simp_rw [planeTopShapeBoxSelected_plaquette_carry _ w hd₂]
        let e := Equiv.funUnique (Fin 1) ↥(topReadoutBox N)
        have he (x : ↥(topReadoutBox N)) : e.symm x 0 = x := e.apply_symm_apply x
        rw [← e.symm.sum_comp]
        simp only [he, ← Finset.sum_mul]
        rw [Finset.sum_coe_sort (topReadoutBox N)
          (fun x => planeBareWordKernel (fun j => x + plaquetteOffset j) w)]
        rw [planeBare, bareCoordinate_plaquetteParameter hv, planeBareQuarticKernel_eq_boxStarts v w hb]
        dsimp only [P]
        ring
      by_cases hbox : ∀ j, (w j).1 ∈ topReadoutBox N
      · exact hb hbox
      · have hB : planeBare (plaquetteParameter v) 1 w = 0 := by
          by_contra hn
          have hK : planeBareQuarticKernel v w ≠ 0 := by
            simpa only [planeBare, bareCoordinate_plaquetteParameter hv] using hn
          exact hbox (planeBareQuarticKernel_word_mem_box_of_root_zero hN v w hw hK)
        have hA : A z = 0 := by
          unfold A
          apply Finset.sum_eq_zero
          intro b _
          apply mul_eq_zero_of_right
          apply Finset.sum_eq_zero
          intro x _
          unfold planeTopShapeBoxSelected
          dsimp only
          split_ifs with hc
          · apply Finset.sum_eq_zero
            intro u _
            apply ite_eq_right
            intro hu
            apply hbox
            intro j
            rw [← hu j]
            have hdist := Metric.dist_le_diam_of_mem
              (Set.finite_range
                (realPosition ∘ fun b' : PlaneSlot (deg z) =>
                  (x b'.1).val + planeTopBareShapeOffset (deg z b'.1) (b b'.1) b'.2)).isBounded
              (Set.mem_range_self (u.1 j)) (Set.mem_range_self (u.1 0))
            exact topReadoutBox_mem_of_rooted_clipped_shape _ u.1 w hw hd hc hu j hdist
          · rfl
        simp [hA, hB]
    simp only [ite_true]
    rw [mul_add, Finset.mul_sum]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z), ← Finset.sum_erase_add _ _ (Finset.mem_univ z)]
    rw [hW, mul_zero, mul_zero, add_zero, hcarry]
    congr 1
    exact Finset.sum_congr rfl fun k hk => hmatch k (hz k (Finset.ne_of_mem_erase hk))
  · have hfast (k : K) : 2 * (m + 1) < (planeSlots (deg k)).length := by
      have := hlength k
      omega
    have hbare : (if s = 0 then planeBare (plaquetteParameter v) m w else 0) = 0 := by
      by_cases hs : s = 0
      · have hm' : m = 0 := by omega
        subst m
        rw [ite_eq_left hs]
        rfl
      · exact ite_eq_right hs
    rw [hbare, add_zero, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hmatch k (hfast k)

end TiltedIsing.Impl.Reference.GMT17Native
