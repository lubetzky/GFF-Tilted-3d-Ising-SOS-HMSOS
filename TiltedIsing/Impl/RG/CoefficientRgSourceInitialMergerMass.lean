-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialOffsetMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerWeight
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletTreeLength
import Mathlib.Tactic

/-! # Initial sourced child in the shell merger weight -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal NNReal

private theorem sqrt_initialChildDiameter_le_markedTreeLength
    (k n : ℕ) (α : Fin (k + 1) → Fin 4) (x : Fin (k + 1) → ℤ × ℤ)
    (e : Fin n → CoefficientRgEdge) :
    let μ := (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp
    let S := Finset.univ.image (initialEndpoint_originalTuple α x)
    let X := Set.range (fun i => rgIntegerDisplacement (-x i)) ∪
      Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1))
    Real.sqrt (Metric.diam X) ≤ anchoredTreeLength (firstBulkSourceMarkedSupport S μ) := by
  classical
  intro μ S X
  let T := firstBulkSourceMarkedSupport S μ
  have hfield (i : Fin (k + 1)) : initialEndpoint_originalTuple α x i ∈ T :=
    (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hsource (j : Fin n) : firstTreePlanarOccurrence (blackVertex (e j).1) ∈ T := by
    have hμ : μ (e j) ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Multiset.toFinsupp_support]
      exact Multiset.mem_toFinset.mpr (by simpa only [Multiset.mem_coe, List.mem_ofFn] using
        (show ∃ i, e i = e j from ⟨j, rfl⟩))
    exact (mem_firstBulkSourceMarkedSupport _ _ _).mpr
      (Or.inr ⟨e j, hμ, by simp [firstBulkSourceEdgeOccurrences]⟩)
  have hcover (y : ℝ × ℝ) (hy : y ∈ X) : ∃ v ∈ T, y = -rgIntegerDisplacement v.2 := by
    rcases hy with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨_, hfield i, by
        ext <;> simp [rgIntegerDisplacement, initialEndpoint_originalTuple]⟩
    · exact ⟨_, hsource j, by
        ext <;> simp [rgIntegerDisplacement, firstTreePlanarOccurrence, blackVertex,
          selectedPatchFourierCoord]⟩
  have hT : 0 ≤ anchoredTreeLength T :=
    (Real.sqrt_nonneg _).trans (sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength
      (hfield 0) (hfield 0))
  apply (Real.sqrt_le_left hT).mpr
  apply Metric.diam_le_of_forall_dist_le (sq_nonneg _)
  intro y hy z hz
  obtain ⟨v, hv, rfl⟩ := hcover y hy
  obtain ⟨u, hu, rfl⟩ := hcover z hz
  let d₁ : ℝ := ((v.2.1 - u.2.1 : ℤ) : ℝ)
  let d₂ : ℝ := ((v.2.2 - u.2.2 : ℤ) : ℝ)
  have hgeom := (Real.sqrt_le_left hT).mp
    (sqrt_sourceOccurrenceSeparation_le_anchoredTreeLength hv hu)
  apply le_trans _ hgeom
  rw [dist_eq_norm, neg_sub_neg, norm_sub_rev (rgIntegerDisplacement u.2) (rgIntegerDisplacement v.2)]
  change max ‖(v.2.1 : ℝ) - (u.2.1 : ℝ)‖ ‖(v.2.2 : ℝ) - (u.2.2 : ℝ)‖ ≤
    Real.sqrt (d₁ ^ 2 + d₂ ^ 2)
  simp only [← Int.cast_sub, Real.norm_eq_abs]
  exact max_le
    ((Real.le_sqrt (abs_nonneg d₁) (by positivity)).mpr
      (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg d₂)))
    ((Real.le_sqrt (abs_nonneg d₂) (by positivity)).mpr
      (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg d₁)))

/-- The marked initial norm pays for the diameter weight used by a
positive-scale shell channel. The fields are ordered and one field is
pinned, while both positions and types of source labels are summed.
The chart positions of the field and source anchors use the same
reflection. The degree and convergence costs are explicit
(the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgFirstStepSourceField_rootedMergerMass_le_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k n : ℕ) (root : ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hscale : κ * Real.sqrt s ≤ a.val) :
    let cost := ENNReal.ofReal (min 1 c.val ^ (k + 1) * (ρ : ℝ) ^ n)
    (∑' α : Fin (k + 1) → Fin 4, ∑' x : Fin (k + 1) → ℤ × ℤ,
      if x 0 = root then ∑' e : Fin n → CoefficientRgEdge,
        let X := Set.range (fun i => rgIntegerDisplacement (-x i)) ∪
          Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1))
        ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * Metric.diam X))) *
          ENNReal.ofReal ‖coefficientRgSourceTupleReadout
            (fun F A => coefficientRgFirstStepSourceField w p (F := F) A (k + 1)
              (fun i => (α i, JetMultiIndex.zero)) (-x)) e‖
      else 0) ≤
      cost⁻¹ * ((2 : ℝ≥0∞) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ≥0∞) *
        (4 * firstBulkSourceMarkedNorm w a c ρ)) := by
  classical
  intro cost
  have hcost : cost ≠ 0 := (ENNReal.ofReal_pos.mpr
    (mul_pos (pow_pos (lt_min one_pos c.property) _) (pow_pos (by exact_mod_cast hρ) _))).ne'
  have htop : cost ≠ ∞ := ENNReal.ofReal_ne_top
  have hweight (α : Fin (k + 1) → Fin 4) (x : Fin (k + 1) → ℤ × ℤ)
      (e : Fin n → CoefficientRgEdge) :
      let μ := (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp
      let S := Finset.univ.image (initialEndpoint_originalTuple α x)
      let X := Set.range (fun i => rgIntegerDisplacement (-x i)) ∪
        Set.range (fun j => rgIntegerDisplacement (selectedPatchFourierCoord (e j).1))
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * Metric.diam X))) ≤ cost⁻¹ *
        ENNReal.ofReal (c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) := by
    intro μ S X
    have hdegree : firstBulkSourceDegree μ = n := by
      change μ.sum (fun _ => id) = n
      rw [← Finsupp.card_toMultiset]
      simp [μ, Multiset.toFinsupp_toMultiset]
    have hcard : S.card ≤ k + 1 := Finset.card_image_le.trans_eq (by simp)
    have hc : min 1 c.val ^ (k + 1) ≤ c.val ^ S.card :=
      (pow_le_pow_of_le_one (le_min zero_le_one c.property.le) (min_le_left _ _) hcard).trans
        (pow_le_pow_left₀ (le_min zero_le_one c.property.le) (min_le_right _ _) _)
    have hd := sqrt_initialChildDiameter_le_markedTreeLength k n α x e
    have he : Real.exp (κ * Real.sqrt (s * Metric.diam X)) ≤
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) := by
      apply Real.exp_le_exp.mpr
      rw [Real.sqrt_mul hs, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hd (mul_nonneg hκ (Real.sqrt_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hscale ((Real.sqrt_nonneg _).trans hd))
    have hmul : cost * ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * Metric.diam X))) ≤
        ENNReal.ofReal (c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree μ *
          Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ))) := by
      dsimp only [cost]
      rw [← ENNReal.ofReal_mul (by positivity [c.property]), hdegree]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul
        (mul_le_mul_of_nonneg_right hc (by positivity)) he (by positivity) (by positivity [c.property]))
    calc
      _ = cost⁻¹ * (cost * ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * Metric.diam X)))) :=
        (ENNReal.inv_mul_cancel_left hcost htop).symm
      _ ≤ _ := mul_le_mul' le_rfl hmul
  apply le_trans _ (mul_le_mul' le_rfl
    (coefficientRgFirstStepSourceField_rootedOffsetMass_le_of_markedNorm w a c ρ hρ h p k n root))
  simp only [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro α
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x 0 = root
  · simp only [hx, ite_true, ← ENNReal.tsum_mul_left, ← mul_assoc]
    exact ENNReal.tsum_le_tsum (fun e => mul_le_mul' (hweight α x e) le_rfl)
  · simp [hx]

end TiltedIsing.Impl.RG

end
