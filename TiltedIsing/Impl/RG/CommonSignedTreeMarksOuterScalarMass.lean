-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPositiveActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSourceMultiplicity
import Mathlib.Tactic

/-! # Anchored bound for the scalar from the outer integration -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3 Weak51
open scoped ENNReal NNReal BigOperators

/-- The based outer UV scalar costs one positive-order seed activity.
Both endpoints of every source mark are available as roots, even
though this scalar has no field positions. -/
theorem outerScalarMass_le_of_markedNorm
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : Pos) {ρ R : ℝ≥0} (hR : 0 < R) (hρ : ρ ≤ R)
    (root : FieldOccurrence) :
    (∑' (m : ℕ) (e : Fin m → CoefficientRgEdge),
      let μ := counts e
      let S := firstBulkSourceMarkedSupport ∅ μ
      if m ≠ 0 ∧ root ∈ S then ENNReal.ofReal
        (‖w ∅ μ * ((∏ b ∈ μ.support, (((μ b).factorial : ℂ))) / (m.factorial : ℂ))‖ *
          (ρ : ℝ) ^ m * Real.exp (a.val * anchoredTreeLength S)) else 0) ≤
      ENNReal.ofReal ((ρ : ℝ) / R) * firstBulkSourceMarkedNorm w a c R := by
  classical
  let f (μ : FirstBulkSourceMultiIndex) :=
    let S := firstBulkSourceMarkedSupport ∅ μ
    if μ ≠ 0 ∧ root ∈ S then ENNReal.ofReal
      (‖w ∅ μ‖ * (ρ : ℝ) ^ firstBulkSourceDegree μ *
        Real.exp (a.val * anchoredTreeLength S)) else 0
  have hdegree {m : ℕ} (e : Fin m → CoefficientRgEdge) : firstBulkSourceDegree (counts e) = m := by
    change (↑(List.ofFn e) : Multiset CoefficientRgEdge).toFinsupp.sum (fun _ => id) = m
    rw [Multiset.toFinsupp_sum_eq]
    simp
  have hrow (m : ℕ) (e : Fin m → CoefficientRgEdge) :
      let μ := counts e
      let S := firstBulkSourceMarkedSupport ∅ μ
      (if m ≠ 0 ∧ root ∈ S then ENNReal.ofReal
        (‖w ∅ μ * ((∏ b ∈ μ.support, (((μ b).factorial : ℂ))) / (m.factorial : ℂ))‖ *
          (ρ : ℝ) ^ m * Real.exp (a.val * anchoredTreeLength S)) else 0) =
      ENNReal.ofReal ((∏ b ∈ μ.support, ((μ b).factorial : ℝ)) / (m.factorial : ℝ)) * f μ := by
    dsimp only
    have hne : m ≠ 0 ↔ counts e ≠ 0 := by
      refine ⟨fun h hz => h ((hdegree e).symm.trans ?_),
        fun h => fun hz => (firstBulkSourceDegree_pos h).ne' ((hdegree e).trans hz)⟩
      simp only [hz, firstBulkSourceDegree_zero]
    by_cases h : m ≠ 0 ∧ root ∈ firstBulkSourceMarkedSupport ∅ (counts e)
    · have h' : counts e ≠ 0 ∧ root ∈ firstBulkSourceMarkedSupport ∅ (counts e) :=        ⟨hne.mp h.1, h.2⟩
      simp only [f, ite_eq_left h, ite_eq_left h', hdegree, norm_mul, norm_div, norm_prod,
        Complex.norm_natCast]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · have h' : ¬ (counts e ≠ 0 ∧ root ∈ firstBulkSourceMarkedSupport ∅ (counts e)) :=
        fun hz => h ⟨hne.mpr hz.1, hz.2⟩
      simp [f, h, h']
  calc
    _ = ∑' m : ℕ, ∑' μ : FirstBulkSourceMultiIndex,
        if firstBulkSourceDegree μ = m then f μ else 0 := by
      apply tsum_congr
      intro m
      simp_rw [hrow m]
      exact tsum_sourceMultiplicity_factorial m f
    _ = ∑' μ, f μ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro μ
      rw [tsum_eq_single (firstBulkSourceDegree μ) _]
      · simp
      · intro m hm
        exact ite_eq_right (Ne.symm hm)
    _ ≤ _ := by
      apply le_trans _ (positiveSeedMass_le_of_markedNorm w a c hR hρ root)
      simpa only [f, Finset.card_empty, pow_zero, mul_one] using
        (ENNReal.le_tsum (f := fun S : Finset FieldOccurrence => ∑' m : FirstBulkSourceMultiIndex,
          if m ≠ 0 ∧ root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
            (‖w S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
              Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0) ∅)

/-- Specialize the outer scalar estimate to the based coefficient of
the same matched member as `uv`, before adding its vacuum correction. -/
theorem outerScalarMass_le_of_seed
    {F : Weak51.Family} {β x y d B : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {ρ R : ℝ≥0} (hR : 0 < R) (hρ : ρ ≤ R) (hSeed : Seed T B R)
    (root : FieldOccurrence) :
    (∑' (m : ℕ) (e : Fin m → CoefficientRgEdge),
      let μ := counts e
      let S := firstBulkSourceMarkedSupport ∅ μ
      if m ≠ 0 ∧ root ∈ S then ENNReal.ofReal
        (‖T.bulk ∅ μ * ((∏ b ∈ μ.support, (((μ b).factorial : ℂ))) / (m.factorial : ℂ))‖ *
          (ρ : ℝ) ^ m * Real.exp (T.spatialWeight.val * anchoredTreeLength S)) else 0) ≤
      ENNReal.ofReal ((d / (R : ℝ) + B) * (ρ : ℝ)) := by
  refine (outerScalarMass_le_of_markedNorm T.bulk T.spatialWeight T.fieldWeight
    hR hρ root).trans ?_
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine (mul_le_mul_of_nonneg_left (hSeed.1 R le_rfl) bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ : ℝ) / R)]
  congr 1
  field_simp

end TiltedIsing.Impl.RG.P188
