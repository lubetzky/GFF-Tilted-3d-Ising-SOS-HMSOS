-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # The signed sampling sum at fixed continuum positions -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem ward_tsum_prod_eq {Y : Type*} :
    ∀ (n : ℕ) (F : Fin n → Y → ℂ),
      (∀ i, Summable fun y => ‖F i y‖) →
      (Summable fun y : Fin n → Y => ‖∏ i, F i (y i)‖) ∧
        (∑' y : Fin n → Y, ∏ i, F i (y i)) = ∏ i, ∑' a, F i a := by
  intro n
  induction n with
  | zero =>
      intro F hF
      simp
      exact Summable.of_finite
  | succ n ih =>
      intro F hF
      let e := Fin.consEquiv (fun _ : Fin (n+1) => Y)
      let A (y : Fin n → Y) := ∏ i, F i.succ (y i)
      obtain ⟨hA, hv⟩ := ih (fun i => F i.succ) (fun i => hF i.succ)
      have he (p : Y × (Fin n → Y)) : (∏ i, F i (e p i)) = F 0 p.1 * A p.2 := by
        rw [Fin.prod_univ_succ]
        rfl
      constructor
      · rw [← e.summable_iff]
        change Summable (fun p : Y × (Fin n → Y) => ‖∏ i, F i (e p i)‖)
        simp only [he]
        exact (hF 0).mul_norm hA
      · rw [← e.tsum_eq]
        simp only [he, Fin.prod_univ_succ]
        rw [← tsum_mul_tsum_of_summable_norm (hF 0) hA, hv]

/-- Multiplying the signed phases separates the common translation. -/
theorem o4WardSamplingPhase_prod_translate {n : ℕ} (q : Fin n → ℝ × ℝ)
    (u : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    (∏ i, o4WardSamplingPhase (q i) (z + u i)) =
      o4WardSamplingPhase (∑ i, q i) z * ∏ i, o4WardSamplingPhase (q i) (u i) := by
  simp only [o4WardSamplingPhase_add, Finset.prod_mul_distrib]
  congr 1
  simp only [o4WardSamplingPhase, ← Complex.exp_sum, ← Finset.mul_sum,
    ← Complex.ofReal_sum]
  congr 2
  simp only [momentumPairing, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_add_distrib]

/-- The anchored parameterization restores the zero slot explicitly. -/
theorem o4Ward_anchoredTuple_apply {n : ℕ} (y : Fin n → ℤ × ℤ) (i : Fin (n+1)) :
    ((referencePlanar_anchoredEquiv n) y).val i =
      Fin.cons (α := fun _ : Fin (n+1) => ℤ × ℤ) 0 y i := by
  rfl

/-- With the first leg pinned, the sum of all other sampled legs
returns their continuum phases. At zero total transfer the phase at
the anchor is the opposite of the common translation phase. -/
theorem o4Ward_f54Sampling_tuple_filter_of_tail
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i : Fin n, ‖q i.succ‖ ≤ Real.pi) (hzero : ∑ i, q i = 0)
    (z : ℝ × ℝ) (u : Fin (n+1) → ℝ × ℝ) (hu : u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    let F (y : RGAnchoredPositionTuple n) :=
      ∏ i, k (z + u i - rgIntegerDisplacement (y.val i)) *
        o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    (∑' y, F y) =
      ((∏ i : Fin n, jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q i.succ)) *
        (k z * o4WardSamplingPhase (-q 0) z)) *
        ∏ i, o4WardSamplingPhase (q i) (u i) := by
  intro k F
  let e := referencePlanar_anchoredEquiv n
  let A (i : Fin n) (a : ℤ × ℤ) := k (z + u i.succ - rgIntegerDisplacement a) *
    o4WardSamplingPhase (q i.succ) (rgIntegerDisplacement a)
  have hsite : rgIntegerDisplacement (0 : ℤ × ℤ) = 0 := by
    ext <;> simp [rgIntegerDisplacement]
  have hphase0 (v : ℝ × ℝ) : o4WardSamplingPhase v 0 = 1 := by
    simp [o4WardSamplingPhase, momentumPairing]
  have he (y : Fin n → ℤ × ℤ) : F (e y) = k z * ∏ i, A i (y i) := by
    simp only [F, e, o4Ward_anchoredTuple_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hu, hsite, hphase0,
      add_zero, sub_zero, mul_one, A]
  obtain ⟨C, hC, hrow⟩ := o4Ward_f54Sampling_row_bound
  have hs (i : Fin n) : Summable (fun y => ‖A i y‖) := by
    apply Summable.of_enorm
    have he' (a : ℤ × ℤ) : ‖‖A i a‖‖ₑ = ‖k (z + u i.succ-rgIntegerDisplacement a)‖ₑ := by
      simp [← ofReal_norm, A, norm_mul, o4WardSamplingPhase_norm, abs_norm]
    simp_rw [he']
    exact ne_top_of_le_ne_top hC ((hrow D j).1 (z+u i.succ))
  have hTail : (∑ i : Fin n, q i.succ) = -(q 0) := by
    rw [Fin.sum_univ_succ] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  rw [← e.tsum_eq]
  simp only [he, tsum_mul_left, (ward_tsum_prod_eq n A hs).2]
  have hA (i : Fin n) : ∑' a, A i a =
      jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q i.succ) *
        o4WardSamplingPhase (q i.succ) (z+u i.succ) :=
    (o4Ward_f54Sampling_planeWave_filter D j _ _ (hq i)).tsum_eq
  simp only [hA, Finset.prod_mul_distrib, o4WardSamplingPhase_prod_translate, hTail]
  have hphase (v : Fin (n+1) → ℂ) (h : v 0 = 1) : (∏ i, v i) = ∏ i : Fin n, v i.succ := by
    rw [Fin.prod_univ_succ, h, one_mul]
  rw [hphase (fun i => o4WardSamplingPhase (q i) (u i)) (by rw [hu, hphase0])]
  ring

/-- The zero-transfer tuple identity on the central momentum square. -/
theorem o4Ward_f54Sampling_tuple_filter
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ Real.pi) (hzero : ∑ i, q i = 0)
    (z : ℝ × ℝ) (u : Fin (n+1) → ℝ × ℝ) (hu : u 0 = 0) :
    let k := (jetF54SamplingKernel D).kernel D.shell j
    let F (y : RGAnchoredPositionTuple n) :=
      ∏ i, k (z + u i - rgIntegerDisplacement (y.val i)) *
        o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    (∑' y, F y) =
      ((∏ i : Fin n, jetCircularSamplingCutoff (jetEnlargedSamplingRadius D j) (q i.succ)) *
        (k z * o4WardSamplingPhase (-q 0) z)) *
        ∏ i, o4WardSamplingPhase (q i) (u i) :=
  o4Ward_f54Sampling_tuple_filter_of_tail D j n q (fun i => hq i.succ) hzero z u hu

end TiltedIsing.Impl.RG
