-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Ordered simplex integrals

The ordered parameter domains in the Taylor forest expansion (source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`])
are the simplices `0 ≤ hₙ ≤ ⋯ ≤ h₁ ≤ t`. Their Bochner integrals are the nested
interval integrals used by the component-merging algorithm.
-/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The closed decreasing simplex, including the zero-dimensional simplex. -/
@[expose] def forestOrderedSimplex : (n : ℕ) → ℝ → Set (Fin n → ℝ)
  | 0, _ => Set.univ
  | n + 1, t => {h | h 0 ∈ Set.Icc 0 t ∧
      (fun i : Fin n => h i.succ) ∈ forestOrderedSimplex n (h 0)}

lemma isClosed_forestOrderedSimplex_relation (n : ℕ) :
    IsClosed {z : ℝ × (Fin n → ℝ) | z.2 ∈ forestOrderedSimplex n z.1} := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih =>
    change IsClosed ({z : ℝ × (Fin (n + 1) → ℝ) | 0 ≤ z.2 0} ∩
      {z | z.2 0 ≤ z.1} ∩
      {z | (fun i : Fin n => z.2 i.succ) ∈ forestOrderedSimplex n (z.2 0)})
    exact ((isClosed_le continuous_const ((continuous_apply 0).comp continuous_snd)).inter
      (isClosed_le ((continuous_apply 0).comp continuous_snd) continuous_fst)).inter
      (ih.preimage (((continuous_apply 0).comp continuous_snd).prodMk
        (continuous_pi fun i : Fin n => (continuous_apply i.succ).comp continuous_snd)))

theorem isClosed_forestOrderedSimplex (n : ℕ) (t : ℝ) :
    IsClosed (forestOrderedSimplex n t) :=
  (isClosed_forestOrderedSimplex_relation n).preimage (continuous_const.prodMk continuous_id)

lemma forestOrderedSimplex_subset_cube (n : ℕ) (t : ℝ) :
    forestOrderedSimplex n t ⊆ Set.Icc (fun _ => 0) (fun _ => t) := by
  induction n generalizing t with
  | zero => intro h _; constructor <;> intro i <;> exact Fin.elim0 i
  | succ n ih =>
    intro h hh
    have ht := ih (h 0) hh.2
    constructor
    · intro i
      exact Fin.cases hh.1.1 (fun j => ht.1 j) i
    · intro i
      exact Fin.cases hh.1.2 (fun j => (ht.2 j).trans hh.1.2) i

theorem isCompact_forestOrderedSimplex (n : ℕ) (t : ℝ) :
    IsCompact (forestOrderedSimplex n t) :=
  isCompact_Icc.of_isClosed_subset (isClosed_forestOrderedSimplex n t)
    (forestOrderedSimplex_subset_cube n t)

/-- A coordinate description of the simplex, independent of its recursive
definition. -/
theorem mem_forestOrderedSimplex_iff (n : ℕ) (t : ℝ) (h : Fin n → ℝ) :
    h ∈ forestOrderedSimplex n t ↔
      (∀ i, 0 ≤ h i) ∧ (∀ i, h i ≤ t) ∧ Antitone h := by
  induction n generalizing t with
  | zero => simp [forestOrderedSimplex, Antitone]
  | succ n ih =>
    constructor
    · intro hh
      have hc := forestOrderedSimplex_subset_cube (n + 1) t hh
      refine ⟨hc.1, hc.2, ?_⟩
      have htail := (ih (h 0) (fun i => h i.succ)).mp hh.2
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · intro _
        exact Fin.cases le_rfl (fun j => htail.2.1 j) j
      · refine Fin.cases ?_ (fun j hij => htail.2.2 (Fin.succ_le_succ_iff.mp hij)) j
        intro hij
        exact False.elim (Nat.not_succ_le_zero i.val hij)
    · rintro ⟨hlow, hupp, hanti⟩
      refine ⟨⟨hlow 0, hupp 0⟩, (ih (h 0) (fun i => h i.succ)).mpr ?_⟩
      exact ⟨fun i => hlow i.succ, fun i => hanti (Fin.zero_le _),
        fun i j hij => hanti (Fin.succ_le_succ_iff.mpr hij)⟩

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Nested integration in decreasing coordinate order. -/
@[expose] noncomputable def forestNestedIntegral :
    (n : ℕ) → ℝ → ((Fin n → ℝ) → B) → B
  | 0, _, f => f (fun i => Fin.elim0 i)
  | n + 1, t, f => ∫ s in (0 : ℝ)..t,
      forestNestedIntegral n s (fun h => f (Fin.cons s h))

theorem integral_forestOrderedSimplex_succ {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (f : (Fin (n + 1) → ℝ) → B) (hf : Continuous f) :
    (∫ h in forestOrderedSimplex (n + 1) t, f h) =
      ∫ s in (0 : ℝ)..t, ∫ h in forestOrderedSimplex n s, f (Fin.cons s h) := by
  let S := forestOrderedSimplex (n + 1) t
  have hS : MeasurableSet S := (isClosed_forestOrderedSimplex _ _).measurableSet
  have hi : Integrable (S.indicator f) :=
    (integrable_indicator_iff hS).mpr
      (hf.continuousOn.integrableOn_compact (isCompact_forestOrderedSimplex _ _))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hcomp (z : ℝ × (Fin n → ℝ)) : e z = Fin.cons z.1 z.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [← integral_indicator hS, ← he.integral_comp']
  change (∫ x : ℝ × (Fin n → ℝ), S.indicator f (e x) ∂(volume.prod volume)) = _
  rw [integral_prod (fun x : ℝ × (Fin n → ℝ) => S.indicator f (e x))
    (he.integrable_comp_of_integrable hi)]
  simp_rw [hcomp]
  have heq (s : ℝ) : (∫ h : Fin n → ℝ, S.indicator f (Fin.cons s h)) =
      (Set.Icc (0 : ℝ) t).indicator
        (fun s => ∫ h in forestOrderedSimplex n s, f (Fin.cons s h)) s := by
    have hmem (h : Fin n → ℝ) : Fin.cons s h ∈ S ↔
        s ∈ Set.Icc (0 : ℝ) t ∧ h ∈ forestOrderedSimplex n s := by
      simp only [S, forestOrderedSimplex, Set.mem_ofPred_eq, Fin.cons_zero, Fin.cons_succ]
    by_cases hs : s ∈ Set.Icc (0 : ℝ) t
    · rw [Set.indicator_of_mem hs, ← integral_indicator
        (isClosed_forestOrderedSimplex n s).measurableSet]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun h => by
        simp only [Set.indicator_apply, hmem, hs, true_and]
    · simp only [Set.indicator_apply, hmem, hs, false_and, ite_false, integral_zero]
  simp_rw [heq]
  rw [integral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

/-- The simplex integral equals the nested interval integral, in every dimension. -/
theorem integral_forestOrderedSimplex_eq_nested (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : (Fin n → ℝ) → B) (hf : Continuous f) :
    (∫ h in forestOrderedSimplex n t, f h) = forestNestedIntegral n t f := by
  induction n generalizing t with
  | zero =>
    simp only [forestOrderedSimplex, forestNestedIntegral, Measure.restrict_univ]
    rw [Measure.volume_pi_eq_dirac (fun i : Fin 0 => Fin.elim0 i), integral_dirac]
  | succ n ih =>
    rw [forestNestedIntegral, integral_forestOrderedSimplex_succ ht f hf]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : 0 ≤ s := (Set.mem_uIcc.mp hs).elim And.left
      (fun hs => ht.trans hs.1)
    exact ih hs0 _ (hf.comp (by fun_prop))

end TiltedIsing.Impl.RG
