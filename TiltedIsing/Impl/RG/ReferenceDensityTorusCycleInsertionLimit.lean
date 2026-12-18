-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusCycleWard
import TiltedIsing.Impl.RG.ReferenceDensityZeroTransferTraceLimits
import TiltedIsing.Impl.RG.ReferenceDensityShells
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! # Absolute convergence of the Fourier cycle Ward sums

The shifted propagator products in the insertion identity are absolutely
summable when at least three propagators remain after deleting the marked
vertex. See §5.7.3 [`sec:height-gaussianity`] for the corresponding position-space estimate. -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem uncut_eq_dilate (L : ℝ) (hL : 0 < L) (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityUncutMultiplier L ω k = (L : ℂ) * referenceDensityUncutMultiplier 1 ω k := by
  unfold referenceDensityUncutMultiplier
  rw [referenceDensityDiracDispersion_torus_dilate L hL, mul_inv_rev, inv_inv]
  exact mul_comm _ _

/-- The absolute powers of the uncut chiral propagator are summable for
each exponent greater than two, also after an arbitrary momentum shift. -/
theorem referenceDensityUncutMultiplier_norm_pow_summable
    (L : ℝ) (hL : 0 < L) (ω : Bool) (a : ℤ × ℤ) {r : ℕ} (hr : 2 < r) :
    Summable (fun k : ℤ × ℤ => ‖referenceDensityUncutMultiplier L ω (k + a)‖ ^ r) := by
  have hs : Summable (fun k : ℤ × ℤ => ‖referenceDensityUncutMultiplier L ω k‖ ^ r) := by
    simp_rw [uncut_eq_dilate L hL, norm_mul, mul_pow, referenceDensityUncutMultiplier, norm_inv]
    exact (referenceDensityUnitTrace_summable ω hr).mul_left _
  exact (Equiv.addRight a).summable_iff.mpr hs

private theorem cycle_prod_norm_le_sum_pow {A : Type*} (f : A → ℂ) (s : List A)
    (hs : 0 < s.length) :
    ‖(s.map f).prod‖ ≤ ∑ i : Fin s.length, ‖f (s.get i)‖ ^ s.length := by
  have hprod : (s.map f).prod = ∏ i : Fin s.length, f (s.get i) := by
    rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
    rfl
  rw [hprod, norm_prod]
  obtain ⟨i, hi, hi_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin s.length => ‖f (s.get i)‖)
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  calc
    _ ≤ ∏ _ : Fin s.length, ‖f (s.get i)‖ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hi_max
    _ = ‖f (s.get i)‖ ^ s.length := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun j : Fin s.length => ‖f (s.get j)‖ ^ s.length)
      (fun _ _ => by positivity) hi

/-- An arbitrary product of at least three shifted uncut multipliers is
absolutely summable. Bound the product by the sum of equal powers, using
the largest of the finitely many factors at each loop momentum. -/
theorem referenceDensityUncutCycleProduct_norm_summable
    (L : ℝ) (hL : 0 < L) (ω : Bool) (s : List (ℤ × ℤ)) (hs : 2 < s.length) :
    Summable (fun k : ℤ × ℤ =>
      ‖(s.map (fun a => referenceDensityUncutMultiplier L ω (k + a))).prod‖) := by
  have hsum : Summable (fun k : ℤ × ℤ => ∑ i : Fin s.length,
      ‖referenceDensityUncutMultiplier L ω (k + s.get i)‖ ^ s.length) :=
    summable_sum (s := Finset.univ) (fun i _ =>
      referenceDensityUncutMultiplier_norm_pow_summable L hL ω (s.get i) hs)
  apply hsum.of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact cycle_prod_norm_le_sum_pow _ s (by omega)

private theorem raw_eq_cutoff_mul_uncut (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityRawPropagatorMultiplier L hL N ω k =
      (referenceDensityCutoffMultiplier L N k : ℂ) * referenceDensityUncutMultiplier L ω k := rfl

private theorem raw_norm_le_uncut (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (k : ℤ × ℤ) :
    ‖referenceDensityRawPropagatorMultiplier L hL N ω k‖ ≤
      ‖referenceDensityUncutMultiplier L ω k‖ := by
  rw [raw_eq_cutoff_mul_uncut, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h := honeycombShellCutoff_mem_unitInterval
    ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceDensityPhysicalModeMomentum L k)
  have hc : |referenceDensityCutoffMultiplier L N k| ≤ 1 := by
    change |honeycombShellCutoff _| ≤ 1
    rw [abs_of_nonneg h.1]
    exact h.2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
    (norm_nonneg (referenceDensityUncutMultiplier L ω k))

private theorem norm_cycle_prod_le {A : Type*} (f g : A → ℂ)
    (h : ∀ a, ‖f a‖ ≤ ‖g a‖) (s : List A) :
    ‖(s.map f).prod‖ ≤ ‖(s.map g).prod‖ := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_mul (h a) ih (norm_nonneg _) (norm_nonneg _)

/-- At each cutoff a higher-cycle loop has absolutely summable weights
on the full antiperiodic label lattice. -/
theorem referenceDensityCutoffCycleProduct_norm_summable
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (s : List (ℤ × ℤ)) (hs : 2 < s.length) :
    Summable (fun k : ℤ × ℤ =>
      ‖(s.map (fun a =>
        referenceDensityRawPropagatorMultiplier L hL N ω (k + a))).prod‖) := by
  apply (referenceDensityUncutCycleProduct_norm_summable L hL ω s hs).of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_cycle_prod_le _ _ (fun a => raw_norm_le_uncut L hL N ω (k + a)) s

/-- At fixed volume the absolute loop sum is bounded independently of the
cutoff and of all momentum transfers. The bound is the number of currents
times the corresponding absolute uncut trace. -/
theorem referenceDensityCutoffCycleProduct_tsum_norm_le
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (s : List (ℤ × ℤ)) (hs : 2 < s.length) :
    (∑' k : ℤ × ℤ,
      ‖(s.map (fun a => referenceDensityRawPropagatorMultiplier L hL N ω (k + a))).prod‖) ≤
      s.length * (∑' k : ℤ × ℤ, ‖referenceDensityUncutMultiplier L ω k‖ ^ s.length) := by
  let f (k : ℤ × ℤ) := ‖(s.map (fun a =>
    referenceDensityRawPropagatorMultiplier L hL N ω (k + a))).prod‖
  let B (i : Fin s.length) (k : ℤ × ℤ) :=
    ‖referenceDensityUncutMultiplier L ω (k + s.get i)‖ ^ s.length
  have hB (i : Fin s.length) : Summable (B i) :=
    referenceDensityUncutMultiplier_norm_pow_summable L hL ω (s.get i) hs
  have hsum : Summable (fun k => ∑ i, B i k) :=
    summable_sum (s := Finset.univ) (fun i _ => hB i)
  have hle (k : ℤ × ℤ) : f k ≤ ∑ i, B i k :=
    (norm_cycle_prod_le _ _ (fun a => raw_norm_le_uncut L hL N ω (k + a)) s).trans
      (cycle_prod_norm_le_sum_pow _ s (by omega))
  have hf : Summable f := referenceDensityCutoffCycleProduct_norm_summable L hL N ω s hs
  calc
    (∑' k, f k) ≤ ∑' k, ∑ i, B i k := hf.tsum_le_tsum hle hsum
    _ = ∑ i, ∑' k, B i k := Summable.tsum_finsetSum (fun i _ => hB i)
    _ = _ := by
      have hshift (i : Fin s.length) :
          (∑' k, B i k) = ∑' k : ℤ × ℤ,
            ‖referenceDensityUncutMultiplier L ω k‖ ^ s.length :=
        (Equiv.addRight (s.get i)).tsum_eq
          (fun k : ℤ × ℤ => ‖referenceDensityUncutMultiplier L ω k‖ ^ s.length)
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Ultraviolet removal of a fixed higher-cycle diagram on the torus.
All transfers can be arbitrary fixed shifts of its one antiperiodic
loop variable. -/
theorem referenceDensityCycleProduct_tendsto_uncut
    (L : ℝ) (hL : 0 < L) (ω : Bool) (s : List (ℤ × ℤ)) (hs : 2 < s.length) :
    Tendsto (fun N : ℕ => ∑' k : ℤ × ℤ,
      (s.map (fun a => referenceDensityRawPropagatorMultiplier L hL N ω (k + a))).prod)
      atTop (𝓝 (∑' k : ℤ × ℤ,
        (s.map (fun a => referenceDensityUncutMultiplier L ω (k + a))).prod)) := by
  apply tendsto_tsum_of_dominated_convergence
    (referenceDensityUncutCycleProduct_norm_summable L hL ω s hs)
  · intro k
    apply tendsto_const_nhds.congr'
    clear hs
    induction s with
    | nil => exact Filter.Eventually.of_forall fun _ => rfl
    | cons a s ih =>
      filter_upwards [referenceDensityCutoffMultiplier_eventually_one L (k + a), ih] with N hN htail
      simp only [List.map_cons, List.prod_cons]
      rw [← htail, raw_eq_cutoff_mul_uncut, hN, Complex.ofReal_one, one_mul]
  · exact Filter.Eventually.of_forall fun N k =>
      norm_cycle_prod_le _ _ (fun a => raw_norm_le_uncut L hL N ω (k + a)) s

/-- All insertions of a marked nonzero transfer into an ordered cycle sum
to zero after ultraviolet removal. This includes every insertion into a
shorter cycle with at least three propagators. -/
theorem referenceDensityUncutCycleInsertion_tsum_eq_zero
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ 0)
    (s : List (ℤ × ℤ)) (hs : 2 < s.length) :
    (∑' k : ℤ × ℤ, referenceDensityCycleInsertionSum
      (fun a => referenceDensityUncutMultiplier L ω (k + a))
      (fun a => referenceDensityUncutMultiplier L ω (k + a + p)) s) = 0 :=
  referenceDensityUncutCycleInsertion_tsum_eq_zero_of_summable L hL ω p hp s
    (referenceDensityUncutCycleProduct_norm_summable L hL ω s hs).of_norm

/-- One offset for every incoming edge of an ordered list of transfers.
The last transfer closes the cycle when the total transfer is zero. -/
@[expose] def referenceDensityCycleOffsets : (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | _, [] => []
  | a, q :: t => a :: referenceDensityCycleOffsets (a + q) t

/-- The offset list has one entry per current. -/
@[simp] theorem referenceDensityCycleOffsets_length (a : ℤ × ℤ) (t : List (ℤ × ℤ)) :
    (referenceDensityCycleOffsets a t).length = t.length := by
  induction t generalizing a with
  | nil => rfl
  | cons q t ih => simp [referenceDensityCycleOffsets, ih]

private theorem cycleOffsets_add (a p : ℤ × ℤ) (t : List (ℤ × ℤ)) :
    referenceDensityCycleOffsets (a + p) t =
      (referenceDensityCycleOffsets a t).map (fun b => b + p) := by
  induction t generalizing a with
  | nil => rfl
  | cons q t ih =>
    simp only [referenceDensityCycleOffsets, List.map_cons, List.cons.injEq, true_and]
    rw [show a + p + q = a + q + p by abel, ih]

private noncomputable def orderedWeight (G : (ℤ × ℤ) → ℂ)
    (a : ℤ × ℤ) (t : List (ℤ × ℤ)) : ℂ :=
  ((referenceDensityCycleOffsets a t).map G).prod

private theorem sum_map_mul (c : ℂ) {A : Type*} (f : A → ℂ) (s : List A) :
    (s.map (fun i => c * f i)).sum = c * (s.map f).sum := by
  induction s with
  | nil => simp
  | cons i s ih => simp [ih, mul_add]

/-- The Ward insertion terms are precisely the ordered cycle weights with
the marked transfer inserted at every edge. The anchor is kept last, so
insertions are counted once even at the closing edge. -/
theorem referenceDensityCycleInsertionSum_eq_orderedWeights
    (G : (ℤ × ℤ) → ℂ) (a p q : ℤ × ℤ) (t : List (ℤ × ℤ)) :
    referenceDensityCycleInsertionSum G (fun b => G (b + p))
      (referenceDensityCycleOffsets a (t ++ [q])) =
      ((t.permutations'Aux p).map (fun u =>
        ((referenceDensityCycleOffsets a (u ++ [q])).map G).prod)).sum := by
  change _ = ((t.permutations'Aux p).map (fun u => orderedWeight G a (u ++ [q]))).sum
  induction t generalizing a with
  | nil =>
    simp [referenceDensityCycleOffsets, orderedWeight, referenceDensityCycleInsertionSum]
  | cons x t ih =>
    simp only [List.cons_append, referenceDensityCycleOffsets, referenceDensityCycleInsertionSum,
      List.permutations'Aux, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    have hhead : orderedWeight G a (p :: x :: (t ++ [q])) =
        (G a * G (a + p)) *
          ((referenceDensityCycleOffsets (a + x) (t ++ [q])).map (fun b => G (b + p))).prod := by
      unfold orderedWeight
      simp only [referenceDensityCycleOffsets, List.map_cons, List.prod_cons]
      rw [show a + p + x = a + x + p by abel, cycleOffsets_add, List.map_map]
      simp only [Function.comp_def, mul_assoc]
    rw [hhead, ih]
    simp only [orderedWeight, referenceDensityCycleOffsets, List.map_cons, List.prod_cons,
      sum_map_mul]

/-- A marked nonzero transfer makes the uncut sum over its insertion edges
zero at fixed torus size. The transfers of the other vertices are ordered,
with one distinguished vertex kept at the end of the list. -/
theorem referenceDensityUncutOrderedInsertionWeights_tsum_eq_zero
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p q : ℤ × ℤ) (hp : p ≠ 0)
    (t : List (ℤ × ℤ)) (ht : 2 ≤ t.length) :
    (∑' k : ℤ × ℤ, ((t.permutations'Aux p).map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceDensityUncutMultiplier L ω (k + b))).prod)).sum) = 0 := by
  simp_rw [← referenceDensityCycleInsertionSum_eq_orderedWeights]
  simpa only [add_assoc] using referenceDensityUncutCycleInsertion_tsum_eq_zero L hL ω p hp
    (referenceDensityCycleOffsets 0 (t ++ [q])) (by simp; omega)

end TiltedIsing.Impl.RG
