-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusCycleInsertionLimit
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! # Symmetrized Fourier cycles at fixed volume

Organize the labelled cyclic orders by keeping one anchor last and selecting
the edge of insertion of a marked transfer. The cubic case uses reflection
of the antiperiodic lattice. -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem uncut_quarterTurn (L : ℝ) (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityUncutMultiplier L ω (referenceDensityQuarterTurn k) =
      -(if ω then Complex.I else -Complex.I) * referenceDensityUncutMultiplier L ω k := by
  unfold referenceDensityUncutMultiplier
  rw [referenceDensityDiracDispersion_quarterTurn, mul_inv_rev]
  have h (z : ℂ) (hz : z^2 = -1) : z⁻¹ = -z := by
    have hz0 : z ≠ 0 := by intro he; simp [he] at hz
    field_simp
    linear_combination hz
  have hphase : (if ω then Complex.I else -Complex.I)^2 = -1 := by
    cases ω <;> simp [Complex.I_sq]
  rw [h _ hphase, mul_comm]

private def antiperiodicReflection (k : ℤ × ℤ) : ℤ × ℤ :=
  (-k.1-1, -k.2-1)

private theorem uncut_reflection (L : ℝ) (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityUncutMultiplier L ω (antiperiodicReflection k) =
      -referenceDensityUncutMultiplier L ω k := by
  have h : antiperiodicReflection k = referenceDensityQuarterTurn (referenceDensityQuarterTurn k) := by
    ext <;> simp [antiperiodicReflection, referenceDensityQuarterTurn]
  rw [h, uncut_quarterTurn, uncut_quarterTurn, ← mul_assoc, ← pow_two]
  cases ω <;> simp [Complex.I_sq]

/-- The two cyclic orders of a cubic chiral loop cancel by reflection of the
antiperiodic loop label. This case only involves a convergent three-propagator
trace and needs no summability assertion for a two-propagator trace. -/
theorem referenceDensityUncutCubicCycle_tsum_eq_zero
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p x : ℤ × ℤ) :
    (∑' k : ℤ × ℤ,
      (referenceDensityUncutMultiplier L ω k *
        referenceDensityUncutMultiplier L ω (k + p) *
        referenceDensityUncutMultiplier L ω (k + (p + x)) +
      referenceDensityUncutMultiplier L ω k *
        referenceDensityUncutMultiplier L ω (k + x) *
        referenceDensityUncutMultiplier L ω (k + (x + p)))) = 0 := by
  let G := referenceDensityUncutMultiplier L ω
  let F (k : ℤ × ℤ) := G k * G (k + p) * G (k + (p + x))
  let R (k : ℤ × ℤ) := antiperiodicReflection k - (p + x)
  have hR : Function.Involutive R := by
    intro k
    ext <;> dsimp [R, antiperiodicReflection] <;> omega
  let e := hR.toPerm R
  have h₁ (k : ℤ × ℤ) : R k = antiperiodicReflection (k + (x + p)) := by
    ext <;> dsimp [R, antiperiodicReflection] <;> omega
  have h₂ (k : ℤ × ℤ) : R k + p = antiperiodicReflection (k + x) := by
    ext <;> dsimp [R, antiperiodicReflection] <;> omega
  have h₃ (k : ℤ × ℤ) : R k + (p + x) = antiperiodicReflection k := by
    ext <;> dsimp [R, antiperiodicReflection] <;> omega
  have hF (k : ℤ × ℤ) :
      G k * G (k + x) * G (k + (x + p)) = -(F (e k)) := by
    change _ = -(G (R k) * G (R k + p) * G (R k + (p + x)))
    rw [h₂ k, h₃ k, h₁ k]
    simp only [G, uncut_reflection]
    ring
  have hs : Summable F := by
    have H := (referenceDensityUncutCycleProduct_norm_summable L hL ω [0,p,p+x]
      (by simp)).of_norm
    simpa [F, G, mul_assoc] using H
  have he : Summable (F ∘ e) := e.summable_iff.mpr hs
  change (∑' k : ℤ × ℤ, (F k + G k * G (k + x) * G (k + (x + p)))) = 0
  simp_rw [hF]
  have hneg : Summable (fun k => -(F (e k))) := he.neg
  rw [hs.tsum_add hneg, tsum_neg, e.tsum_eq, add_neg_cancel]

private theorem sum_map_flatMap {A B : Type*} (l : List A) (f : A → List B) (g : B → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem tsum_list_sum {A : Type*} (l : List A) (f : A → (ℤ × ℤ) → ℂ)
    (hs : ∀ a ∈ l, Summable (f a)) :
    (∑' k, (l.map (fun a => f a k)).sum) = (l.map (fun a => ∑' k, f a k)).sum := by
  have hs' (l' : List A) (hl' : ∀ a ∈ l', Summable (f a)) :
      Summable (fun k => (l'.map (fun a => f a k)).sum) := by
    induction l' with
    | nil => simp
    | cons a l' ih =>
      exact (hl' a (by simp)).add (ih (fun b hb => hl' b (by simp [hb])))
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(hs a (by simp)).tsum_add (hs' l (fun b hb => hs b (by simp [hb])))]
    rw [ih (fun b hb => hs b (by simp [hb]))]

private theorem tsum_list_sum_eq_zero {A : Type*} (l : List A) (f : A → (ℤ × ℤ) → ℂ)
    (hs : ∀ a ∈ l, Summable (f a)) (hz : ∀ a ∈ l, (∑' k, f a k) = 0) :
    (∑' k, (l.map (fun a => f a k)).sum) = 0 := by
  rw [tsum_list_sum _ _ hs]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, hz a (by simp), zero_add]
    exact ih (fun b hb => hs b (by simp [hb])) (fun b hb => hz b (by simp [hb]))

/-- With a nonzero marked transfer and at least four currents, the sum over
all cyclic orders at fixed torus size vanishes. The other transfers may
repeat. Labelling the occurrences counts every cyclic order, so repetitions
in the transfer values are retained in the list of permutations. -/
theorem referenceDensityUncutOrderedCycleSum_tsum_eq_zero
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p q : ℤ × ℤ) (hp : p ≠ 0)
    (t : List (ℤ × ℤ)) (ht : 2 ≤ t.length) :
    (∑' k : ℤ × ℤ, (((p :: t).permutations').map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceDensityUncutMultiplier L ω (k + b))).prod)).sum) = 0 := by
  simp only [List.permutations', sum_map_flatMap]
  apply tsum_list_sum_eq_zero
  · intro u hu
    have hu' := (List.mem_permutations'.mp hu).length_eq
    let G (k b : ℤ × ℤ) := referenceDensityUncutMultiplier L ω (k + b)
    have hf (v : List (ℤ × ℤ)) (hv : 2 < v.length + 1) :
        Summable (fun k : ℤ × ℤ =>
          ((referenceDensityCycleOffsets 0 (v ++ [q])).map (G k)).prod) := by
      exact (referenceDensityUncutCycleProduct_norm_summable L hL ω
        (referenceDensityCycleOffsets 0 (v ++ [q])) (by simpa using hv)).of_norm
    change Summable (fun k : ℤ × ℤ => ((u.permutations'Aux p).map fun v =>
      ((referenceDensityCycleOffsets 0 (v ++ [q])).map (G k)).prod).sum)
    have hlen : ∀ v ∈ u.permutations'Aux p, 2 < v.length + 1 := by
      intro v hv
      have hp' := (List.mem_permutations'.mp (show v ∈ (p :: u).permutations' from
        List.mem_flatMap.mpr ⟨u, List.mem_permutations'.mpr (List.Perm.refl u), hv⟩)).length_eq
      simp only [List.length_cons] at hp'
      omega
    generalize u.permutations'Aux p = l at hlen ⊢
    induction l with
    | nil => simp
    | cons v l ih =>
      exact (hf v (hlen v (by simp))).add (ih (fun a ha => hlen a (by simp [ha])))
  · intro u hu
    have hu' := (List.mem_permutations'.mp hu).length_eq
    exact referenceDensityUncutOrderedInsertionWeights_tsum_eq_zero L hL ω p q hp u (by omega)

private theorem uncut_ordered_sum_zero (L : ℝ) (hL : 0 < L) (ω : Bool)
    (s : List (ℤ × ℤ)) (q : ℤ × ℤ) (hs : 2 ≤ s.length)
    (hclose : s.sum + q = 0) (hnonzero : q ≠ 0 ∨ ∃ p ∈ s, p ≠ 0) :
    (∑' k : ℤ × ℤ, (s.permutations'.map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceDensityUncutMultiplier L ω (k + b))).prod)).sum) = 0 := by
  by_cases hlen : 3 ≤ s.length
  · have hmark : ∃ p ∈ s, p ≠ 0 := by
      by_contra! h
      have zero_sum (t : List (ℤ × ℤ)) (h : ∀ p ∈ t, p = 0) :
          t.sum = 0 := by
        induction t with
        | nil => rfl
        | cons a t ih =>
          simp only [List.sum_cons, h a (by simp), zero_add]
          exact ih (fun b hb => h b (by simp [hb]))
      have hq : q = 0 := by simpa [zero_sum s h] using hclose
      exact hnonzero.elim (fun he => he hq) (fun ⟨p,hp,hp0⟩ => hp0 (h p hp))
    obtain ⟨p, hp, hp0⟩ := hmark
    have hperm := List.perm_cons_erase hp
    have hlen' : 2 ≤ (s.erase p).length := by
      have hl := hperm.length_eq
      simp only [List.length_cons] at hl
      omega
    trans (∑' k : ℤ × ℤ, (((p :: s.erase p).permutations').map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceDensityUncutMultiplier L ω (k + b))).prod)).sum)
    · apply tsum_congr
      intro k
      exact (hperm.permutations'.map _).sum_eq
    · exact referenceDensityUncutOrderedCycleSum_tsum_eq_zero L hL ω p q hp0 _ hlen'
  · match s with
    | [] => simp at hs
    | [_] => simp at hs
    | p :: x :: t =>
      have ht : t = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hlen
        omega
      subst t
      simpa [List.permutations', List.permutations'Aux, referenceDensityCycleOffsets, mul_assoc]
        using referenceDensityUncutCubicCycle_tsum_eq_zero L hL ω p x

/-- The radial cutoff limit of the symmetrized higher-cycle trace at fixed
torus size is zero as soon as one periodic transfer is nonzero.
The closing equation is exactly conservation of total transfer. -/
theorem referenceDensityCutoffOrderedCycle_tendsto_zero_of_nonzeroTransfer
    (L : ℝ) (hL : 0 < L) (ω : Bool) (s : List (ℤ × ℤ)) (q : ℤ × ℤ)
    (hs : 2 ≤ s.length) (hclose : s.sum + q = 0)
    (hnonzero : q ≠ 0 ∨ ∃ p ∈ s, p ≠ 0) :
    Tendsto (fun N : ℕ => ∑' k : ℤ × ℤ, (s.permutations'.map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map (fun b =>
        referenceDensityRawPropagatorMultiplier L hL N ω (k + b))).prod)).sum)
      atTop (𝓝 0) := by
  let l := s.permutations'
  let S (u : List (ℤ × ℤ)) := referenceDensityCycleOffsets 0 (u ++ [q])
  let F (N : ℕ) (u : List (ℤ × ℤ)) (k : ℤ × ℤ) :=
    ((S u).map (fun b => referenceDensityRawPropagatorMultiplier L hL N ω (k + b))).prod
  let f (u : List (ℤ × ℤ)) (k : ℤ × ℤ) :=
    ((S u).map (fun b => referenceDensityUncutMultiplier L ω (k + b))).prod
  have hl (u : List (ℤ × ℤ)) (hu : u ∈ l) : 2 < (S u).length := by
    have he := (List.mem_permutations'.mp hu).length_eq
    simp [S, he]
    omega
  have hf u (hu : u ∈ l) : Summable (f u) :=
    (referenceDensityUncutCycleProduct_norm_summable L hL ω _ (hl u hu)).of_norm
  have hF N u (hu : u ∈ l) : Summable (F N u) :=
    (referenceDensityCutoffCycleProduct_norm_summable L hL N ω _ (hl u hu)).of_norm
  have hz : (l.map (fun u => ∑' k, f u k)).sum = 0 :=
    (tsum_list_sum l f hf).symm.trans (uncut_ordered_sum_zero L hL ω s q hs hclose hnonzero)
  change Tendsto (fun N => ∑' k, (l.map (fun u => F N u k)).sum) _ _
  simp_rw [fun N : ℕ => tsum_list_sum l (F N) (hF N)]
  rw [← hz]
  have h (u : List (ℤ × ℤ)) (hu : u ∈ l) :
      Tendsto (fun N => ∑' k, F N u k) atTop (𝓝 (∑' k, f u k)) :=
    referenceDensityCycleProduct_tendsto_uncut L hL ω (S u) (hl u hu)
  have H (l' : List (List (ℤ × ℤ)))
      (h' : ∀ u ∈ l', Tendsto (fun N => ∑' k, F N u k) atTop (𝓝 (∑' k, f u k))) :
      Tendsto (fun N => (l'.map (fun u => ∑' k, F N u k)).sum) atTop
        (𝓝 ((l'.map (fun u => ∑' k, f u k)).sum)) := by
    induction l' with
    | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    | cons u t ih =>
      exact (h' u (by simp)).add (ih (fun b hb => h' b (by simp [hb])))
  exact H l h

end TiltedIsing.Impl.RG
