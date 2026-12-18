-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCycleTraceReindex
import Mathlib.Tactic

/-! # Chirality and the normalization of a current cycle -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- With a fixed chirality the torus cycle weight contributes one inverse
area per current. The remaining label sum is over one retained label per
current subject to its transfer equation. -/
theorem referenceDensityCycleOrderWeight_eq_retained
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (σ : Equiv.Perm A) (p : A → ℤ × ℤ) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let G := fun i => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
      (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
    (∑ b : A → Fin d, ∏ i, referenceDensityTorusDensityMatrix L hL N ω (p i)
        (b i) (b (σ i)) * G (b i)) =
      (((L : ℂ)^2)⁻¹) ^ Fintype.card A *
        ∑ b : A → ReferenceDensityRetainedMode L hL N,
          if ∀ i, (b i).val - (b (σ i)).val = p i then
            ∏ i, referenceDensityPropagatorMultiplier L hL N ω (b i)
          else 0 := by
  intro d G
  let R := ReferenceDensityRetainedMode L hL N
  let F := fun b : A → Fin d => ∏ i, referenceDensityTorusDensityMatrix L hL N ω (p i)
        (b i) (b (σ i)) * G (b i)
  let E := referenceDensityTorusFieldModeEquiv L hL N
  let a := referenceDensityTorusDecode L hL N
  let e : (A → R) ↪ (A → Fin d) :=
    ⟨fun b i => E (ω, b i), fun b c h => funext fun i =>
      congrArg Prod.snd (E.injective (congrFun h i))⟩
  have ha (b : A → R) (i : A) : a (e b i) = (ω, b i) :=
    E.symm_apply_apply (ω, b i)
  have hskip (b : A → Fin d) (hb : b ∉ (Finset.univ : Finset (A → R)).map e) : F b = 0 := by
    have hbad : ∃ i, (a (b i)).1 ≠ ω := by
      by_contra! h
      apply hb
      refine Finset.mem_map.mpr ⟨fun i => (a (b i)).2, Finset.mem_univ _, ?_⟩
      funext i
      apply E.symm.injective
      change E.symm (E (ω, (a (b i)).2)) = a (b i)
      rw [E.symm_apply_apply]
      exact Prod.ext (h i).symm rfl
    obtain ⟨i, hi⟩ := hbad
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [referenceDensityTorusDensityMatrix, a, hi]
  change (∑ b, F b) = _
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (A → R)).map e))
    (fun b _ hb => hskip b hb), Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : ∀ i, (b i).val - (b (σ i)).val = p i
  · have he (i : A) : referenceDensityTorusDensityMatrix L hL N ω (p i) (e b i) (e b (σ i)) *
        G (e b i) = ((L : ℂ)^2)⁻¹ * referenceDensityPropagatorMultiplier L hL N ω (b i) := by
      dsimp only [referenceDensityTorusDensityMatrix, G]
      rw [show referenceDensityTorusDecode L hL N (e b i) = (ω, b i) from ha b i,
        show referenceDensityTorusDecode L hL N (e b (σ i)) = (ω, b (σ i)) from ha b (σ i)]
      have hi : ((b i).val.1 - (b (σ i)).val.1, (b i).val.2 - (b (σ i)).val.2) = p i := hb i
      simp only [hi, true_and, ite_true]
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
    have hF : F (e b) = _ := Finset.prod_congr rfl fun i _ => he i
    rw [hF, ite_eq_left hb, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  · have hi : ∃ i, (b i).val - (b (σ i)).val ≠ p i := not_forall.mp hb
    obtain ⟨i, hi⟩ := hi
    rw [ite_eq_right hb, mul_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [referenceDensityTorusDensityMatrix,
      show referenceDensityTorusDecode L hL N (e b i) = (ω, b i) from ha b i,
      show referenceDensityTorusDecode L hL N (e b (σ i)) = (ω, b (σ i)) from ha b (σ i)]
    have hs : ((b i).val.1 - (b (σ i)).val.1, (b i).val.2 - (b (σ i)).val.2) ≠ p i := hi
    simp [hs]

/-- A single-chirality contraction at each edge forces the chirality to be
constant on the entire free-current block. -/
theorem referenceDensityCycleOrderWeight_eq_zero_of_mixedChirality
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : A → Bool) (σ : Equiv.Perm A)
    (hσ : ∀ i j, σ.SameCycle i j) (p : A → ℤ × ℤ)
    (hmixed : ∃ i j, χ i ≠ χ j) :
    let d := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
    let a := referenceDensityTorusDecode L hL N
    (∑ b : A → Fin d, ∏ i, referenceDensityTorusDensityMatrix L hL N (χ i) (p i)
        (b i) (b (σ i)) *
      ((L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a (b i)).1 (a (b i)).2)) = 0 := by
  intro d a
  apply Finset.sum_eq_zero
  intro b _
  by_contra hn
  have h i : (a (b i)).1 = χ i ∧ (a (b (σ i))).1 = χ i := by
    by_contra hbad
    have hD : referenceDensityTorusDensityMatrix L hL N (χ i) (p i) (b i) (b (σ i)) = 0 := by
      simp only [referenceDensityTorusDensityMatrix]
      rw [ite_eq_right (fun hi => hbad ⟨hi.1, hi.2.1⟩)]
    exact (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)) (by simp [hD])
  have hstep i : χ (σ i) = χ i := (h (σ i)).1.symm.trans (h i).2
  obtain ⟨i, j, hij⟩ := hmixed
  obtain ⟨n, hn', rfl⟩ := (hσ i j).exists_pow_eq'
  apply hij
  clear hn' hij
  symm
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]

end TiltedIsing.Impl.RG
