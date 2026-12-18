-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Tactic

/-!
# Translation characters through signed jet contractions

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
Translation reindexes the full internal position sum bijectively.
Its character on contracted labels cancels using the perfect matching
of the actual nonzero cumulant. No covariance law for the output is
assumed; no norm estimate is used to establish the identity.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Occurrence products regroup exactly over the complete input words. -/
theorem jetKernelOneStep_prod_occurrences
    {D : Type*} [CommMonoid D] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (f : Fin N → D) :
    (∏ i, ∏ j : Fin (a.words i).length, f ((a.words i).get j)) = ∏ j, f j := by
  have hs (l : List (Fin N)) :
      (l.map f).prod = ∏ j : Fin l.length, f (l.get j) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.prod_ofFn]
    rfl
  have h := (a.partition.map f).prod_eq
  simpa only [List.map_flatten, List.prod_flatten, List.map_map,
    Fin.sort_univ, ← List.ofFn_eq_map, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, hs] using h

/-- The product of phases of contracted labels is exactly one whenever
the signed cumulant is nonzero. -/
theorem jetKernelOneStep_cumulant_phase
    {L : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : L → L → ℂ) (phase : L → ℂ)
    (hg : ∀ l m, g l m ≠ 0 → phase l * phase m = 1)
    (r c : Fin q → L)
    (h : renormalizedVertexCumulant a (fun i j => g (r i) (c j)) ≠ 0) :
    (∏ i, phase (r i)) * (∏ j, phase (c j)) = 1 := by
  obtain ⟨π, hπ⟩ := jetKernelOneStep_cumulant_nonzero_matching a heven _ h
  calc
    _ = (∏ i, phase (r i)) * ∏ i, phase (c (π i)) := by
      rw [Equiv.prod_comp π (fun j => phase (c j))]
    _ = ∏ i, (phase (r i) * phase (c (π i))) := Finset.prod_mul_distrib.symm
    _ = 1 := by simp only [hg _ _ (hπ _), Finset.prod_const_one]

/-- `hK` is the complete-input character law at the
translation `t`; `hg` is translation invariance of the actual covariance;
`hphase` cancels the two label characters at every nonzero pairing. The
conclusion is the external character law of the actual signed contraction.
Infinite internal sums are reindexed by a bijection, without a Fubini
interchange or a convergence premise. -/
theorem jetKernelOneStepContraction_translate
    {L X : Type*} [AddCommGroup X] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (t : X) (phase : L → ℂ)
    (hg : ∀ l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (hphase : ∀ l m, g l m ≠ 0 → phase l.1 * phase m.1 = 1)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : ∀ i α x, K i α (fun j => x j + t) = K i α x * ∏ j, phase (α j))
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a g K α (fun j => x j + t) =
      jetKernelOneStepContraction a g K α x * ∏ j, phase (α j) := by
  let e : (Fin (q + q) → L × X) ≃ (Fin (q + q) → L × X) :=
    Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.refl L) (Equiv.addRight t)
  unfold jetKernelOneStepContraction
  rw [← e.tsum_eq]
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  have hc : jetKernelOneStepCovariance g (e z) = jetKernelOneStepCovariance g z := by
    ext i j
    exact hg _ _
  rw [hc]
  have hy (j : Fin (q + q + n)) :
      jetKernelOneStepOccurrences (e z) α (fun j => x j + t) j =
        ((jetKernelOneStepOccurrences z α x j).1,
          (jetKernelOneStepOccurrences z α x j).2 + t) := by
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp [jetKernelOneStepOccurrences, e, Prod.map]
    · intro i
      simp [jetKernelOneStepOccurrences]
  have hp : jetKernelOneStepInputProduct a K
      (jetKernelOneStepOccurrences (e z) α (fun j => x j + t)) =
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
        ((∏ i, phase (z (Fin.castAdd q i)).1) *
          (∏ j, phase (z (Fin.natAdd q j)).1) * ∏ j, phase (α j)) := by
    unfold jetKernelOneStepInputProduct
    simp_rw [hy, hK]
    rw [Finset.prod_mul_distrib, jetKernelOneStep_prod_occurrences a
      (fun j => phase (jetKernelOneStepOccurrences z α x j).1)]
    simp only [jetKernelOneStepOccurrences, Fin.prod_univ_add,
      Fin.append_left, Fin.append_right]
  rw [hp]
  by_cases hz : renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) = 0
  · simp only [hz, mul_zero, zero_mul]
  · have hh := jetKernelOneStep_cumulant_phase a heven g (fun l => phase l.1)
      hphase (fun i => z (Fin.castAdd q i)) (fun j => z (Fin.natAdd q j)) hz
    rw [hh, one_mul]
    ring

end TiltedIsing.Impl.RG
