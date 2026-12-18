-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import Mathlib.Tactic

/-! # Even output degree of the actual cutoff family

Each bare coupling has four fermions and each source insertion has
two. A retained selection deletes a black and a white occurrence per
contracted pair and therefore has even fermion degree.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem bare_slot_card (r q : ℕ) :
    Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) = 4*r+2*q := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_add]
  have h₁ (i : Fin r) : referenceUV_bareDegree r q (Fin.castAdd q i) = 4 :=
    ite_eq_left i.isLt
  have h₂ (i : Fin q) : referenceUV_bareDegree r q (Fin.natAdd r i) = 2 :=
    ite_eq_right (Nat.le_add_right r i.val).not_gt
  simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change r*4 + q*2 = 4*r+2*q
  omega

/-- The balance equation for a retained selection counts each deleted
fermion once and each surviving fermion once. -/
theorem referenceUV_bareSelectedCoefficient_count {r q f : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    2 * (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs + f = 4*r+2*q := by
  let role := referenceUV_bareRole s.val
  have hs := (Finset.mem_filter.mp s.property).2
  have h := Fintype.card_congr (firstTreeBalancedRoleEnum role hs.1)
  simp only [Fintype.card_fin, bare_slot_card] at h
  change firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack +
    firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack +
      firstTreeRoleCount (referenceUV_bareRole s.val) .external = 4*r+2*q at h
  rw [hs.2] at h
  change 2*firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack + f = _
  omega

/-- Every nonzero selected term lies in an even sector. -/
theorem referenceUV_bareSelection_even {r q f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r q f}) : Even f := by
  let role := referenceUV_bareRole s.val
  have hs := (Finset.mem_filter.mp s.property).2
  have h := Fintype.card_congr (firstTreeBalancedRoleEnum role hs.1)
  simp only [Fintype.card_fin, bare_slot_card] at h
  change firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack +
    firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack +
      firstTreeRoleCount (referenceUV_bareRole s.val) .external = 4*r+2*q at h
  rw [hs.2] at h
  exact ⟨2*r+q-firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack, by omega⟩

/-- The alternating coefficient measure vanishes at odd fermion degree. -/
theorem referenceUV_torusCoefficient_eq_zero_of_odd {r q f : ℕ}
    (hf : Odd f) (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j = 0 := by
  have : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} :=
    ⟨fun s => (Nat.not_even_iff_odd.mpr hf) (referenceUV_bareSelection_even s)⟩
  simp [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusOrderedCoefficient, referenceUV_anchoredCoefficient]

/-- With no bare coupling or source insertions there is no nonconstant
coefficient. The source-free weighted endpoint series starts at first
order in the coupling. -/
theorem referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources
    {f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin 0 → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin 0) :
    referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j = 0 := by
  have hf : 0 < f := by
    rcases j with i | i
    · exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact Fin.elim0 i
  have : IsEmpty {s // s ∈ referenceUV_bareSelections 0 0 f} := by
    constructor
    intro s
    have hcount := referenceUV_bareSelectedCoefficient_count L v χ s j
    omega
  simp [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusOrderedCoefficient, referenceUV_anchoredCoefficient]

end TiltedIsing.Impl.RG
