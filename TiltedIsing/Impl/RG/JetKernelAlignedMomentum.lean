-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Completely aligned physical momenta

The remaining closed-ball case. Injective balanced
words have at most four occurrences. Separation handles the quadratic
case, and the source's small central chart excludes a nonzero reciprocal
total for the four distinct labels.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The four distinct field labels have zero total Fermi character. -/
theorem jetAllLabels_fermiMomentum (p : Fin 2 → ℝ × ℝ) :
    (∑ a : Fin 4, infraredSignedMomentum a (p (infraredLabelFlavor a))) = 0 := by
  simp [Fin.sum_univ_succ, infraredSignedMomentum, infraredLabelFlavor]

/-- Every injective balanced physical word has trivial Fermi character.
For two legs this follows from the proved cross-flavor exclusion; for
four legs it is the sum over all labels. -/
theorem jetPhysicalCarrier_injective_fermiMomentum
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : JetPhysicalCarrier W.fermiPoint W.radius α q)
    (hb : InfraredBalancedLabels α) (heven : Even (n + 2))
    (hinj : Function.Injective α) :
    jetWordMomentum W.fermiPoint (fun i => (α i, JetMultiIndex.zero)) = 0 := by
  have hcard : n + 2 ≤ 4 := by simpa using Fintype.card_le_of_injective α hinj
  obtain ⟨m, hm⟩ := heven
  have hn : n = 0 ∨ n = 2 := by omega
  rcases hn with rfl | rfl
  · have hp : RenormalizedPhysicalMomenta W α := ⟨q, hq.1, hq.2⟩
    have hsame := hp.quadratic_sameFlavor hb
    have hpair : ![α 0, α 1] = α := by funext i; fin_cases i <;> rfl
    have hcolor := infraredBalancedLabels_quadratic (α 0) (α 1) (hpair.symm ▸ hb)
    unfold jetWordMomentum
    change (∑ i : Fin 2, infraredSignedMomentum (α i)
      (W.fermiPoint (infraredLabelFlavor (α i)))) = 0
    rw [Fin.sum_univ_two]
    generalize ha : α 0 = a at *
    generalize hc : α 1 = b at *
    fin_cases a <;> fin_cases b <;>
      norm_num [infraredLabelFlavor, infraredSignedMomentum] at *
    all_goals abel
  · let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective α ⟨hinj, Finite.surjective_of_injective hinj⟩
    have hh := e.sum_comp (fun a : Fin 4 =>
      infraredSignedMomentum a (W.fermiPoint (infraredLabelFlavor a)))
    exact hh.trans (jetAllLabels_fermiMomentum W.fermiPoint)

/-- A reciprocal vector strictly inside the central square of radius
2 pi is zero. The strict inequalities exclude its boundary lattice points. -/
theorem jetReciprocal_eq_zero_of_small_coordinates (k : ℝ × ℝ)
    (hk : InfraredReciprocalMomentum k)
    (h1 : |k.1| < 2 * Real.pi) (h2 : |k.2| < 2 * Real.pi) : k = 0 := by
  obtain ⟨m, n, rfl⟩ := hk
  have hm : |(m : ℝ)| < 1 := by
    change |2 * Real.pi * (m : ℝ)| < _ at h1
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
    nlinarith [Real.pi_pos]
  have hn : |(n : ℝ)| < 1 := by
    change |2 * Real.pi * (n : ℝ)| < _ at h2
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
    nlinarith [Real.pi_pos]
  have hm0 : m = 0 := by
    have hml : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hm).1
    have hmu : m < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hm).2
    omega
  have hn0 : n = 0 := by
    have hnl : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp hn).1
    have hnu : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hn).2
    omega
  simp [hm0, hn0]

end TiltedIsing.Impl.RG
