-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedSeedSymmetry
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-! The seed swap turns the alternating marked pair into twice its canonical contact mass. -/

theorem q9MarkedLoc_eq_twoCanonicalSeedMass
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (V : State) (hs : RestoredSeed D g c (V 0)) (col : Fin 1 → Fin 3)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 1 → Plane) :
    receiverLocalAction D (V 0) col α p =
      2 * (V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ := by
  classical
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let mass := (V 0) 2 1 (fun i => (α i, JetMultiIndex.zero)) col Set.univ
  have hσ1 : σ ≠ 1 := by
    intro h
    have he := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
    simp [σ] at he
  have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, σ} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    generalize h0 : π 0 = j at hne
    generalize h1 : π 1 = k at hne
    fin_cases j <;> fin_cases k
    · exact (hne rfl).elim
    · left
      apply Equiv.ext
      intro i
      fin_cases i <;> assumption
    · right
      apply Equiv.ext
      intro i
      fin_cases i
      · simpa [σ] using h0
      · simpa [σ] using h1
    · exact (hne rfl).elim
  have hswap := q9MarkedSwap_of_seed D g c V hs col α
  have hid : (V 0) 2 1 (fun i => (α ((1 : Equiv.Perm (Fin 2)) i),
      JetMultiIndex.zero)) col Set.univ = mass := by
    simp [mass]
  have hsum : ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
      (V 0) 2 1 (fun i => (α (π i), JetMultiIndex.zero)) col Set.univ =
      ((1 : Equiv.Perm (Fin 2)).sign : ℂ) * mass + (σ.sign : ℂ) *
        (V 0) 2 1 (fun i => (α (σ i), JetMultiIndex.zero)) col Set.univ := by
    rw [hPerm, Finset.sum_insert (by simp [Ne.symm hσ1]), Finset.sum_singleton, hid]
  have hswapσ : (V 0) 2 1 (fun i => (α (σ i), JetMultiIndex.zero)) col Set.univ = -mass := by
    simpa [σ, mass] using hswap
  rw [q9MarkedLoc, hsum, hswapσ]
  simp [σ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
