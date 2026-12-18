-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationSurjectionCount
import Mathlib.Tactic

/-! # Numerical ordered-partition recurrence

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Surjections from `n` labelled vertices to `r` nonempty
ordered blocks obey the Stirling recurrence, proved from the explicit
one-vertex decomposition rather than assumed as a counting formula.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Transport the actual surjection carrier along bijections of the vertex
and block carriers. -/
@[expose] noncomputable def gaussianSurjectionsEquiv {A B A' B' : Type*}
    (e : A ≃ A') (d : B ≃ B') : GaussianSurjections A B ≃ GaussianSurjections A' B' where
  toFun f := ⟨fun a => d (f.val (e.symm a)),
    d.surjective.comp (f.property.comp e.symm.surjective)⟩
  invFun f := ⟨fun a => d.symm (f.val (e a)),
    d.symm.surjective.comp (f.property.comp e.surjective)⟩
  left_inv f := by apply Subtype.ext; funext a; simp
  right_inv f := by apply Subtype.ext; funext a; simp

/-- Number of ordered nonempty partitions, counted on the actual finite
surjection carrier. -/
@[expose] noncomputable def gaussianSurjectionCount (n r : ℕ) : ℕ :=
  Nat.card (GaussianSurjections (Fin n) (Fin r))

/-- The exact Stirling recurrence for the actual ordered partitions. -/
theorem gaussianSurjectionCount_succ (n r : ℕ) :
    gaussianSurjectionCount (n + 1) (r + 1) =
      (r + 1) * (gaussianSurjectionCount n (r + 1) + gaussianSurjectionCount n r) := by
  let e : Fin (n + 1) ≃ Option (Fin n) := Fintype.equivOfCardEq (by simp)
  rw [gaussianSurjectionCount, Nat.card_congr (gaussianSurjectionsEquiv e (Equiv.refl _)),
    gaussianSurjection_option_card]
  have hcard (b : Fin (r + 1)) : Fintype.card {c : Fin (r + 1) // c ≠ b} = r := by
    simpa using Fintype.card_subtype_compl (fun c : Fin (r + 1) => c = b)
  have hc (b : Fin (r + 1)) :
      Nat.card (GaussianSurjections (Fin n) {c : Fin (r + 1) // c ≠ b}) =
        gaussianSurjectionCount n r := by
    let d : {c : Fin (r + 1) // c ≠ b} ≃ Fin r :=
      Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
    exact Nat.card_congr (gaussianSurjectionsEquiv (Equiv.refl _) d)
  simp_rw [hc]
  simp [gaussianSurjectionCount, Nat.mul_comm]

/-- There are no surjections onto more blocks than vertices. -/
theorem gaussianSurjectionCount_eq_zero_of_lt {n r : ℕ} (h : n < r) :
    gaussianSurjectionCount n r = 0 := by
  haveI : IsEmpty (GaussianSurjections (Fin n) (Fin r)) := ⟨fun f => by
    have hc := Fintype.card_le_of_surjective f.val f.property
    simp only [Fintype.card_fin] at hc
    omega⟩
  simp [gaussianSurjectionCount]

/-- A nonempty vertex carrier cannot map to zero blocks. -/
theorem gaussianSurjectionCount_zero_right {n : ℕ} (hn : 0 < n) :
    gaussianSurjectionCount n 0 = 0 := by
  haveI : IsEmpty (GaussianSurjections (Fin n) (Fin 0)) := ⟨fun f => (f.val ⟨0, hn⟩).elim0⟩
  simp [gaussianSurjectionCount]

end TiltedIsing.Impl.RG
