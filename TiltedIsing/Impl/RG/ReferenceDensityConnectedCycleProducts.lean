-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusZeroMode
import Mathlib.Tactic

/-! # Connected products of cutoff-removed free-current factors

A free cycle of order at least three can contribute only at zero transfer.
A two-current factor preserves the zero-transfer mark, as does the
interaction joining opposite transfers. These facts suffice for the
degree count at source order at least three (§5.7.3 [`sec:height-gaussianity`]). -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A connected product of free-current coefficients at source order at
least three vanishes if the one-current coefficients are zero, higher
cycles are supported at zero transfer, and two-current coefficients
conserve transfer. This applies to the fixed-volume ultraviolet limit
after the signed Wick sum has been grouped into its free cycles. -/
theorem referenceDensityConnectedCycleProduct_eq_zero_of_sourceOrder_ge_three
    {m r q : ℕ} (hm : 3 ≤ m) (hslots : m + 2 * r = q)
    (owner : Fin q → Fin m ⊕ Fin r) (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph owner owner σ).Connected)
    {B : Type*} [Fintype B] (block : Fin q → B) (A : B → ℂ)
    (p : Fin q → ℤ × ℤ) (z : Fin m ⊕ Fin r → Bool)
    (hz : ∀ i, z (owner i) = decide (p i = 0))
    (s : Fin q) (hs : p s ≠ 0)
    (hlinear : ∀ i, σ i = i → A (block i) = 0)
    (hpair : ∀ i, σ (σ i) = i → p (σ i) = -p i)
    (hlong : ∀ i, σ (σ i) ≠ i → p i ≠ 0 → A (block i) = 0) :
    (∏ b, A b) = 0 := by
  classical
  by_contra hne
  have hn (i : Fin q) : A (block i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hne _ (Finset.mem_univ _)
  have hfixed (i : Fin q) : σ i ≠ i := fun hi => hn i (hlinear i hi)
  have hzero (i : Fin q) (hi : σ (σ i) ≠ i) : p i = 0 := by
    by_contra hp
    exact hn i (hlong i hi hp)
  have hmark (i : Fin q) : z (owner (σ i)) = z (owner i) := by
    simp only [hz]
    by_cases hi : σ (σ i) = i
    · simp [hpair i hi]
    · have hi' : σ (σ (σ i)) ≠ σ i := fun h => hi (σ.injective h)
      simp [hzero i hi, hzero (σ i) hi']
  have hall := referenceDensityConnectedWick_zeroTransfer_eq_false owner σ z hmark hconn
    (owner s) (by simp [hz, hs])
  have hinv : Function.Involutive σ := by
    intro i
    by_contra hi
    simpa [hz, hzero i hi] using hall (owner i)
  rcases referenceDensityConnectedWickTwoCycles_vacuum_or_tree owner σ hslots hinv hfixed hconn with
    h | ⟨h, _⟩ <;> omega

end TiltedIsing.Impl.RG
