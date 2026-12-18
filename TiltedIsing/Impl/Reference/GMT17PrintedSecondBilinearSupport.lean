-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
public import TiltedIsing.Impl.Reference.GMT17PrintedLocal
import TiltedIsing.Impl.Reference.GMT17NativeFiniteChecks
import Mathlib.Tactic

/-! # Mixed-color exclusion for the legs of a prepared two-field child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondSlow_mem_firstInner {p : Momentum} (h : p ∈ allowedModes 2) :
    p ∈ allowedModes 1 := by
  intro hz
  change GMT17NativeShell.cutoff 1 p = 0 at hz
  change GMT17NativeShell.cutoff 2 p ≠ 0 at h
  have hNest := GMT17NativeShell.cutoff_mul_next 1 p
  rw [hz, zero_mul] at hNest
  exact h hNest.symm

/-- A surviving first-inner-shell dressed line uses an active incoming
mode, including after multiplication by a finite-difference factor. -/
theorem secondFast_mem_firstInner {z : ℂ} {γ : Fin 4} {p : Momentum}
    (h : covarianceLift 1 z γ p ≠ 0) : p ∈ allowedModes 1 := by
  intro hz
  have h₂ : p ∉ allowedModes 2 := fun h₂ => (secondSlow_mem_firstInner h₂) hz
  change cutoffLift 1 p = 0 at hz
  change ¬ cutoffLift 2 p ≠ 0 at h₂
  have hz₂ := not_ne_iff.mp h₂
  apply h
  simp [covarianceLift, shellLift, hz, hz₂]

/-- On the conserving surface of a prepared quadratic child, two
different Majorana colors cannot survive through either a dressed
fast line or an outgoing slow packet at either slot. The support
test applies independently of the attached remainder multipliers. -/
theorem secondMixedChild_product_eq_zero (z : ℂ) {c : Fin 2 → Fin 4}
    (hc : c 0 ≠ c 1) (p : FreeMomenta 1)
    (B : Fin 2 → Momentum → ℂ)
    (hB : ∀ i q, B i q ≠ 0 → covarianceLift 1 z (c i) q ≠ 0 ∨ q ∈ allowedModes 2) :
    B 0 (torusConservingMomenta c p 0) * B 1 (p 0) = 0 := by
  by_cases h₁ : B 1 (p 0) = 0
  · rw [h₁, mul_zero]
  · have h₁' : p 0 ∈ allowedModes 1 :=
      (hB 1 (p 0) h₁).elim secondFast_mem_firstInner secondSlow_mem_firstInner
    have h₀ : B 0 (torusConservingMomenta c p 0) = 0 := by
      by_contra! h₀
      have h₀' : torusConservingMomenta c p 0 ∈ allowedModes 1 :=
        (hB 0 _ h₀).elim secondFast_mem_firstInner secondSlow_mem_firstInner
      exact mixed_inner_no_conserving_modes 0 hc p h₁' h₀'
    rw [h₀, zero_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
