-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedMixedOccurrenceMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYFieldShell

/-! # One marked replacement in a mixed Route B occurrence -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Adapted tested summability provides the absolute mass of either replacement
on its fixed degree. Other marked children can retain their existing position
mass while the same occurrence is tested at the outgoing shell. -/
theorem sourceRGRawFieldOccurrence_tested_eq_of_markedPositionMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {r q n : ℕ} (hn : 2 ≤ n) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ t, 2 ≤ (a.words t).length) (heven : ∀ t, Even (a.words t).length)
    (i root : Fin (r + 1)) (mask : (t : Fin (r + 1)) → (Fin (a.words t).length → JetLeg) → Prop)
    (K : Fin (r + 1) → SourceRGRawKernel) (U V : SourceRGRawKernel)
    (marked : Finset (Fin (r + 1))) (hi : i ∈ marked) (hroot : root ∈ marked)
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (hordinary : ∀ t, t ∉ marked → ∃ W : JetKernel D.shell.p,
      W.FiniteAt κ ρ (infraredScale D.shell j) ∧ K t = W.value)
    (hmarked : ∀ t, t ∈ marked → t ≠ i → Summable (fun y :
      Fin (a.words t).length → JetLeg × (ℤ × ℤ) =>
        ‖K t (a.words t).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖))
    (hTest : RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (a.words i).length U V)
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t α, ∀ᵐ p ∂(φ t α).spectralMeasure, p ∈ jetAdaptedLowRegion D (j + 1))
    (hPair : ∀ ψ : JetLowFamily Real.pi (a.words i).length,
      (∀ t α, ∀ᵐ p ∂(ψ t α).spectralMeasure, p ∈ jetAdaptedLowRegion D j) →
      (i ≠ root → ∃ t, ∀ l, Summable (fun x => ‖ψ.jetValue t l x‖)) →
      (∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then U (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t)) =
      ∑ w : Fin (a.words i).length → JetLeg, ∑' x,
        (if mask i w then V (a.words i).length w x else 0) *
          ∏ t, ψ.jetValue t (w t) (x t)) :
    let g := sourceRGPairing D shells j
    let inputs (Y : SourceRGRawKernel) := sourceRGRawMaskedInput a mask (Function.update K i Y)
    (∑ α : Fin n → JetLeg, ∑' x,
      jetKernelOneStepAlternatingContraction a g.value (inputs U) α x *
        ∏ t, φ.jetValue t (α t) (x t)) =
    ∑ α : Fin n → JetLeg, ∑' x,
      jetKernelOneStepAlternatingContraction a g.value (inputs V) α x *
        ∏ t, φ.jetValue t (α t) (x t) := by
  intro g inputs
  apply sourceRGRawFieldOccurrence_tested_eq_of_adapted_tests D shells j H hn a
    (Nat.succ_pos r) heven i root mask K U V φ hφ hPair
  intro Y hY C hC
  obtain ⟨_, ⟨G⟩⟩ := H.1
  apply sourceRGRawCompleteMajorant_of_markedPositionMass G hs hρ a hlen mask
    (Function.update K i Y) marked root hroot _ _ C hC
  · intro t ht
    have hti : t ≠ i := fun e => ht (e.symm ▸ hi)
    simpa only [Function.update_of_ne hti] using hordinary t ht
  · intro t ht
    by_cases hti : t = i
    · subst t
      have hBoth := hTest.adaptedPositionMass D j (a.words i).length
      rcases (show Y = U ∨ Y = V from by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hY) with hYU | hYV
      · simpa only [Function.update_self, hYU] using hBoth.1
      · simpa only [Function.update_self, hYV] using hBoth.2
    · simpa only [Function.update_of_ne hti] using hmarked t ht hti

end TiltedIsing.Impl.RG
