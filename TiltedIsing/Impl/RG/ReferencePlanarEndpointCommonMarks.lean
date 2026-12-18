-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCommonFamily
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointMarkBound
import Mathlib.Tactic

/-! # Coupling-independent coefficients for the retained marks -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The mark conversion ignores all degrees outside the retained even
sector. Thus equality in that sector suffices for equality of the marks. -/
theorem referencePlanar_endpointMarks_eq_of_retained
    (μ ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (h : ∀ f, 2 ≤ f → Even f → ∀ α, μ f α = ν f α) :
    referencePlanar_endpointMarks μ = referencePlanar_endpointMarks ν := by
  funext n α
  cases n with
  | zero => rfl
  | succ n =>
    simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure]
    split_ifs with he
    · rw [h (n + 2) (by omega) he]
    · rfl

/-- Agreement of orderwise coefficients in retained degrees passes through
any two absolutely convergent coupling series to the mark family. -/
theorem referencePlanar_endpointMarks_series_eq_of_retained
    (μ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (g : ℂ)
    (hμ : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤)
    (hν : ∀ f α, (∑' r, (g^(r+1) • ν f α r).variation Set.univ) ≠ ⊤)
    (h : ∀ f, 2 ≤ f → Even f → ∀ α r, μ f α r = ν f α r) :
    referencePlanar_endpointMarks
      (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hμ f α)) =
    referencePlanar_endpointMarks
      (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hν f α)) := by
  apply referencePlanar_endpointMarks_eq_of_retained
  intro f hf he α
  have heq : (fun r => g^(r+1) • μ f α r) = (fun r => g^(r+1) • ν f α r) := by
    funext r
    rw [h f hf he α r]
  ext s hs
  change (∑' r, (g^(r+1) • μ f α r) s) = (∑' r, (g^(r+1) • ν f α r) s)
  exact tsum_congr (fun r => congrArg (fun m => (g^(r+1) • m) s) (h f hf he α r))

end TiltedIsing.Impl.RG
