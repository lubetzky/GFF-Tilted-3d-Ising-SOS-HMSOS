-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasSwitch
import Mathlib.Tactic

/-! # Bounded allowed-family switching

The norm form of the family-switching variant, Proposition 6.9 [`prop:pi_decay`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open TiltedIsing.Impl.Tetris
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier}

/-- The overlap-gas switching inequality implies the uniform-norm form,
with the source factor two and the exceptional connection probability. -/
theorem piDecay_family {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    (F : Finset G.Carrier → ℝ) (hF : ObservableOn A F)
    (K : ℝ) (hK : 0 ≤ K)
    (hL : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K)
    (hM : ∀ X : GasAllowedFamily (G := G) M, |F X.val.val| ≤ K) :
    |expectation π F - expectation ρ F| ≤
      2*K * ∑' p : GasAllowedPair (G := G) L M,
        if gasSwitchExceptional (G := G) A p then pairProbability π ρ p else 0 := by
  have hw := (coloredSwitch π ρ A F hF ⟨K,hL,hM⟩).2.2.2.2
  let e := fun p : GasAllowedPair (G := G) L M =>
    if gasSwitchExceptional (G := G) A p then pairProbability π ρ p else 0
  have hp (p : GasAllowedPair (G := G) L M) : 0 ≤ pairProbability π ρ p :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hs : Summable (pairProbability π ρ) :=
    (probability_summable π).mul_of_nonneg (probability_summable ρ)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
  have he : Summable e := hs.of_nonneg_of_le
    (fun p => by dsimp [e]; split_ifs; exact hp p; exact le_rfl)
    (fun p => by dsimp [e]; split_ifs; exact le_rfl; exact hp p)
  let f := fun p : GasAllowedPair (G := G) L M =>
    if gasSwitchExceptional (G := G) A p then
      pairProbability π ρ p * (|F p.1.val.val| + |F p.2.val.val|) else 0
  have hf0 (p) : 0 ≤ f p := by
    dsimp [f]
    split_ifs
    · exact mul_nonneg (hp p) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    · exact le_rfl
  have hbound (p) : f p ≤ (2*K)*e p := by
    dsimp [f,e]
    split_ifs
    · rw [mul_comm (2*K)]
      exact mul_le_mul_of_nonneg_left (by linarith [hL p.1,hM p.2]) (hp p)
    · simp
  have hf : Summable f := (he.mul_left (2*K)).of_nonneg_of_le hf0 hbound
  apply hw.trans
  change (∑' p, f p) ≤ (2*K)*∑' p, e p
  rw [← tsum_mul_left]
  exact hf.tsum_le_tsum hbound (he.mul_left (2*K))

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
