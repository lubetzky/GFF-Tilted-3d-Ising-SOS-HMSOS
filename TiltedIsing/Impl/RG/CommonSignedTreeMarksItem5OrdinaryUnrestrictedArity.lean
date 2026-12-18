-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUniversalTag
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTaylorArityBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineArityBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchArityStep

import Mathlib.Tactic

/-! # The unrestricted inherited ordinary arity count on both charts -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- An artificial universal tag adds at most one choice per sibling.
A fixed enlargement of the ordinary activity absorbs this count.
The marked activity appears linearly even at zero. -/
theorem item5_universalTag_arity_le (r : ℕ) {x q E : ℝ}
    (hx : 0 ≤ x) (hq : 0 ≤ q) (hqx : q ≤ 2 * x) (hE : 0 ≤ E) :
    ((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal x ^ (r + 1)) +
      ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
        (ENNReal.ofReal E * ENNReal.ofReal q * ENNReal.ofReal x ^ r) ≤
      ((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal (4 * x) ^ (r + 1)) := by
  have hcard : 1 + 2 * ((r : ℝ) + 1) ≤ (4 : ℝ) ^ (r + 1) := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith only [ih, show 0 ≤ (r : ℝ) from Nat.cast_nonneg _]
  have hreal :
      E * x ^ (r + 1) + ((r : ℝ) + 1) * (E * q * x ^ r) ≤ E * (4 * x) ^ (r + 1) := by
    calc
      _ ≤ E * x ^ (r + 1) + ((r : ℝ) + 1) * (E * (2 * x) * x ^ r) := by
        gcongr
      _ = (1 + 2 * ((r : ℝ) + 1)) * (E * x ^ (r + 1)) := by rw [pow_succ]; ring
      _ ≤ (4 : ℝ) ^ (r + 1) * (E * x ^ (r + 1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [mul_pow]; ring
  rw [mul_assoc ((r + 2 : ℕ) : ENNReal) ((r + 1 : ℕ) : ENNReal), ← mul_add]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hx,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 4 * x),
    ← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_mul hE,
    ← ENNReal.ofReal_mul hE, ← ENNReal.ofReal_mul (by positivity : 0 ≤ E * q),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (r + 1)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_add, Nat.cast_one] using hreal)

namespace Item5PrimitivePrefix

/-- On the Taylor chart the unrestricted inherited arity mass uses only
the two untouched predecessor budgets and the marked predecessor budget. -/
theorem ordinaryWickMarkMassAtArity_taylor_all_le_of_joined
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (hD : D.loc = .taylor) (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1))
    (hX₀ : (X.history 0).2 = 0) (hY₀ : (Y.history 0).2 = 0)
    {κ τ c₁ cΓ b δ xR E : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hxR : 0 ≤ xR) (hE : 0 ≤ E) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let θ := Real.sqrt cΓ / b
    let lam := c₁ / cΓ
    let all := fun _ : List (Option ℕ) => True
    let N (P : Item5RemainderSlot → Item5AddressFamily) :=
      Item5OrdinaryRow.mass (fun u => (P u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ all)) κ b s s
    JetKernelTreeShellControl (X.paired (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) →
    ζ ≠ 0 → ‖ζ‖ ≤ 2 → a + 4 * θ ≤ 1 →
    ‖(X.history (j + 1)).1‖ ≤ δ →
    (∀ P : Item5PrimitivePrefix D, P = X ∨ P = Y →
      N (P.addressRemainder (j + 1)) ≤ ENNReal.ofReal xR) →
    N (X.addressRemainderChange Y (j + 1)) ≤ ENNReal.ofReal E →
    let x := xR + (6 * b ^ 2 + 5 * b ^ 4) * δ
    X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ all ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal (4 * x) ^ (r + 1))) := by
  intro s H ζ a θ lam all N S hζ hζ₂ hreserve hc hOr hMark x
  rw [X.ordinaryWickMarkMassAtArity_eq_universalTag Y F (j + 1) r (Nat.succ_ne_zero j) hX₀ hY₀]
  let tag := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ (Set.univ : Set (Option ℕ))
  have hle (P : Item5RemainderSlot → Item5AddressFamily) :
      Item5OrdinaryRow.mass (fun u => (P u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ tag)) κ b s s ≤ N P :=
    Item5OrdinaryRow.mass_mono (fun u => by
      unfold Item5AddressFamily.cutoffMass
      exact Finset.sum_le_sum fun i _ => mul_le_mul_right (by
        simp only [Item5AddressFamily.allSegmentsWeight, all, ite_true]
        split
        · exact le_rfl
        · exact bot_le) _) κ b s s
  have h := X.ordinaryWickMarkMassAtArity_taylor_le_of_joined Y F j r hD hh hg Set.univ
    hκ hτ hb hΓ hδ hδ hxR hxR S hζ hζ₂ hreserve hc (fun _ => hc)
    (fun P hp => ⟨hOr P hp, (hle _).trans (hOr P hp)⟩) hMark ((hle _).trans hMark)
  refine h.trans (mul_le_mul_right ?_ _)
  exact item5_universalTag_arity_le r (show 0 ≤ x from by dsimp only [x]; positivity)
    (show 0 ≤ x from by dsimp only [x]; positivity)
    (show x ≤ 2 * x from le_mul_of_one_le_left (by dsimp only [x]; positivity) (by norm_num)) hE

/-- On the sine chart the unrestricted inherited arity mass uses the
moved-slope radius of the common ordinary Gram realization. -/
theorem ordinaryWickMarkMassAtArity_sine_all_le_of_joined
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (hD : D.loc = .sine) (hh : X.history (j + 1) = Y.history (j + 1))
    (hg : X.paired (j + 1) = Y.paired (j + 1))
    (hX₀ : (X.history 0).2 = 0) (hY₀ : (Y.history 0).2 = 0)
    {κ τ c₁ cΓ M b δ xR E : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₀ : δ ≤ 1) (hxR : 0 ≤ xR) (hE : 0 ≤ E) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let c := (X.history (j + 1)).1
    let z := (X.history (j + 1)).2
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let θ := Real.sqrt cΓ / b
    let lam := c₁ / cΓ
    let all := fun _ : List (Option ℕ) => True
    let N (P : Item5RemainderSlot → Item5AddressFamily) :=
      Item5OrdinaryRow.mass (fun u => (P u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ all)) κ b s s
    ∀ (S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M),
    ζ ≠ 0 → a + 4 * θ ≤ 1 →
    ‖c‖ ≤ δ → ‖z‖ ≤ δ →
    (∀ P : Item5PrimitivePrefix D, P = X ∨ P = Y →
      N (P.addressRemainder (j + 1)) ≤ ENNReal.ofReal xR) →
    N (X.addressRemainderChange Y (j + 1)) ≤ ENNReal.ofReal E →
    let x := xR + (max 1 M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))) * δ
    X.ordinaryWickMarkMassAtArity Y F (j + 1) r κ b τ all ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹) *
        (((r + 2 : ℕ) : ENNReal) * (ENNReal.ofReal E * ENNReal.ofReal (4 * x) ^ (r + 1))) := by
  intro s H ζ c z a θ lam all N S hζ hreserve hc hz hOr hMark x
  rw [X.ordinaryWickMarkMassAtArity_eq_universalTag Y F (j + 1) r (Nat.succ_ne_zero j) hX₀ hY₀]
  let tag := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ (Set.univ : Set (Option ℕ))
  have hle (P : Item5RemainderSlot → Item5AddressFamily) :
      Item5OrdinaryRow.mass (fun u => (P u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ tag)) κ b s s ≤ N P :=
    Item5OrdinaryRow.mass_mono (fun u => by
      unfold Item5AddressFamily.cutoffMass
      exact Finset.sum_le_sum fun i _ => mul_le_mul_right (by
        simp only [Item5AddressFamily.allSegmentsWeight, all, ite_true]
        split
        · exact le_rfl
        · exact bot_le) _) κ b s s
  have ht : ‖c‖ + ‖z‖ ≤ 2 * δ := by linarith only [hc, hz]
  have h := X.ordinaryWickMarkMassAtArity_sine_le_of_joined Y F j r hD hh hg Set.univ
    hκ hτ hb hΓ hδ hδ₀ (by positivity : 0 ≤ 2 * δ) hxR hxR S hζ hreserve hc hz (fun _ => ht)
    (fun P hp => ⟨hOr P hp, (hle _).trans (hOr P hp)⟩) hMark ((hle _).trans hMark)
  refine h.trans (mul_le_mul_right ?_ _)
  let C := max 1 M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  have hC : 0 ≤ C := by
    unfold C
    exact mul_nonneg (zero_le_one.trans (le_max_left 1 M)) (by positivity)
  have hx : 0 ≤ x := add_nonneg hxR (mul_nonneg hC hδ)
  have hq : 0 ≤ xR + C * (2 * δ) := add_nonneg hxR (mul_nonneg hC (by positivity))
  have hqx : xR + C * (2 * δ) ≤ 2 * x := by
    change xR + C * (2 * δ) ≤ 2 * (xR + C * δ)
    linarith only [hxR]
  exact item5_universalTag_arity_le r hx hq hqx hE

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
