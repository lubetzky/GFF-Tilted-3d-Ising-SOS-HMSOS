-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSources

import TiltedIsing.Impl.RG.RouteBTestedPredecessor

/-! # Chronological incoming bounds for the sourced children -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The selected sourced child uses its subword's marked incoming
mass across all inherited switches. The lower order can use larger
spatial rates at the same cutoff. -/
theorem packet9_inheritedMarkedChild_sum_le_incoming
    {D : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion D)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    {κ κ' τ τ' b : ℝ} (hκ : κ ≤ κ') (hτ : τ ≤ τ') (hb : 0 ≤ b) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let left (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Z t.val)
    let right (u : Option (Fin (j + 1))) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    (∑ u, packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True)
        ((left u).addressRemainderChange (right u) (j + 1)))
      A κ b (infraredScale D.shell (j + 1))) ≤
      packet9RouteBTailIncomingMass Y P A F κ' b τ' (j + 1) none := by
  intro X Z left right
  let s := infraredScale D.shell (j + 1)
  let mass (κ τ : ℝ) (u : Option (Fin (j + 1))) :=
    packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True)
        ((left u).addressRemainderChange (right u) (j + 1))) A κ b s
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  calc
    _ ≤ ∑ u, mass κ' τ' u := Finset.sum_le_sum fun u _ =>
      packet9RemainderCutoff_testedCoverMass_mono_rates F (fun _ => True)
        ((left u).addressRemainderChange (right u) (j + 1)) A hκ hτ hb hs
    _ = _ := by
      refine Eq.trans (Finset.sum_congr rfl ?_)
        (packet9RouteBTailIncomingMass_marked_eq_sum Y P A F hb j).symm
      intro u _
      cases u <;> rfl

private theorem unmarkedChildRemainder_eq_incoming
    {D : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion D)
    (A : Fin (q + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    (u : Option (Fin (j + 1))) {r : ℕ} (k i : Fin r) (κ b τ : ℝ) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let L := u.elim X (fun t => X.replaceBefore Z t.val)
    let R := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    let s := infraredScale D.shell (j + 1)
    let side := if i < k then some (u.elim 0 (fun t => t.val + 1) + 1)
      else u.elim (some 0) (fun t => some (t.val + 1))
    packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True)
        (if i < k then R.addressRemainder (j + 1) else L.addressRemainder (j + 1)))
      A κ b s = packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) side := by
  intro X Z L R s side
  unfold side packet9RouteBTailIncomingMass
  cases u with
  | none =>
    by_cases hik : i < k <;>
      simp only [Option.elim_none, hik, ite_true, ite_false, Nat.zero_add, Nat.zero_min, L, R, X, Z, s]
  | some t =>
    have h₀ : t.val ≤ j + 1 := t.isLt.le
    have h₁ : t.val + 1 ≤ j + 1 := t.isLt
    by_cases hik : i < k <;>
      simp only [Option.elim_some, hik, ite_true, ite_false, Nat.min_eq_left h₀, Nat.min_eq_left h₁,
        L, R, X, Z, s]

/-- An unmarked sourced child of order at least two uses the incoming
mass of exactly the corresponding prefix. Its history and source
table enter the prepared input and the local singleton is absent. -/
theorem packet9_inheritedUnmarkedChild_le_incoming
    {D : KernelChart} {q : ℕ} (Y P : Item5PrescribedExpansion D)
    (A : Fin (q + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    (u : Option (Fin (j + 1))) {r : ℕ} (k i : Fin r)
    {κ κ' τ τ' b : ℝ} (hκ : κ ≤ κ') (hτ : τ ≤ τ') (hb : 0 ≤ b) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let L := u.elim X (fun t => X.replaceBefore Z t.val)
    let R := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    let H : Hist (j + 1) := fun a => L.history a.val
    let s := infraredScale D.shell (j + 1)
    let side := if i < k then some (u.elim 0 (fun t => t.val + 1) + 1)
      else u.elim (some 0) (fun t => some (t.val + 1))
    packet9TestedPositiveCoverMass
      (packet9SourcedCutoffInput (D := D) H (L.source (j + 1)) F τ (fun _ => True)
        (if i < k then R.addressRemainder (j + 1) else L.addressRemainder (j + 1)))
      A κ b s ≤ packet9RouteBTailIncomingMass Y P A F κ' b τ' (j + 1) side := by
  intro X Z L R H s side
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  refine (packet9SourcedCutoffInput_testedMany_le H (L.source (j + 1)) F τ _ A hb hs).trans ?_
  refine (packet9RemainderCutoff_testedCoverMass_mono_rates
    F (fun _ => True) _ A hκ hτ hb hs).trans_eq ?_
  exact unmarkedChildRemainder_eq_incoming Y P A F j u k i κ' b τ'

/-- A singleton unmarked sourced child charges its local density
against its allocated test and uses the matching prefix for the remainder. -/
theorem packet9_inheritedSingletonChild_le_local_add_incoming
    {D : KernelChart} (Y P : Item5PrescribedExpansion D)
    (A : Fin 1 → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    (u : Option (Fin (j + 1))) {r : ℕ} (k i : Fin r)
    {κ κ' τ τ' b C N : ℝ} (hκ₀ : 0 ≤ κ) (hκ : κ ≤ κ') (hτ : τ ≤ τ') (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hA : Summable (fun e => ‖A 0 e‖)) (hN : (∑' e, ‖A 0 e‖) ≤ N) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let L := u.elim X (fun t => X.replaceBefore Z t.val)
    let R := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    let H : Hist (j + 1) := fun a => L.history a.val
    let s := infraredScale D.shell (j + 1)
    let side := if i < k then some (u.elim 0 (fun t => t.val + 1) + 1)
      else u.elim (some 0) (fun t => some (t.val + 1))
    (∀ e v w, ‖L.source (j + 1) e v w‖ ≤ C) →
    packet9TestedPositiveCoverMass
      (packet9SourcedCutoffInput (D := D) H (L.source (j + 1)) F τ (fun _ => True)
        (if i < k then R.addressRemainder (j + 1) else L.addressRemainder (j + 1)))
      A κ b s ≤
      ‖1 + KernelChart.z H‖ₑ *
        ENNReal.ofReal ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) +
      packet9RouteBTailIncomingMass Y P A F κ' b τ' (j + 1) side := by
  intro X Z L R H s side hΓ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine (packet9SourcedCutoffInput_testedSingleton_le (Nat.succ_ne_zero j)
    H (L.source (j + 1)) F τ _ A hκ₀ hb hs hC hΓ hA hN).trans ?_
  refine add_le_add le_rfl ?_
  refine (packet9RemainderCutoff_testedCoverMass_mono_rates
    F (fun _ => True) _ A hκ hτ hb hs.le).trans_eq ?_
  exact unmarkedChildRemainder_eq_incoming Y P A F j u k i κ' b τ'

end TiltedIsing.Impl.RG.Weak51
end
