-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitChildAllocations
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitChildProducts
public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitDecay

import Mathlib.Tactic

/-! # The arity sum of the child-marked scalar birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The scalar child mark gives the observation-scale decay once the
selected activity and untouched siblings have their subword prices. -/
theorem packet9_vacuumChildExit_le_of_subwordCaps
    (D : KernelChart) (m : ℕ) {κ τ b κWide c₁ cΓ M θ δo K Cmark : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ + τ) (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hθ₂ : 2 * θ ≤ 1 / 4)
    (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδo : 0 ≤ δo) (hδo' : δo ≤ 1) (hsmall : c₁ / cΓ * δo ≤ 1) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (J l j : ℕ), j+1 = J+l →
    ∀ (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ),
    let d := j+1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d+1)
    let Z {r : ℕ} (k i : Fin (r+1)) := if i < k then Y else X
    let s := infraredScale D.shell d
    let H (T : Item5PrimitivePrefix D) : Hist d := fun a => T.history a.val
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let U r (k i : Fin (r+1)) := if i = k then packet9FreshSelectedCover X Y d F τ
      else packet9SourcedCutoffInput (D := D) (H (Z k i)) ((Z k i).source d) F τ (fun _ => True) ((Z k i).addressRemainder d)
    let E r (k i : Fin (r+1)) := ∑ c ∈ Item5CenteredState.selection D d [], ∑' n, ∑ l,
      (if i = k then emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b (M*s) (fun _ => True) c
      else emptyChildLabelMass (Z k i) (Z k i) j F κ τ b (M*s) (fun _ => True) k i c) n l
    let S r (owner : Fin (m+1) → Fin (r+1)) k i :=
      packet9TestedPositiveCoverMass (U r k i) (fun t => A (item5AllocationSlotsEquiv owner i t).val) κ b s
    let a := (17 / 16 : ℝ) * (Real.sqrt (cΓ / ‖ζ‖) / b)
    let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
    D.item5ShellControl d (X.paired d) κWide c₁ cΓ M →
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 → 4 * a ≤ 1 / 2 →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X d F τ (fun _ => True)) κ b s s < ⊤ →
    (∀ (r : ℕ) (k i : Fin (r+1)), i ≠ k → Item5OrdinaryRow.mass
      ((Z k i).inheritedOrdinaryRegularRows (Z k i) d F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∀ (r : ℕ) (k i : Fin (r+1)), i ≠ k → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => (Z k i).inheritedTaylorChild (Z k i) d F τ (fun _ => True) k i (v.1+1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ r (k i : Fin (r+1)), E r k i ≤ if i = k then ENNReal.ofReal (max 1 Cmark * g) else ENNReal.ofReal δo) →
    (∀ r owner k i, i ∈ Set.range owner →
      let q := (item5AllocationSlots owner i).length - 1
      S r owner k i ≤ ENNReal.ofReal (packet9RouteBSubwordWeight D.shell θ J q
        (if i = k then none else some 0) * decay (1 / 4)^l * K)) →
    packet9RouteBLastVacuumMassByMark P Q d F A κ τ false ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4)^l) := by
  obtain ⟨C, hC, hArity⟩ := packet9_pastVacuumAritySeries_le_observationDecay
    (Cmark := Cmark) (K := K) D.shell m (div_nonneg h₁.le hΓ.le) (div_nonneg hΓ.le h₁.le)
    hθ hθ' hδo hδo' hsmall (zero_le_one.trans hK) hθm
  refine ⟨C, hC, ?_⟩
  intro P Q J l j hj F A d X Y Z s H ζ ξ U E S a g hScaled hζ hξ hmax hReserve hMarked hReg hTaylor hE hS
  have hbound := packet9_vacuumChildBirth_le_allocations P Q j F A hb hκ hRate hWide hθ hθ' h₁ hΓ hM
    hScaled hζ hξ hmax hReserve hMarked hReg hTaylor
    (fun r owner k i hi => (hS r owner k i hi).trans_lt ENNReal.ofReal_lt_top)
    (fun r k i => (hE r k i).trans_lt (by split <;> exact ENNReal.ofReal_lt_top))
  let B r (owner : Fin (m+1) → Fin (r+1)) (k : Fin (r+1)) i := if i ∈ Set.range owner then
    S r owner k i else E r k i
  let p r (owner : Fin (m+1) → Fin (r+1)) :=
    (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
  refine hbound.trans ?_
  have hd : d = J+l := hj
  change (∑' r, ∑ owner, ∑ k, ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ *
    (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
    ((cΓ/c₁)^((1-θ)*(p r owner : ℝ)) * s ^ (-(2*θ*(p r owner : ℝ))))) *
    (ENNReal.ofReal ((c₁/cΓ)^r * (1/2 : ℝ)^r) * ∏ i, B r owner k i)) ≤ _
  rw [show s = infraredScale D.shell (J+l) from congrArg (infraredScale D.shell) hd]
  apply hArity J l (fun r owner k => ∏ i, B r owner k i)
  intro r owner k
  let active := Finset.univ.filter (fun i : Fin (r+1) => i ∈ Set.range owner)
  have he : active = Finset.univ.image owner := by ext i; simp [active, Set.mem_range]
  have hprod := packet9_birthVacuumChildProduct_le_of_subwordCaps (Cmark := Cmark) D.shell J l owner k hθ₂ hK hδo (B r owner k)
  dsimp only at hprod
  rw [show (Finset.univ.filter (fun i : Fin (r+1) => i ∈ Set.range owner)) =
    Finset.univ.image owner from he] at hprod
  apply hprod
  · intro i hi
    rw [← he]
    by_cases hs : i ∈ Set.range owner
    · simpa only [B, active, Finset.mem_filter, Finset.mem_univ, true_and, hs, ite_true, ite_eq_right hi] using
        hS r owner k i hs
    · simpa only [B, active, Finset.mem_filter, Finset.mem_univ, true_and, hs, ite_false, ite_eq_right hi] using
        hE r k i
  · rw [← he]
    by_cases hs : k ∈ Set.range owner
    · simpa only [B, active, Finset.mem_filter, Finset.mem_univ, true_and, hs, ite_true, ite_eq_left rfl] using
        hS r owner k k hs
    · simpa only [B, active, Finset.mem_filter, Finset.mem_univ, true_and, hs, ite_false, ite_eq_left rfl, if_true, g] using
        hE r k k

end TiltedIsing.Impl.RG.Weak51
end
