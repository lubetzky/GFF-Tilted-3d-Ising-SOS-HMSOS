-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitAllocations

import all TiltedIsing.Impl.RG.RouteBRecurrenceInheritedWick
import Mathlib.Tactic

/-! # The inherited scalar switch sum on the original cutoff -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Sum the past scalar switches inside each allocation so that the
selected child's marked incoming mass is paid once at that allocation. -/
theorem packet9_pastVacuumRows_le_inheritedProducts
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hG : D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁ cΓ M) :
    let d := j + 1
    let X := P.toPrimitive
    let Y := Q.toPrimitive
    let L (u : Option (Fin d)) := u.elim X (fun t => X.replaceBefore Y t.val)
    let R (u : Option (Fin d)) := X.replaceBefore Y (u.elim 0 (fun t => t.val + 1))
    let s := infraredScale D.shell d
    let ζ u := 1 + KernelChart.z (fun a : Fin (d + 1) => (L u).history a.val)
    let S u r (owner : Fin (m + 1) → Fin (r + 1)) k i :=
      packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i
    let E u r (k i : Fin (r + 1)) :=
      inheritedEmptyChildBudget (L u) (R u) j F κ τ b (M * s) (fun _ => True) k i
    let B u r (owner : Fin (m + 1) → Fin (r + 1)) k i :=
      if i ∈ Set.range owner then S u r owner k i else E u r k i
    let C r (owner : Fin (m + 1) → Fin (r + 1)) :=
      let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ *
        (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))))
    (∀ u, ζ u ≠ 0 ∧ 4 * (Real.sqrt (cΓ / ‖ζ u‖) / b) ≤ 1 / 2) →
    (∀ u r owner k i, i ∈ Set.range owner → S u r owner k i < ⊤) →
    (∀ u r k i, E u r k i < ⊤) →
    (∑ u ∈ Finset.univ.erase (some (Fin.last d)),
      packet9RouteBWeightedRootedVacuumMass P Q A κ τ d F u) ≤
      ∑' r, ∑ owner, ∑ k, C r owner *
        (ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) * ∑ u, ∏ i, B u r owner k i) := by
  intro d X Y L R s ζ S E B C hζ hS hE
  let V := packet9RouteBWeightedRootedVacuumMass P Q A κ τ d F
  let K (r : ℕ) := ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r)
  let W (u : Option (Fin d)) (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1)) :=
    ∏ i, B u r owner k i
  have hrow (u : Option (Fin d)) : V (u.map Fin.castSucc) ≤
      ∑' r, ∑ owner, ∑ k, C r owner * (K r * W u r owner k) := by
    have hmark : u.map Fin.castSucc ≠ some (Fin.last d) := by
      cases u with
      | none => simp
      | some t =>
        intro he
        have hn := congrArg Fin.val (Option.some.inj he)
        exact t.isLt.ne hn
    have h := packet9_pastVacuumMass_le_inheritedAllocations P Q j F A (u.map Fin.castSucc) hmark
      hb hκ hRate hWide hθ hθ' h₁ hΓ hM hG
    have hz := hζ u
    have hsu := hS u
    have heu := hE u
    cases u <;>
      simp only [V, K, W, B, S, E, C, ζ, d, X, Y, L, R, s,
        Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, Fin.val_castSucc]
        at h hz hsu heu ⊢ <;>
      exact h hz.1 hz.2 hsu heu
  change (∑ u ∈ Finset.univ.erase (some (Fin.last d)), V u) ≤ _
  rw [sum_erase_last_switch j V]
  refine (Finset.sum_le_sum fun u _ => hrow u).trans_eq ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun r => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun owner _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

end TiltedIsing.Impl.RG.Weak51
end
