-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedWick
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSum

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps

/-! # The chronological allocation series for the inherited branches -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The tested allocated sourced child. The selected child uses the marked
remainder. The other children prepare the appropriate left or right prefix. -/
@[expose] noncomputable def packet9InheritedSourcedChildActivity
    {D : KernelChart} {m r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ b τ : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (owner : Fin (m + 1) → Fin r) (k i : Fin r) : ENNReal :=
  let H : Hist (j + 1) := fun a => X.history a.val
  let U := if i = k then
    packet9RemainderCutoffKernel D F τ (fun _ => True) (X.addressRemainderChange Y (j + 1))
    else packet9SourcedCutoffInput (D := D) H (X.source (j + 1)) F τ (fun _ => True)
      (if i < k then Y.addressRemainder (j + 1) else X.addressRemainder (j + 1))
  packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val)
    κ b (infraredScale D.shell (j + 1))

private theorem sum_switches_commute {U : Type} [Fintype U] {m : ℕ}
    (C : ∀ r, (Fin (m + 1) → Fin (r + 2)) → ENNReal)
    (B : U → ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → ENNReal) :
    (∑ u, ∑' r, ∑ owner, ∑ k, C r owner * B u r owner k) =
      ∑' r, ∑ k, ∑ owner, C r owner * ∑ u, B u r owner k := by
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun r => ?_
  calc
    _ = ∑ owner, ∑ k, C r owner * ∑ u, B u r owner k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun owner _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
    _ = _ := Finset.sum_comm

/-- The whole inherited branching mass uses the actual child activities
on one common cutoff. The switch sum occurs inside each ordered
allocation, where exactly its selected child carries the mark. -/
theorem packet9_inheritedWickBranch_le_of_finiteChildActivities
    {D : KernelChart} {m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i,
      Fin (d.family.words i).length)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    {κ b τ κWide c₁ cΓ M θ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) :
    let X := P.toPrimitive
    let Y := Q.toPrimitive
    let s := infraredScale D.shell (j + 1)
    let L (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Y t.val)
    let R (u : Option (Fin (j + 1))) := X.replaceBefore Y (u.elim 0 (fun t => t.val + 1))
    let ζ u := 1 + ((L u).history (j + 1)).2
    let S u r (owner : Fin (m + 1) → Fin (r + 2)) k i :=
      packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i
    let E u r (k i : Fin (r + 2)) :=
      inheritedEmptyChildBudget (L u) (R u) j F κ τ b (M * s) (fun _ => True) k i
    let C r (owner : Fin (m + 1) → Fin (r + 2)) :=
      let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
        (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ)))) *
      (ENNReal.ofReal (item5InheritedAllocationFactor (first :: rest)
        (owner ∘ Fin.cast (congrArg (· + 1) hw))) *
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)))
    (∀ u, D.item5ShellControl (j + 1) ((L u).paired (j + 1)) κWide c₁ cΓ M) →
    (∀ u, ζ u ≠ 0 ∧ 1 / Real.sqrt (2 * ‖ζ u‖) + 4 * (Real.sqrt (cΓ / ‖ζ u‖) / b) ≤ 1) →
    (∀ u r owner k i, i ∈ Set.range owner → S u r owner k i < ⊤) →
    (∀ u r k i, E u r k i < ⊤) →
    packet9RouteBInheritedWickMass Q P A F κ b τ j false ≤
      ∑' r, ∑ k : Fin (r + 2), ∑ owner : Fin (m + 1) → Fin (r + 2),
        C r owner * ∑ u, ∏ i, if i ∈ Set.range owner then S u r owner k i else E u r k i := by
  intro X Y s L R ζ S E C hg hz hS hE
  let B u r (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2)) :=
    ∏ i, if i ∈ Set.range owner then S u r owner k i else E u r k i
  have hrow (u : Option (Fin (j + 1))) :
      packet9RouteBInheritedWickMassAt Q P A F κ b τ j false u ≤
        ∑' r, ∑ owner : Fin (m + 1) → Fin (r + 2), ∑ k : Fin (r + 2), C r owner * B u r owner k := by
    let birth := u.map Fin.val
    have hbirth : ∀ k, birth = some k → k < j + 1 := by
      intro k hk
      cases u with
      | none => simp [birth] at hk
      | some t => exact (Option.some.inj hk) ▸ t.isLt
    have hOrd r k i := packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget
      (L u) (R u) j F κ τ b M (r := r + 2) k i (hE u r k i)
    have h := packet9_testedInheritedBranch_le_of_childActivities X Y j birth hbirth
      pivot A F first rest hw hκ hb hτ hRate hWide hθ hθ' h₁ hΓ hM
    have hg' := hg u
    have hz' := hz u
    have hS' := hS u
    have hE' := hE u
    cases u <;>
      simpa only [packet9RouteBInheritedWickMassAt, packet9InheritedSourcedChildActivity,
        infraredScale_succ D.shell (j + 1), B, C, S, E, L, R, X, Y, s, birth,
        Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, Nat.succ_eq_add_one] using
        h hg' hz'.1 hz'.2 (fun r k i => (hOrd r k i).1) (fun r k i => (hOrd r k i).2) hS' hE'
  unfold packet9RouteBInheritedWickMass
  calc
    _ ≤ ∑ u, ∑' r, ∑ owner, ∑ k, C r owner * B u r owner k := Finset.sum_le_sum fun u _ => hrow u
    _ = _ := sum_switches_commute C B

end TiltedIsing.Impl.RG.Weak51
end
