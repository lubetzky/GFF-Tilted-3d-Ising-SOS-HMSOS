-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchWindow

import Mathlib.Tactic

/-! # Canonical data in the actual ordinary arity sum -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The literal ordinary cutoff at a given canonical branching datum.
The finite internal window and all descendant cutoffs are evaluated
on the same argument as in `ordinaryWickMarkMassAtArity`. -/
noncomputable def ordinaryBranchRow (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (l : Fin d.external → JetLeg) (x : Fin d.external → Pt) : ENNReal :=
  let H : Hist j := fun k => X.history k.val
  let H' : Hist j := fun k => Y.history k.val
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  ∑ v ∈ Item5CenteredAddress.window (a := d.family) (e := [])
    ((F.1.lattice j).internalAt x d.pairs) (Item5CenteredState.selection D j),
    (v.addressChildren (D := D) H H' (X.source j) (Y.source j) d.mask
      (X.paired j).value (Y.paired j).value l x
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w

private theorem fieldRootWindow_arity_le_colorRows (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j r : ℕ) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A (i : Item5FieldRootAddress n []) :=
      (i.2.addressChildren (D := D) (j := j) (fun k => X.history k.val) (fun k => Y.history k.val)
        (X.source j) (Y.source j) i.1.datum.mask (X.paired j).value (Y.paired j).value
        (l ∘ Fin.cast i.1.external_eq) (x ∘ Fin.cast i.1.external_eq)
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w
    (∑ i ∈ ((Item5FieldRootAddress.window (e := []) D j (F.1.lattice j) x).filter
        fun i => i.1.siblings = r + 1), A i) ≤
      ∑' d : {d : JetKernelOneStepColorDatum (r + 2) // d.external = n},
        X.ordinaryBranchRow Y F j τ keep d.val (l ∘ Fin.cast d.property) (x ∘ Fin.cast d.property) := by
  intro w A
  rw [Finset.sum_filter, Item5FieldRootAddress.window, Finset.sum_sigma, Finset.sum_disjSum]
  have h0 : (0 : ℕ) ≠ r + 1 := by omega
  simp only [Item5FieldColor.siblings, h0, ite_false, Finset.sum_const_zero, zero_add]
  let f (d : {d : JetKernelOneStepColorDatum (r + 2) // d.external = n}) :=
    X.ordinaryBranchRow Y F j τ keep d.val (l ∘ Fin.cast d.property) (x ∘ Fin.cast d.property)
  let C (d : (Σ k : ℕ, {d : JetKernelOneStepColorDatum (k + 2) // d.external = n})) :=
    let v : Item5FieldColor n := .inr d
    Item5CenteredAddress.window (a := v.datum.family) (e := [])
      ((F.1.lattice j).internalAt (x ∘ Fin.cast v.external_eq) v.datum.pairs)
      (Item5CenteredState.selection D j)
  let B := ((F.1.lattice j).branch n).filter (fun d => d.1 = r)
  have hfilter :
      (∑ d ∈ (F.1.lattice j).branch n, ∑ v ∈ C d, if d.1 = r then A ⟨.inr d, v⟩ else 0) =
        ∑ d ∈ B, ∑ v ∈ C d, A ⟨.inr d, v⟩ := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d.1 = r <;> simp only [hd, ite_true, ite_false, Finset.sum_const_zero]
  simp only [Nat.add_right_cancel_iff]
  change (∑ d ∈ (F.1.lattice j).branch n, ∑ v ∈ C d,
    if d.1 = r then A ⟨.inr d, v⟩ else 0) ≤ ∑' d, f d
  rw [hfilter]
  let toColor : (d : B) → {d : JetKernelOneStepColorDatum (r + 2) // d.external = n} :=
    fun d => (Finset.mem_filter.mp d.property).2 ▸ d.val.2
  have hInject : Function.Injective toColor := by
    rintro ⟨⟨v, d⟩, hd⟩ ⟨⟨u, e⟩, he⟩ heq
    have hr₁ : v = r := (Finset.mem_filter.mp hd).2
    have hr₂ : u = r := (Finset.mem_filter.mp he).2
    subst v
    subst u
    exact Subtype.ext (congrArg (Sigma.mk r) heq)
  calc
    _ = ∑ d : B, f (toColor d) := by
      rw [← Finset.sum_attach B]
      apply Finset.sum_congr rfl
      rintro ⟨⟨k, d⟩, hd⟩ _
      have hr : k = r := (Finset.mem_filter.mp hd).2
      subst k
      rfl
    _ ≤ ∑' d, f d := by
      simpa only [tsum_fintype (f := fun d : B => f (toColor d))] using
        (ENNReal.tsum_comp_le_tsum_of_injective hInject f)

/-- Remove the exterior average at unit cost and enlarge only the
canonical color cutoff. The complete centered Wick rows and their
child selections remain at the given common cutoff. -/
theorem ordinaryWickMarkMassAtArity_le_colorRows (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j r : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    X.ordinaryWickMarkMassAtArity Y F j r κ b τ keep ≤
      Item5OrdinaryRow.mass (fun u =>
        ∑' d : {d : JetKernelOneStepColorDatum (r + 2) // d.external = u.1 + 1},
          X.ordinaryBranchRow Y F j τ keep d.val
            (u.2.1 ∘ Fin.cast d.property) (u.2.2.val ∘ Fin.cast d.property)) κ b s t := by
  intro s t
  let A (u : Item5OrdinaryRow) :=
    ∑' d : {d : JetKernelOneStepColorDatum (r + 2) // d.external = u.1 + 1},
      X.ordinaryBranchRow Y F j τ keep d.val
        (u.2.1 ∘ Fin.cast d.property) (u.2.2.val ∘ Fin.cast d.property)
  calc
    _ ≤ Item5OrdinaryRow.mass (fun u =>
        ∑ π : Equiv.Perm (Fin (u.1 + 1)), ‖(u.slot.exteriorProbe D π).weight‖ₑ *
          A ⟨u.1, u.2.1 ∘ π, jetRelativePermute π u.2.2⟩) κ b s t := by
      unfold ordinaryWickMarkMassAtArity
      apply Item5OrdinaryRow.mass_mono
      intro u
      apply Finset.sum_le_sum
      intro π _
      apply mul_le_mul_right
      exact fieldRootWindow_arity_le_colorRows X Y F j r τ keep
        (u.2.1 ∘ π) (jetRelativePermute π u.2.2).val
    _ ≤ _ := Item5OrdinaryRow.mass_exteriorProbes_le D A κ b s t

/-- At fixed arity the canonical datum can be summed first. Each datum
keeps its own pinned output labels and positions in the ordinary norm. -/
theorem ordinaryWickMarkMassAtArity_le_tsum_colorMass (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j r : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    X.ordinaryWickMarkMassAtArity Y F j r κ b τ keep ≤
      ∑' d : JetKernelOneStepColorDatum (r + 2),
        Item5OrdinaryRow.mass (fun u =>
          if h : d.external = u.1 + 1 then X.ordinaryBranchRow Y F j τ keep d
            (u.2.1 ∘ Fin.cast h) (u.2.2.val ∘ Fin.cast h) else 0) κ b s t := by
  intro s t
  let I := JetKernelOneStepColorDatum (r + 2)
  let G (d : I) (u : Item5OrdinaryRow) :=
    if h : d.external = u.1 + 1 then X.ordinaryBranchRow Y F j τ keep d
      (u.2.1 ∘ Fin.cast h) (u.2.2.val ∘ Fin.cast h) else 0
  refine (X.ordinaryWickMarkMassAtArity_le_colorRows Y F j r κ b τ keep).trans ?_
  change _ ≤ ∑' d, Item5OrdinaryRow.mass (G d) κ b s t
  have hextend (u : Item5OrdinaryRow) :
      (∑' d : {d : I // d.external = u.1 + 1},
        X.ordinaryBranchRow Y F j τ keep d.val
          (u.2.1 ∘ Fin.cast d.property) (u.2.2.val ∘ Fin.cast d.property)) ≤
        ∑' d, G d u := by
    calc
      _ = ∑' d : {d : I // d.external = u.1 + 1}, G d.val u := by
        apply tsum_congr
        intro d
        simp only [G, dite_eq_left d.property]
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun d => G d u)
  refine (Item5OrdinaryRow.mass_mono hextend κ b s t).trans_eq ?_
  unfold Item5OrdinaryRow.mass
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro u
  split_ifs <;> simp only [tsum_zero, ENNReal.tsum_mul_left]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
