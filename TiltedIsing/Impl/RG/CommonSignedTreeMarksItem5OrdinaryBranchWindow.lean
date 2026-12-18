-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExteriorMass

import Mathlib.Tactic

/-! # The actual branching window at a later ordinary shell -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

/-- At a positive shell after the birth, summing the actual ordinary
window reduces to its original child marks. The current history and
pairing are common. Color, center, sibling and component choices remain
explicit, with no extra multiplicity for an empty allocation. -/
theorem sum_cutoffMass_ordinary_inheritedBranch_eq {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (H H' : Hist j) (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (k : Fin (r + 1)) → (Fin (a.words k).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (S : SourceWord → Finset Item5InputComponent)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let value (v : Item5CenteredAddress a []) :=
      (v.addressChildren (D := D) H H' Γ Γ' mask g g l x old new marked).cutoffMass F w
    (∑ v ∈ window (a := a) (e := []) Z S, value v) =
      ∑ h : ChannelIx a, ∑ z ∈ Z,
        ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 1) => S []), ∑ i : Fin (r + 1),
          value ⟨fun k => k.elim0, h, z, c, .inl i⟩ := by
  intro w value
  let emptyOwner : Fin ([] : SourceWord).length → Fin (r + 1) := fun k => k.elim0
  have hword (k : Fin (r + 1)) : subword ([] : SourceWord) emptyOwner k = [] := by simp [subword]
  simp only [window, Finset.sum_sigma]
  rw [Fintype.sum_eq_single emptyOwner]
  · simp only [hword]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro c _
    let R := Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))
    let f (k : Fin (r + 1) ⊕ R) := value ⟨emptyOwner, h, z, c, k⟩
    change (∑ k : Fin (r + 1) ⊕ R, f k) = ∑ i : Fin (r + 1), f (.inl i)
    rw [Fintype.sum_sum_type]
    have hz (k : R) : f (.inr k) = 0 := by
      let v : Item5CenteredAddress a [] := ⟨emptyOwner, h, z, c, .inr k⟩
      apply v.cutoffMass_ordinary_inherited_eq_zero H H' hh Γ Γ' mask g l x old new marked
        F τ keep
      intro i hi
      change (Sum.inr k : Fin (r + 1) ⊕ R) = Sum.inl i at hi
      cases hi
    simp only [hz, Finset.sum_const_zero, add_zero]
  · intro owner h
    exact (h (funext fun k => k.elim0)).elim

end Item5CenteredAddress

namespace Item5PrimitivePrefix

/-- Removing the single exterior average from the branching cutoff
leaves precisely the prescribed canonical rows at each output word. -/
theorem ordinaryWickMarkMass_branch_le_window {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    X.ordinaryWickMarkMass Y F j false κ b τ keep ≤
      Item5OrdinaryRow.mass (fun r =>
        ∑ d ∈ (F.1.lattice j).branch (r.1 + 1),
          let a := d.2.val
          let l := r.2.1 ∘ Fin.cast d.2.property
          let x := r.2.2.val ∘ Fin.cast d.2.property
          ∑ v ∈ Item5CenteredAddress.window (a := a.family) (e := [])
            ((F.1.lattice j).internalAt x a.pairs) (Item5CenteredState.selection D j),
            (v.addressChildren (D := D) H H' (X.source j) (Y.source j) a.mask
              (X.paired j).value (Y.paired j).value l x
              (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w)
        κ b s t := by
  intro s t H H' w
  unfold ordinaryWickMarkMass
  refine le_trans ?_ (Item5OrdinaryRow.mass_exteriorProbes_le D _ κ b s t)
  apply Item5OrdinaryRow.mass_mono
  intro r
  apply Finset.sum_le_sum
  intro π _
  apply mul_le_mul_right
  rw [Finset.sum_filter]
  simp only [Item5FieldRootAddress.window, Finset.sum_sigma, Finset.sum_disjSum]
  simp [Item5FieldColor.siblings, Item5FieldColor.datum, Item5OrdinaryRow.slot,
    Item5RemainderSlot.exteriorProbe, jetRelativePermute, Function.comp_def]
  exact le_rfl

/-- The part of the ordinary absolute Wick mass with exactly `r + 2`
children, selected within the original simultaneous cutoff. -/
noncomputable def ordinaryWickMarkMassAtArity {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j r : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) : ENNReal :=
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  Item5OrdinaryRow.mass (fun v =>
    ∑ π : Equiv.Perm (Fin (v.1 + 1)),
      let p := v.slot.exteriorProbe D π
      ‖p.weight‖ₑ *
        ∑ i ∈ ((Item5FieldRootAddress.window (e := []) D j (F.1.lattice j)
            p.slot.positions).filter fun i => i.1.siblings = r + 1),
          (i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
            (X.paired j).value (Y.paired j).value
            (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
            (fun l => p.slot.positions (Fin.cast i.1.external_eq l))
            (X.addressRemainder j) (Y.addressRemainder j)
            (X.addressRemainderChange Y j)).cutoffMass F w) κ b s t

private theorem mass_tsum (A : ℕ → Item5OrdinaryRow → ENNReal) (κ b s t : ℝ) :
    Item5OrdinaryRow.mass (fun v => ∑' r, A r v) κ b s t =
      ∑' r, Item5OrdinaryRow.mass (A r) κ b s t := by
  unfold Item5OrdinaryRow.mass
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro v
  split_ifs <;> simp only [tsum_zero, ENNReal.tsum_mul_left]

/-- Each actual positive branching address occurs at a unique arity.
This is an equality of positive sums on the same cutoff. -/
theorem ordinaryWickMarkMass_branch_eq_tsum_arity {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    X.ordinaryWickMarkMass Y F j false κ b τ keep =
      ∑' r, X.ordinaryWickMarkMassAtArity Y F j r κ b τ keep := by
  unfold ordinaryWickMarkMass ordinaryWickMarkMassAtArity
  rw [← mass_tsum]
  apply congrArg (fun A => Item5OrdinaryRow.mass A κ b (infraredScale D.shell j)
    (infraredScale D.shell (j + 1)))
  funext v
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro π _
  let p := v.slot.exteriorProbe D π
  let W := Item5FieldRootAddress.window (e := []) D j (F.1.lattice j) p.slot.positions
  let A (i : Item5FieldRootAddress p.slot.degree []) :=
    (i.2.addressChildren (D := D) (j := j) (fun t => X.history t.val) (fun t => Y.history t.val)
      (X.source j) (Y.source j) i.1.datum.mask (X.paired j).value (Y.paired j).value
      (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
      (fun l => p.slot.positions (Fin.cast i.1.external_eq l))
      (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
  change ‖p.weight‖ₑ * (∑ i ∈ W.filter (fun i => decide (i.1.siblings = 0) = false), A i) =
    ∑' r, ‖p.weight‖ₑ * (∑ i ∈ W.filter (fun i => i.1.siblings = r + 1), A i)
  rw [ENNReal.tsum_mul_left]
  congr 1
  simp only [Finset.sum_filter]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.1.siblings = 0
  · simp [hi]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp only [hi, decide_false, eq_self, ite_true]
    rw [tsum_eq_single r]
    · simp [hr]
    · intro k hk
      simp only [hr, Nat.succ_eq_add_one, Nat.add_right_cancel_iff, hk.symm, ite_false]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
