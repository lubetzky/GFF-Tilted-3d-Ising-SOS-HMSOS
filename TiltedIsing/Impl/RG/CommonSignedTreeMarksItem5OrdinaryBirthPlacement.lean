-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryArityPlacement

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPlacedBranch
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryArityPlacement

/-! # Complete ordinary placements with every primitive mark retained -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem Item5CenteredAddress.sum_emptyWord_window
    {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (S : SourceWord → Finset Item5InputComponent)
    (A : Item5CenteredAddress a [] → ENNReal) :
    (∑ v ∈ window (a := a) (e := []) Z S, A v) =
      ∑ h : ChannelIx a, ∑ z ∈ Z, ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 1) => S []),
        ∑ mark : Item5WickMark h, A ⟨fun k => k.elim0, h, z, c, mark⟩ := by
  let owner : Fin ([] : SourceWord).length → Fin (r + 1) := fun k => k.elim0
  simp only [window, Finset.sum_sigma]
  rw [Fintype.sum_eq_single owner]
  · rfl
  · intro owner' h
    exact (h (funext fun k => k.elim0)).elim

/-- Enlarge the finite center window at a fixed pinned output without
changing the components, marks or signed Wick row. In particular the
dependent line and entry indices are carried into the complete placement. -/
theorem Item5CenteredAddress.sum_emptyWord_le_completePlacement
    {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pin : Fin n) (Z : (Fin n → Pt) → Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent)
    (A : (Fin n → JetLeg) → (Fin n → Pt) → Item5CenteredAddress a [] → ENNReal) :
    (∑' l, ∑' x : {x : Fin n → Pt // x pin = 0}, ∑ v ∈ window (Z x.val) S, A l x.val v) ≤
      ∑ h : ChannelIx a, ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 1) => S []),
        ∑ mark : Item5WickMark h,
          ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
            let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
            let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
            A l x ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c, mark⟩ := by
  let value (h : ChannelIx a) (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
      (mark : Item5WickMark h) (z : Fin (q + q) → JetLeg × Pt)
      (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    A l x ⟨fun k => k.elim0, h, z, c, mark⟩
  calc
    _ ≤ ∑' l, ∑' x : {x : Fin n → Pt // x pin = 0},
        ∑ h : ChannelIx a, ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 1) => S []),
          ∑ mark : Item5WickMark h, ∑' z, value h c mark z l x.val := by
      apply ENNReal.tsum_le_tsum
      intro l
      apply ENNReal.tsum_le_tsum
      intro x
      rw [sum_emptyWord_window]
      apply Finset.sum_le_sum
      intro h _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro c _
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun mark _ => ENNReal.sum_le_tsum (Z x.val))
    _ = _ := by
      simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro mark _
      exact item5OrdinaryBranchPlacement_tsum q n pin (value h c mark)

/-- The actual cutoff at each ordinary branching arity admits a
complete placement bound at unequal primitive tables. All three kinds
of marks survive, and every child still uses the original common cutoff. -/
theorem Item5PrimitivePrefix.ordinaryWickMarkMassAtArity_le_completeMarkedPlacement
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let H : Hist j := fun k => X.history k.val
    let K : Hist j := fun k => Y.history k.val
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    X.ordinaryWickMarkMassAtArity Y F j r κ b τ keep ≤
      ∑' d : JetKernelOneStepColorDatum (r + 2),
        let n := d.external
        let q := d.pairs
        let pin : Fin n := ⟨0, lt_of_lt_of_le (by norm_num : 0 < 2) d.nonconstant⟩
        ∑ h : ChannelIx d.family,
          ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 2) => Item5CenteredState.selection D j []),
            ∑ mark : Item5WickMark h,
              ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
                let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
                let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
                let addr : Item5CenteredAddress d.family [] :=
                  ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c, mark⟩
                ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
                  ENNReal.ofReal (t ^ jetWordOrder l *
                    Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
                  (addr.addressChildren (D := D) H K (X.source j) (Y.source j) d.mask
                    (X.paired j).value (Y.paired j).value l x
                    (X.addressRemainder j) (Y.addressRemainder j)
                    (X.addressRemainderChange Y j)).cutoffMass F w := by
  intro s t H K w
  refine (X.ordinaryWickMarkMassAtArity_le_tsum_colorMass Y F j r κ b τ keep).trans ?_
  apply ENNReal.tsum_le_tsum
  intro d
  have hcolor := item5_ordinaryColorMass_eq (k := d.external) d.nonconstant
    (X.ordinaryBranchRow Y F j τ keep d) κ b s t
  refine hcolor.le.trans ?_
  let n := d.external
  let q := d.pairs
  let pin : Fin n := ⟨0, lt_of_lt_of_le (by norm_num : 0 < 2) d.nonconstant⟩
  let W (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  let A (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress d.family []) :=
    (v.addressChildren (D := D) H K (X.source j) (Y.source j) d.mask
      (X.paired j).value (Y.paired j).value l x (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w
  have h := Item5CenteredAddress.sum_emptyWord_le_completePlacement (a := d.family) pin
    (fun x => (F.1.lattice j).internalAt x q) (Item5CenteredState.selection D j)
    (fun l x v => W l x * A l x v)
  simp_rw [← Finset.mul_sum] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
