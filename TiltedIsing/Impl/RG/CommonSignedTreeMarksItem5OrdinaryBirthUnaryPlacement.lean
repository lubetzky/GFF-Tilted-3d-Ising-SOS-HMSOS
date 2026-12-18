-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPlacement

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryArityPlacement
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryEstimate

/-! # Complete marked placements at a canonical ordinary self contraction -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

private theorem ordinaryWickMarkMass_unary_le_colorMass {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    X.ordinaryWickMarkMass Y F j true κ b τ keep ≤
      ∑' d : JetKernelOneStepCanonicalSelfIndex,
        Item5OrdinaryRow.mass (fun u =>
          if h : d.datum.external = u.1 + 1 then
            X.inheritedUnaryRow Y F j τ keep d
              (u.2.1 ∘ Fin.cast h) (u.2.2.val ∘ Fin.cast h) else 0) κ b s t := by
  intro s t
  let G (d : JetKernelOneStepCanonicalSelfIndex) (u : Item5OrdinaryRow) :=
    if h : d.datum.external = u.1 + 1 then X.inheritedUnaryRow Y F j τ keep d
        (u.2.1 ∘ Fin.cast h) (u.2.2.val ∘ Fin.cast h) else 0
  refine (X.ordinaryWickMarkMass_unary_le Y F j κ b τ keep).trans ?_
  have hsum (u : Item5OrdinaryRow) :
      (∑ d ∈ (F.1.lattice j).self (u.1 + 1),
        X.inheritedUnaryRow Y F j τ keep d.val
          (u.2.1 ∘ Fin.cast d.property) (u.2.2.val ∘ Fin.cast d.property)) ≤ ∑' d, G d u := by
    calc
      _ = ∑ d ∈ (F.1.lattice j).self (u.1 + 1), G d.val u := by
        apply Finset.sum_congr rfl
        intro d _
        simp only [G, dite_eq_left d.property]
      _ ≤ ∑' d : {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = u.1 + 1},
          G d.val u :=
        ENNReal.sum_le_tsum _
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun d => G d u)
  refine (Item5OrdinaryRow.mass_mono hsum κ b s t).trans_eq ?_
  unfold Item5OrdinaryRow.mass
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro u
  split_ifs <;> simp only [tsum_zero, ENNReal.tsum_mul_left, G]

/-- The original unary sum at unequal primitive tables is bounded by
the complete pinned placements. The selected child and each cofactor
remain on the same common cutoff, with the full signed factor formed
before the absolute occurrence mass. -/
theorem ordinaryWickMarkMass_unary_le_completeMarkedPlacement {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let H : Hist j := fun k => X.history k.val
    let K : Hist j := fun k => Y.history k.val
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    X.ordinaryWickMarkMass Y F j true κ b τ keep ≤
      ∑' d : JetKernelOneStepCanonicalSelfIndex,
        let n := d.datum.external
        let q := d.datum.pairs
        let pin : Fin n := ⟨0, lt_of_lt_of_le (by norm_num : 0 < 2) d.datum.nonconstant⟩
        ∑ h : ChannelIx d.datum.family,
          ∑ c ∈ Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j []),
            ∑ mark : Item5WickMark h,
              ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
                let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
                let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
                let addr : Item5CenteredAddress d.datum.family [] :=
                  ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c, mark⟩
                ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
                  ENNReal.ofReal (t ^ jetWordOrder l *
                    Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
                  (addr.addressChildren (D := D) H K (X.source j) (Y.source j) d.datum.mask
                    (X.paired j).value (Y.paired j).value l x
                    (X.addressRemainder j) (Y.addressRemainder j)
                    (X.addressRemainderChange Y j)).cutoffMass F w := by
  intro s t H K w
  refine (X.ordinaryWickMarkMass_unary_le_colorMass Y F j κ b τ keep).trans ?_
  apply ENNReal.tsum_le_tsum
  intro d
  have hcolor := item5_ordinaryColorMass_eq (k := d.datum.external) d.datum.nonconstant
    (X.inheritedUnaryRow Y F j τ keep d) κ b s t
  refine hcolor.le.trans ?_
  let n := d.datum.external
  let q := d.datum.pairs
  let pin : Fin n := ⟨0, lt_of_lt_of_le (by norm_num : 0 < 2) d.datum.nonconstant⟩
  let W (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  let A (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress d.datum.family []) :=
    (v.addressChildren (D := D) H K (X.source j) (Y.source j) d.datum.mask
      (X.paired j).value (Y.paired j).value l x (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w
  have h := Item5CenteredAddress.sum_emptyWord_le_completePlacement (a := d.datum.family) pin
    (fun x => (F.1.lattice j).internalAt x q) (Item5CenteredState.selection D j)
    (fun l x v => W l x * A l x v)
  simp_rw [← Finset.mul_sum] at h
  exact h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
