-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPlacedBranch

import Mathlib.Tactic

/-! # Complete branch placements at the actual ordinary arity -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_ordinaryColorMass_eq {k : ℕ} (hk : 2 ≤ k)
    (A : (Fin k → JetLeg) → (Fin k → Pt) → ENNReal) (κ b s t : ℝ) :
    let pin : Fin k := ⟨0, by omega⟩
    Item5OrdinaryRow.mass (fun u => if h : k = u.1 + 1 then
      A (u.2.1 ∘ Fin.cast h) (u.2.2.val ∘ Fin.cast h) else 0) κ b s t =
      ∑' l, ∑' x : {x : Fin k → Pt // x pin = 0},
        ENNReal.ofReal (b ^ k * t ^ ((k : ℝ) / 2 - 2)) * (k.factorial : ENNReal)⁻¹ *
          ENNReal.ofReal (t ^ jetWordOrder l *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) * A l x.val := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hn : n ≠ 0 := by omega
  intro pin
  unfold Item5OrdinaryRow.mass
  rw [ENNReal.tsum_sigma', tsum_eq_single n]
  · simp only [hn, ite_false, Fin.cast_refl, Function.comp_id]
    exact ENNReal.tsum_prod'
  · intro m hm
    have hnm : n + 1 ≠ m + 1 := fun h => hm (Nat.add_right_cancel h).symm
    simp only [hnm, dite_false, mul_zero, ite_self, tsum_zero]

namespace Item5PrimitivePrefix

/-- At an inherited ordinary shell the original cutoff is bounded by
complete spatial placements at the same canonical arity. The exterior
average has unit cost. Every selected child remains at the common
recursive cutoff and every Wick factor retains its signed sine fibre. -/
theorem ordinaryWickMarkMassAtArity_le_completePlacement {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (κ b τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hh : X.history j = Y.history j) (hg : X.paired j = Y.paired j) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let H : Hist j := fun k => X.history k.val
    let H' : Hist j := fun k => Y.history k.val
    let g := X.paired j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    X.ordinaryWickMarkMassAtArity Y F j r κ b τ keep ≤
      ∑' d : JetKernelOneStepColorDatum (r + 2),
        let q := d.pairs
        let n := d.external
        let p : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
        let W (l : Fin n → JetLeg) (x : Fin n → Pt) :=
          ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
            ENNReal.ofReal (t ^ jetWordOrder l *
              Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
        ∑ h : ChannelIx d.family,
          ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 2) => Item5CenteredState.selection D j []),
            ∑ i : Fin (r + 2),
              ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0},
                let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
                let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
                let addr : Item5CenteredAddress d.family [] :=
                  ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c, .inl i⟩
                W l x * (addr.addressChildren (D := D) H H' (X.source j) (Y.source j)
                  d.mask g.value g.value l x (X.addressRemainder j) (Y.addressRemainder j)
                  (X.addressRemainderChange Y j)).cutoffMass F w := by
  intro s t H H' g w
  refine (X.ordinaryWickMarkMassAtArity_le_tsum_colorMass Y F j r κ b τ keep).trans ?_
  apply ENNReal.tsum_le_tsum
  intro d
  have hcolor := item5_ordinaryColorMass_eq (k := d.external) d.nonconstant
    (X.ordinaryBranchRow Y F j τ keep d) κ b s t
  refine hcolor.le.trans ?_
  have hlast : H (Fin.last j) = H' (Fin.last j) := hh
  have h := Item5CenteredAddress.sum_ordinary_branch_le_completePlacement
    (D := D) (j := j) (r := r + 1) (q := d.pairs) (n := d.external) (a := d.family)
    H H' hlast (X.source j) (Y.source j) d.mask g.value
    ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
    (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
    (fun x => (F.1.lattice j).internalAt x d.pairs) (Item5CenteredState.selection D j)
    F τ keep (fun l x =>
      ENNReal.ofReal (b ^ d.external * t ^ ((d.external : ℝ) / 2 - 2)) *
        (d.external.factorial : ENNReal)⁻¹ *
        ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))))
  simpa only [ordinaryBranchRow, H, H', g, w, ← hg] using! h

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
