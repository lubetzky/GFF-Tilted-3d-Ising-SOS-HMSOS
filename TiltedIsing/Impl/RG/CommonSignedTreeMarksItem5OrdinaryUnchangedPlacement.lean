-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedArityRows

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredUnmarkedAddress
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryArityPlacement
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPlacedBranch

/-! # The complete retained-pin placement of the unchanged ordinary rows -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Enlarge only the center sum of one unmarked color. -/
private theorem sum_ordinaryUnchanged_le_placement
    {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (k : Fin (r + 1)) → (Fin (a.words k).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (p : Fin n)
    (earlier : Item5RemainderSlot → Item5AddressFamily)
    (Z : (Fin n → Pt) → Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : (Fin n → JetLeg) → (Fin n → Pt) → ENNReal) :
    let A (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredUnmarkedAddress a []) :=
      (v.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F w
    (∑' l, ∑' x : {x : Fin n → Pt // x p = 0},
      W l x.val * ∑ v ∈ Item5CenteredUnmarkedAddress.window (Z x.val) S, A l x.val v) ≤
      ∑ h : ChannelIx a, ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 1) => S []),
        ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0},
          let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
          let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
          W l x * A l x ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c⟩ := by
  classical
  intro A
  let owner : Fin ([] : SourceWord).length → Fin (r + 1) := fun k => k.elim0
  letI emptyOwner : Unique (Fin ([] : SourceWord).length → Fin (r + 1)) :=
    ⟨⟨owner⟩, fun _ => funext fun k => k.elim0⟩
  let C := Finset.univ.pi (fun _ : Fin (r + 1) => S [])
  let B (h : ChannelIx a) (c : (k : Fin (r + 1)) → k ∈ Finset.univ → Item5InputComponent)
      (z : Fin (q + q) → JetLeg × Pt) (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    W l x * A l x ⟨owner, h, z, c⟩
  have hw (f : Fin ([] : SourceWord).length → Fin (r + 1)) (i : Fin (r + 1)) :
      subword [] f i = [] := rfl
  calc
    _ ≤ ∑' l, ∑' x : {x : Fin n → Pt // x p = 0}, ∑ h, ∑ c ∈ C, ∑' z, B h c z l x.val := by
      apply ENNReal.tsum_le_tsum
      intro l
      apply ENNReal.tsum_le_tsum
      intro x
      unfold Item5CenteredUnmarkedAddress.window
      simp only [Finset.sum_sigma, Fintype.sum_unique, hw, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h _
      change (∑ v ∈ Z x.val ×ˢ C, B h v.2 v.1 l x.val) ≤ ∑ c ∈ C, ∑' z, B h c z l x.val
      calc
        _ = ∑ z ∈ Z x.val, ∑ c ∈ C, B h c z l x.val := Finset.sum_product (Z x.val) C _
        _ = ∑ c ∈ C, ∑ z ∈ Z x.val, B h c z l x.val := Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum (fun c _ => ENNReal.sum_le_tsum (Z x.val))
    _ = _ := by
      simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro c _
      exact item5OrdinaryBranchPlacement_tsum q n p (B h c)

/-- Enlarge the finite center window after the complete signed Wick
evaluation. The exact child cutoff and the selected tag weight remain
on every occurrence of the canonical color row. -/
theorem ordinaryUnchangedWickMassAtArity_le_completePlacement
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let H : Hist j := fun k => X.history k.val
    let g := X.paired j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    X.ordinaryUnchangedWickMassAtArity F j (r + 1) κ b τ keep ≤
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
            ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0},
              let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
              let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
              let addr : Item5CenteredUnmarkedAddress d.family [] :=
                ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c⟩
              W l x * (addr.addressChildren (D := D) H (X.source j) d.mask g.value l x
                (X.addressRemainder j)).cutoffMass F w := by
  classical
  intro s t H g w
  refine (X.ordinaryUnchangedWickMassAtArity_le_tsum_colorMass F j r κ b τ keep).trans ?_
  apply ENNReal.tsum_le_tsum
  intro d
  have hd : 2 ≤ d.external := d.nonconstant
  have hcolor := item5_ordinaryColorMass_eq (k := d.external) hd
    (X.ordinaryUnchangedBranchRow F j τ keep d) κ b s t
  refine hcolor.le.trans ?_
  exact sum_ordinaryUnchanged_le_placement (D := D) H (X.source j) d.mask g.value
    ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩ (X.addressRemainder j)
    (fun x => (F.1.lattice j).internalAt x d.pairs) (Item5CenteredState.selection D j)
    F w (fun l x =>
      ENNReal.ofReal (b ^ d.external * t ^ ((d.external : ℝ) / 2 - 2)) *
        (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (t ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s x))))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
