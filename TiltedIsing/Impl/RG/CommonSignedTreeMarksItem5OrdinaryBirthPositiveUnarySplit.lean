-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnaryCovarianceSummed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthUnaryPlacement

import Mathlib.Tactic

/-! # Selected-child and covariance placements of the ordinary unary birth -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The selected-child columns at all ordinary unary colors, with the
actual mixed cutoff and old-to-new request. -/
@[expose] noncomputable def ordinaryUnarySelectedPlacementMass
    {D : KernelChart} (old new : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) : ENNReal :=
  let H : Hist j := fun i => old.history i.val
  let K : Hist j := fun i => new.history i.val
  let s := infraredScale D.shell j
  ∑' c : JetKernelOneStepCanonicalSelfIndex,
    let n := c.datum.external
    let q := c.datum.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) c.datum.nonconstant⟩
    ∑ h : ChannelIx c.datum.family,
      ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
        let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
        let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
        ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
          ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))) *
        ∑ C ∈ Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j []),
          let u : Item5CenteredAddress c.datum.family [] :=
            ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, C, .inl 0⟩
          (u.addressChildren (D := D) H K (old.source j) (new.source j) c.datum.mask
            (old.paired j).value (new.paired j).value l x (old.addressRemainder j)
            (new.addressRemainder j) (old.addressRemainderChange new j)).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- Split the original marked unary sum into its complete selected-child
and covariance placements. The cutoff remains inside each occurrence
mass and there are no unary tree-line placements. -/
theorem ordinaryWickMarkMass_unary_le_selected_add_covariance
    {D : KernelChart} (old new : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ b τ : ℝ) (hb : 0 < b) (keep : List (Option ℕ) → Prop) :
    old.ordinaryWickMarkMass new F j true κ b τ keep ≤
      ordinaryUnarySelectedPlacementMass old new j F κ b τ keep +
        ordinaryUnaryCovariancePlacementMass old new j F κ b τ keep := by
  let s := infraredScale D.shell j
  let t := infraredScale D.shell (j + 1)
  let H : Hist j := fun i => old.history i.val
  let K : Hist j := fun i => new.history i.val
  let S := Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j [])
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  refine (old.ordinaryWickMarkMass_unary_le_completeMarkedPlacement new F j κ b τ keep).trans ?_
  unfold ordinaryUnarySelectedPlacementMass ordinaryUnaryCovariancePlacementMass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro c
  let n := c.datum.external
  let q := c.datum.pairs
  let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) c.datum.nonconstant⟩
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let A (h : ChannelIx c.datum.family) (mark : Item5WickMark h)
      (C : (i : Fin 1) → i ∈ Finset.univ → Item5InputComponent) (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let u : Item5CenteredAddress c.datum.family [] :=
      ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, C, mark⟩
    (u.addressChildren (D := D) H K (old.source j) (new.source j) c.datum.mask
      (old.paired j).value (new.paired j).value l x (old.addressRemainder j)
      (new.addressRemainder j) (old.addressRemainderChange new j)).cutoffMass F w
  let W (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
      ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))))
  let V (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  have hW (z : Z) : V z = W z := by
    let A := b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2)
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let B := (s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))
    have he : V z = ENNReal.ofReal A * (n.factorial : ENNReal)⁻¹ * ENNReal.ofReal B := by
      unfold V
      rw [ht]
    rw [he]
    change _ = ENNReal.ofReal ((A / n.factorial) * B)
    rw [ENNReal.ofReal_mul (show 0 ≤ A / n.factorial by unfold A; positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv]
  change (∑ h : ChannelIx c.datum.family, ∑ C ∈ S, ∑ mark : Item5WickMark h,
      ∑' z : Z, V z * A h mark C z) ≤
    (∑ h : ChannelIx c.datum.family, ∑' z : Z, W z * ∑ C ∈ S, A h (.inl 0) C z) +
    ∑ h : ChannelIx c.datum.family,
      ∑ k : Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length),
        ∑' z : Z, W z * ∑ C ∈ S, A h (.inr (.inr k)) C z
  simp_rw [hW]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h _
  rw [Finset.sum_comm]
  have hsplit (mark : Item5WickMark h) :
      (∑ C ∈ S, ∑' z : Z, W z * A h mark C z) =
        ∑' z : Z, W z * ∑ C ∈ S, A h mark C z := by
    simp only [Finset.mul_sum]
    exact (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
  simp_rw [hsplit]
  let Residual := Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)
  let Line := Fin h.1.val.toList.length
  let R (m : Fin 1 ⊕ (Line ⊕ Residual)) := ∑' z : Z, W z * ∑ C ∈ S, A h m C z
  change (∑ m, R m) ≤ R (.inl 0) + ∑ k, R (.inr (.inr k))
  have he := Fintype.sum_sum_type R
  rw [he, Fin.sum_univ_one, Fintype.sum_sum_type (fun i : Line ⊕ Residual => R (.inr i))]
  have hn := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  let emptyLine : IsEmpty Line := ⟨fun i => by have hi := i.isLt; omega⟩
  simp only [Finset.sum_of_isEmpty, zero_add, le_rfl]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
