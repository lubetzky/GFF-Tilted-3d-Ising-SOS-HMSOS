-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceColorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelBudget

import Mathlib.Tactic

/-! # Assemble the ordinary covariance color comparison on the common cutoff -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyChildLabelMass)

/-- The selected-child part of the ordinary branching placement sum,
retaining its components and original ordered slots. -/
@[expose] noncomputable def ordinaryBirthSelectedPlacementMass
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j r : ℕ)
    (F : Item5Cutoff) (κ τ b : ℝ) (select : List (Option ℕ) → Prop) : ENNReal :=
  let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
  let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
  let H : Hist (j + 1) := fun i => old.history i.val
  let K : Hist (j + 1) := fun i => new.history i.val
  let s := infraredScale D.shell (j + 1)
  let t := infraredScale D.shell (j + 2)
  ∑' W : JetKernelOneStepColorDatum (r + 2),
    let n := W.external
    let q := W.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) W.nonconstant⟩
    ∑ h : ChannelIx W.family,
      ∑ c ∈ Finset.univ.pi (fun _ : Fin (r + 2) => Item5CenteredState.selection D (j + 1) []),
        ∑ k : Fin (r + 2),
          ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
            let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
            let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
            let addr : Item5CenteredAddress W.family [] :=
              ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c, .inl k⟩
            ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
              ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
              (addr.addressChildren (D := D) H K (old.source (j + 1)) (new.source (j + 1))
                W.mask (old.paired (j + 1)).value (new.paired (j + 1)).value l x
                (old.addressRemainder (j + 1)) (new.addressRemainder (j + 1))
                (old.addressRemainderChange new (j + 1))).cutoffMass F
                  (Item5AddressFamily.allSegmentsWeight D τ select)

/-- Split the branching mass on the common cutoff by its selected Wick
mark. The covariance part uses a single array per child, obtained by
summing its allowed centered components. The selected-child part still
keeps its original color, channel and ordered slots. -/
theorem ordinaryWickMarkMassAtArity_le_child_add_covariance_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j r : ℕ)
    {κ τ b c₁ cΓ M d U L activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hb : 0 < b)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M d)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0)
    (hd : 0 ≤ d) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U) (hL : 0 < L)
    (hU₂ : U ≤ 2)
    (hUP : ‖1 + (P.history (j + 1)).2‖ ≤ U) (hUQ : ‖1 + (Q.history (j + 1)).2‖ ≤ U)
    (hLQ : L ≤ ‖1 + (Q.history (j + 1)).2‖)
    (hact : ‖1 + (Q.history (j + 1)).2‖ * d + ‖(Q.history (j + 1)).2 - (P.history (j + 1)).2‖ ≤ activity)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 2)
    let H : Hist (j + 1) := fun i => old.history i.val
    let K : Hist (j + 1) := fun i => new.history i.val
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let I := Fin (r + 2)
    let S := Item5CenteredState.selection D (j + 1) []
    let keep (p i : I) (ts : List (Option ℕ)) := i = p → select ts
    let B (p i : I) (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
      ∑ c ∈ S, emptyChildLabelMass new new j F κ τ b (M * s) (keep p i) (i + 1) i c n l
    (∀ p i, Item5OrdinaryRow.mass
      (new.inheritedOrdinaryRegularRows new (j + 1) F τ (keep p i) (i + 1) i) κ b s s < ⊤) →
    old.ordinaryWickMarkMassAtArity new F (j + 1) r κ b τ select ≤
      P.ordinaryBirthSelectedPlacementMass Q j r F κ τ b select +
      (∑' W : JetKernelOneStepColorDatum (r + 2),
        if r + 1 ≤ W.pairs then ENNReal.ofReal
          (activity * ((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) *
            sineBranchWeight W (1 / Real.sqrt (2 * L))
              (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ)) *
            ∑ p, ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then B p i (W.degree i) l else 0
        else 0) := by
  intro old new H K s t select I S keep B hreg
  let Color := JetKernelOneStepColorDatum (r + 2)
  let w := Item5AddressFamily.allSegmentsWeight D τ select
  let Z (W : Color) :=
    {z : Fin (W.pairs + W.pairs + W.external) → JetLeg × Pt //
      (z (Fin.natAdd (W.pairs + W.pairs)
        ⟨0, lt_of_lt_of_le (by decide : 0 < 2) W.nonconstant⟩)).2 = 0}
  let row (W : Color) (h : ChannelIx W.family)
      (c : (i : I) → i ∈ Finset.univ → Item5InputComponent) (mark : Item5WickMark h)
      (z : Z W) :=
    let n := W.external
    let q := W.pairs
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let addr : Item5CenteredAddress W.family [] :=
      ⟨fun v => v.elim0, h, z.val ∘ Fin.castAdd n, c, mark⟩
    ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (addr.addressChildren (D := D) H K (old.source (j + 1)) (new.source (j + 1))
        W.mask (old.paired (j + 1)).value (new.paired (j + 1)).value l x
        (old.addressRemainder (j + 1)) (new.addressRemainder (j + 1))
        (old.addressRemainderChange new (j + 1))).cutoffMass F w
  let C := Finset.univ.pi (fun _ : I => S)
  let child (W : Color) := ∑ h : ChannelIx W.family, ∑ c ∈ C,
    ∑ k : I, ∑' z, row W h c (.inl k) z
  let cov (W : Color) (c : (i : I) → i ∈ Finset.univ → Item5InputComponent) :=
    ∑ h : ChannelIx W.family, ∑ m : Fin h.1.val.toList.length ⊕
      (Fin (W.pairs - h.1.val.toList.length) × Fin (W.pairs - h.1.val.toList.length)),
      ∑' z, row W h c (.inr m) z
  have hplace := old.ordinaryWickMarkMassAtArity_le_completeMarkedPlacement new F (j + 1) r κ b τ select
  have hsplit :
      (∑' W : Color, ∑ h : ChannelIx W.family, ∑ c ∈ C, ∑ m : Item5WickMark h, ∑' z, row W h c m z) =
        (∑' W, child W) + (∑' W, ∑ c ∈ C, cov W c) := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro W
    have hcomm : (∑ c ∈ C, cov W c) =
        ∑ h : ChannelIx W.family, ∑ c ∈ C, ∑ m : Fin h.1.val.toList.length ⊕
          (Fin (W.pairs - h.1.val.toList.length) × Fin (W.pairs - h.1.val.toList.length)),
          ∑' z, row W h c (.inr m) z := Finset.sum_comm
    rw [hcomm]
    unfold child
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro c _
    exact Fintype.sum_sum_type (fun m : Item5WickMark h => ∑' z, row W h c m z)
  have hfirst : old.ordinaryWickMarkMassAtArity new F (j + 1) r κ b τ select ≤
      (∑' W, child W) + (∑' W, ∑ c ∈ C, cov W c) := by
    rw [← hsplit]
    exact hplace
  unfold ordinaryBirthSelectedPlacementMass
  refine hfirst.trans (add_le_add le_rfl ?_)
  apply ENNReal.tsum_le_tsum
  intro W
  let price := ENNReal.ofReal (activity * ((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) *
    sineBranchWeight W (1 / Real.sqrt (2 * L))
      (Real.sqrt (U / L) * (Real.sqrt cΓ / b)) (c₁ / cΓ))
  let A (p i : I) (c : Item5InputComponent) :=
    ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then
      emptyChildLabelMass new new j F κ τ b (M * s) (keep p i) (i + 1) i c (W.degree i) l else 0
  have hK : ‖1 + KernelChart.z K‖ ≤ 2 := by
    change ‖1 + (if j + 1 < j + 2 then Q.history (j + 1) else P.history (j + 1)).2‖ ≤ 2
    rw [ite_eq_left (Nat.lt_succ_self _)]
    exact hUQ.trans hU₂
  have htay (hD : D.loc = .taylor) (p i : I) : Item5OrdinaryRow.mass
      (fun v => new.inheritedTaylorChild new (j + 1) F τ (keep p i) (i + 1) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    rw [new.inheritedTaylorChild_mass new (j + 1) F κ b τ (keep p i) (i + 1) i]
    refine ENNReal.add_lt_top.mpr ⟨hreg p i, ?_⟩
    split
    · simpa only [ite_self] using (D.item5TaylorOldLocal_joined_le hD K κ b hK).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hcov (c) (hc : c ∈ C) : cov W c ≤
      if r + 1 ≤ W.pairs then price * ∑ p, ∏ i, A p i (c i (Finset.mem_univ i)) else 0 := by
    have hmem (i : I) : c i (Finset.mem_univ i) ∈ S := Finset.mem_pi.mp hc i (Finset.mem_univ i)
    let weight := ENNReal.ofReal (b ^ W.external * t ^ ((W.external : ℝ) / 2 - 2)) *
      (W.external.factorial : ENNReal)⁻¹
    let placed (h : ChannelIx W.family) (z : Z W) :=
      ordinaryCovariancePlacedRow old new j r κ τ F select W
        (fun i => c i (Finset.mem_univ i)) h z.val
    have hsum : cov W c = ∑ h : ChannelIx W.family, ∑' z, weight * placed h z := by
      unfold cov
      apply Finset.sum_congr rfl
      intro h _
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply tsum_congr
      intro z
      simp only [placed, weight, ordinaryCovariancePlacedRow, row, w, Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl
      intro mark _
      rfl
    have h := P.ordinaryBirthCovariance_color_le_of_shell Q j r hκ hτ hb hP hQ hPQ hζP hζQ
      hd h₁ hΓ hM hU hL hUP hUQ hLQ hact W (fun i => c i (Finset.mem_univ i)) hmem F tags tag hreg htay
    rw [hsum]
    with_reducible exact h
  refine (Finset.sum_le_sum fun c hc => hcov c hc).trans_eq ?_
  by_cases hp : r + 1 ≤ W.pairs
  · simp only [hp, ite_true, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [show (∑ c ∈ C, ∏ i, A p i (c i (Finset.mem_univ i))) =
        ∏ i, ∑ c ∈ S, A p i c from by
          unfold C
          rw [Finset.sum_univ_pi, ← Finset.prod_univ_sum]]
    apply Finset.prod_congr rfl
    intro i _
    unfold A B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    split_ifs <;> simp
  · simp [hp]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
