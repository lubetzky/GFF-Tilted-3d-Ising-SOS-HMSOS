-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedCenters

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceLabels
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import TiltedIsing.Impl.Tetris.CompatibleFamily
import Mathlib.Tactic

/-! # Fixed-label placement sum for a selected ordinary birth -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthRelativeMass)

/-- On the original retained-pin fibre of one complete label the
positive-shell ordinary selected-child birth is bounded by independent
child position sums, including both locations of the required tag.
The jet ratio is paid at the actual outgoing scale. -/
theorem ordinaryBirthSelected_label_tsum_le_of_shell
    {D : KernelChart} (P Q : Item5PrimitivePrefix D) {j r q n : ℕ} (hj : j ≠ 0)
    {κ τ c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j ((P.replaceBefore Q j).paired j)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j [])
    (k root : Fin (r + 1)) (pivot : ∀ i, Fin (a.words i).length)
    (pin : Fin n) (hp : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (α : Fin (q + q + n) → JetLeg)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let Z := {z : Fin (q + q + n) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
    let Pinned i := {p : Fin (a.words i).length → Pt // p (pivot i) = 0}
    let L i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H
      (X.source j) [] (c i)) i (fun u => (α u, 0))).1
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 1)) (ts : List (Option ℕ)) := i = p → select ts
    let B (p i : Fin (r + 1)) (x : Pinned i) :=
      if hi : i = k then
        emptyBirthRelativeMass X H K (X.source j) (Y.source j) a mask k (c k)
          α (x.val ∘ Fin.cast (congrArg (fun u => (a.words u).length) hi.symm)) F κ τ (keep p k)
      else
        let V := if i < k then Y else X
        V.ordinaryPinnedBranchInput V j F κ τ (keep p i) a mask c k i α
          (fun u => (α ((a.words i).get u), x.val u))
    (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z H‖ → (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z K‖ →
    ‖1 + KernelChart.z H‖ ≤ 97 / 96 →
    (∑' z : Z,
      let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z.val
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
      let v := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
        (addr.addressChildren (D := D) H K (X.source j) (Y.source j) mask
          (X.paired j).value (Y.paired j).value l v (X.addressRemainder j)
          (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ select)) ≤
      (‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          ∏ i, (L i).elim 1 (fun _ => M * s))) *
        ∑ p, ∏ i, ∑' x : Pinned i, B p i x := by
  intro X Y H K s t Z Pinned L select keep B hH hK hmax
  let e := jetWordOrder (α ∘ Fin.natAdd (q + q))
  let f := jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.castAdd q) +
    jetWordOrder (α ∘ Fin.castAdd n ∘ Fin.natAdd q)
  let J := t ^ e / s ^ (f + e)
  let G := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
  let S := ∏ i, (L i).elim 1 (fun _ => M * s)
  let N := ‖((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ₑ
  let R := {x : Fin (r + 1) → Pt // x root = 0}
  let y (p : ∀ i, Pinned i) : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot :=
    fun i => ⟨fun u => (α ((a.words i).get u), (p i).val u), (p i).property⟩
  let E := fixedLabelPlacementEquiv a root pivot pin hp α
  let z (p : ∀ i, Pinned i) (x : R) := (E (p, x)).val
  let A (z : Fin (q + q + n) → JetLeg × Pt) :=
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    (addr.addressChildren (D := D) H K (X.source j) (Y.source j) mask
      (X.paired j).value (Y.paired j).value l v (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ select)
  let W (z : Fin (q + q + n) → JetLeg × Pt) :=
    ENNReal.ofReal (t ^ jetWordOrder (Prod.fst ∘ z ∘ Fin.natAdd (q + q)) *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z ∘ Fin.natAdd (q + q)))))
  let C (z : Fin (q + q + n) → JetLeg × Pt) :=
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    ‖addr.wickFactor (D := D) H K (X.source j) (Y.source j) mask
      (X.paired j).value (Y.paired j).value l v‖ₑ *
      ∏ i, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) i).1 (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
  have hz (p : ∀ i, Pinned i) (x : R) :
      z p x = ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y p, x)).val :=
    rfl
  have hlabels (p : ∀ i, Pinned i) (u : Fin (q + q + n)) :
      (jetKernelOneStepRelativeOccurrence a pivot (y p) u).1 = α u := by
    change α ((a.words (a.owner u)).get (a.wordSlot u)) = α u
    exact congrArg α (a.get_wordSlot u)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have ht₀ : 0 ≤ t := by rw [ht]; positivity
  have ht₁ : t ≤ s := by rw [ht]; linarith
  have hJ : 0 ≤ J := by unfold J; positivity
  have hS : 0 ≤ S := by
    apply Finset.prod_nonneg
    intro i _
    cases L i <;> simp [hM, hs.le, mul_nonneg]
  have hG : 0 ≤ G := by
    unfold G
    positivity
  have hsum (p : ∀ i, Pinned i) :
      (∑' x : R, W (z p x) * A (z p x)) ≤
        (N * ENNReal.ofReal (G * S)) * ∑ v, ∏ i, B v i (p i) := by
    let V := ∑ v, ∏ i, B v i (p i)
    have hpnt (x : R) : W (z p x) * A (z p x) ≤ ENNReal.ofReal J * (C (z p x) * V) := by
      have hprod := item5_ordinaryBirthSelected_le_relativeProduct P Q hj a h mask c k root pivot
        (y p) x F hκ τ tags tag hH hK hmax
      dsimp only at hprod
      simp only [hlabels p, ← hz p x] at hprod
      have hB (v i : Fin (r + 1)) :
          (if i = k then emptyBirthRelativeMass X H K (X.source j) (Y.source j) a mask k (c k)
            α (Prod.snd ∘ (y p k).val) F κ τ (keep v k)
          else let U := if i < k then Y else X
               U.ordinaryPinnedBranchInput U j F κ τ (keep v i) a mask c k i α (y p i).val) =
          B v i (p i) := by
        unfold B
        by_cases hi : i = k
        · subst i
          rfl
        · simp only [dite_eq_right hi, ite_eq_right hi]
          rfl
      have ho : Prod.fst ∘ z p x = α := (E (p, x)).property.2
      have horder := item5_ordinaryBranch_jetOrder a α
      have hweight : W (z p x) = ENNReal.ofReal J *
          ENNReal.ofReal (s ^ (f + e) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s
              (Prod.snd ∘ z p x ∘ Fin.natAdd (q + q))))) := by
        have hlegs : Prod.fst ∘ z p x ∘ Fin.natAdd (q + q) = α ∘ Fin.natAdd (q + q) :=
          congrArg (· ∘ (Fin.natAdd (q + q) : Fin n → Fin (q + q + n))) ho
        unfold W
        rw [hlegs, ← ENNReal.ofReal_mul hJ, ← mul_assoc J,
          show J * s ^ (f + e) = t ^ e from div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      rw [hweight, mul_assoc]
      apply mul_le_mul_right
      have hpoint : ENNReal.ofReal (s ^ (f + e) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z p x ∘
            Fin.natAdd (q + q))))) * A (z p x) ≤ C (z p x) * V := by
        rw [horder] at hprod
        refine hprod.trans_eq (congrArg (fun v : ENNReal => C (z p x) * v) ?_)
        unfold V
        exact Finset.sum_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => hB v i))
      exact hpoint
    have hw := item5_ordinaryBirthSelected_factor_tsum_le_of_shell X Y (add_nonneg hκ hτ)
      hΓ hM hg a h mask c hc k root pivot (y p)
    dsimp only at hw
    simp only [hlabels p, ← hz p] at hw
    have hC : (∑' x : R, C (z p x)) ≤ N * ENNReal.ofReal (G * (S * s ^ f)) := hw
    calc
      _ ≤ ∑' x : R, ENNReal.ofReal J * (C (z p x) * V) := ENNReal.tsum_le_tsum hpnt
      _ = ENNReal.ofReal J * ((∑' x : R, C (z p x)) * V) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal J * ((N * ENNReal.ofReal (G * (S * s ^ f))) * V) :=
        mul_le_mul_right (mul_le_mul_left hC V) _
      _ ≤ (N * ENNReal.ofReal (G * S)) * V := by
        have he : ENNReal.ofReal J * ENNReal.ofReal (G * (S * s ^ f)) ≤ ENNReal.ofReal (G * S) := by
          rw [← ENNReal.ofReal_mul hJ]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ = (J * s ^ f) * (G * S) := by ac_rfl
            _ ≤ _ := (mul_le_mul_of_nonneg_right
              (item5_ordinaryBranch_jetRatio_le hs ht₀ ht₁ e f) (mul_nonneg hG hS)).trans_eq
              (one_mul _)
        rw [show ENNReal.ofReal J * ((N * ENNReal.ofReal (G * (S * s ^ f))) * V) =
          (N * (ENNReal.ofReal J * ENNReal.ofReal (G * (S * s ^ f)))) * V by ac_rfl]
        exact mul_le_mul_left (mul_le_mul_right he N) V
  change (∑' z : Z, W z.val * A z.val) ≤ _
  rw [← E.tsum_eq, ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum hsum).trans_eq ?_
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1
  exact Finset.sum_congr rfl (fun v _ =>
    TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod (r + 1) Pinned (B v))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
