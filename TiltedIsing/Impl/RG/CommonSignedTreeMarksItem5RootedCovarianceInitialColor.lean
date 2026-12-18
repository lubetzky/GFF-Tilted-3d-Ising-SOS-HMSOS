-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialEmpty
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialPositive

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import Mathlib.Tactic

/-! # Count the complete initial covariance labels from endpoint slices -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- At shell zero the ordinary and positive slots both use the new
endpoint. The endpoint tag is available only at empty allocations.
The color envelopes still retain the full chronological Wick mark
and the original cutoff. -/
theorem covarianceColor_zero_env_of_endpointBounds
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrescribedExpansion D)
    (word : SourceWord) (hw : word.length = m + 1) (owner : Fin (m + 1) → Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b ρ c₁ cΓ M activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hb : 0 < b) (hρ : 0 < ρ) (hwide : κ + 12 * τ ≤ κWide)
    (htX : D.item5ShellControl 0 (X.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (htY : D.item5ShellControl 0 (Y.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (htXY : X.RelativePairing Y 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M activity)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hact : 0 ≤ activity)
    (hzX : (X.history 0).2 = 0) (hzY : (Y.history 0).2 = 0)
    (hY : SourceTranslation D.p Y.initial) {cap : ENNReal}
    (hcap : item5EndpointMass (Item5Expansion.positiveWords Y.initial) κWide b
      (infraredScale D.shell 0) ρ ≤ cap) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
    let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
    let s := infraredScale D.shell 0
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    let len (i : Fin (r + 2)) := (item5AllocationSlots owner i).length
    let budget tag i := if len i = 0 then
      (if keep tag [none] then wickJoinedNormAt Y.ordinary κWide b s else 0)
      else if keep tag [] then cap / ENNReal.ofReal (ρ ^ len i) else 0
    ∃ B : Bool → Fin (r + 2) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∀ tag i, (∑' n, ∑ l, B tag i n l) ≤ budget tag i) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length),
        let mass tag i := ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          B tag i (d.degree i) l else 0
        let alloc := ((2 : ℝ) ^ word.length)⁻¹ *
          ((word.length.factorial : ℝ)⁻¹ *
            ∏ i, ((subword word (owner ∘ Fin.cast hw) i).length.factorial : ℝ))
        let coeff := if r + 1 ≤ d.pairs then
          ENNReal.ofReal activity * (ENNReal.ofReal alloc *
            ENNReal.ofReal (((r + 1 + (d.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight d
              (1 / Real.sqrt (2 * (95 / 96 : ℝ)))
              (Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)) (c₁ / cΓ))) else 0
        let row (tag : Bool) := CovarianceColorColumn.row (X := old) (Y := new) (j := 0) (d := d)
          (pivot := pivot) (owner := owner) (c := c) F κ τ b (keep tag)
        Env (row false) (coeff * ∏ i, mass false i) ∧
        Env (row true) (coeff * ∑ p, ∏ i, mass (i == p) i) := by
  intro old new s keep len budget
  have hz : (new.history 0).2 = 0 := hzY
  have hlabels (tag : Bool) (i : Fin (r + 2)) :
      ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
        (∑' n, ∑ l, B n l) ≤ budget tag i ∧
        ∀ (d : JetKernelOneStepColorDatum (r + 2))
          (pivot : ∀ k, Fin (d.family.words k).length),
          let a := d.family
          let Z k := Item5ChildAllocation (L := JetLeg) a pivot owner k
          let n := (a.words i).length
          let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (len i))
          ∃ U : Z i → ENNReal,
            (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
              B (d.degree i) l else 0) ∧
            ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
              (z : ∀ k, Z k) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
              (mark : Fin h.1.val.toList.length ⊕
                (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
              let α k := (jetKernelOneStepRelativeOccurrence a pivot (fun k => (z k).1) k).1
              let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
              let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
              (∀ k, c k ∈ Item5CenteredState.selection D 0 ((item5AllocationSlots owner k).map (z k).2)) →
                Env (fun u p => e * rootedRequestMass old new 0 d pivot v F κ τ i (keep tag) u p) (U (z i)) := by
    by_cases hc : c i = .regular
    · cases hi : len i with
      | zero =>
        have hempty : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp hi
        refine ⟨initialCovarianceEmptySlice new F κ b τ (keep tag), ?_, ?_⟩
        · rw [show budget tag i = _ from ite_eq_left hi]
          have hsum := initialCovarianceEmptySlice_tsum_le new F hb.le (keep tag) hτ hwide
          have hn : new.ordinary = Y.ordinary := rfl
          rw [hn] at hsum
          by_cases hk : keep tag [none] <;> simpa only [hk, ite_true, ite_false] using hsum
        · intro d pivot a Z n g
          obtain ⟨U, hU, hpoint⟩ := rootedRequestMass_zero_emptyCovariance_env_and_colorSum
            old new hz d pivot owner i hempty c hc F κ b τ hb.le (keep tag)
          refine ⟨U, hU, ?_⟩
          intro π h z x mark α v e _
          have hg : g = sineBranchDegreeWeight b s n := by
            unfold g sineBranchDegreeWeight engineeringDimension
            ring_nf
          have he := congrArg (fun g : ℝ => ENNReal.ofReal
            (g * s ^ jetWordOrder (α ∘ (a.words i).get))) hg
          change e = _ at he
          rw [he]
          exact hpoint π h z x mark
      | succ o =>
        obtain ⟨B, hB, hpoint⟩ := initialPositiveCovarianceColorSlices_of_endpointMass old new hz
          (show SourceTranslation D.p new.initial from hY) owner i hi F τ (keep tag)
          hb.le hκ hτ hρ hwide (show item5EndpointMass (Item5Expansion.positiveWords new.initial)
            κWide b s ρ ≤ cap from hcap)
        refine ⟨B, ?_, ?_⟩
        · by_cases hk : keep tag [] <;>
            simpa only [budget, hi, Nat.succ_ne_zero, hk, ite_true, ite_false] using hB
        · intro d pivot a Z n g
          obtain ⟨U, hU, hu⟩ := hpoint d pivot c hc
          refine ⟨U, hU, ?_⟩
          intro π h z x mark α v e _
          have hu' := hu π h z x mark
          dsimp only at hu'
          rw [show (item5AllocationSlots owner i).length = o + 1 from hi] at hu'
          exact hu'
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d pivot a Z n g
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro π h z x mark α v e hall
      have hi : c i = .regular := by simpa [Item5CenteredState.selection] using hall i
      exact (hc hi).elim
  choose B hB hchildren using hlabels
  refine ⟨B, hB, ?_⟩
  intro d pivot mass alloc coeff row
  have hζX : 1 + (X.history 0).2 ≠ 0 := by simp [hzX]
  have hζY : 1 + (Y.history 0).2 ≠ 0 := by simp [hzY]
  have hUX : ‖1 + (X.history 0).2‖ ≤ (97 / 96 : ℝ) := by norm_num [hzX]
  have hUY : ‖1 + (Y.history 0).2‖ ≤ (97 / 96 : ℝ) := by norm_num [hzY]
  have hprice : ‖1 + (Y.history 0).2‖ * activity + ‖(Y.history 0).2 - (X.history 0).2‖ ≤ activity := by
    simp [hzX, hzY]
  have hlo : (95 / 96 : ℝ) ≤ ‖1 + (Y.history 0).2‖ := by norm_num [hzY]
  refine covarianceColor_env_of_labelSlices X Y 0 d pivot word hw owner c F tags
    hκ hτ hb htX htY htXY hζX hζY hact h₁ hΓ hM (by norm_num) hUX hUY hprice
    (by norm_num) hlo B ?_
  intro tag i
  by_cases hc : c i = .regular
  · obtain ⟨U, hU, hpoint⟩ := hchildren tag i d pivot
    refine ⟨U, U, ?_, ?_⟩
    · simpa only [hzY, add_zero, inv_one, one_pow, enorm_one, one_mul] using hU
    · intro π h z x mark α v e L
      refine ⟨hpoint π h z x mark, ?_⟩
      have hL : L = none := by
        unfold L
        simp only [hc, Item5CenteredState.component, item5CenteredChild]
      simp only [hL, Option.elim_none, ENNReal.ofReal_one, one_mul, le_refl]
  · refine ⟨fun _ => 0, fun _ => 0, by simp, ?_⟩
    intro π h z x mark α v e L
    refine ⟨fun hall => (hc ?_).elim, by simp⟩
    simpa [Item5CenteredState.selection] using hall i

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
