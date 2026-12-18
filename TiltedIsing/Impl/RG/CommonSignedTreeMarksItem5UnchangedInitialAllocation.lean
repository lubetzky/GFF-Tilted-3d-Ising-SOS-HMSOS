-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnchangedInitialChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchFixedAllocation

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchAllocationBudget
import Mathlib.Tactic

/-! # Shell-zero untouched branches at each original allocation -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (initialEndpointEmptySlice initialEndpointEmptySlice_tsum_le)

/-- On the first shell every child is regular. Empty children keep the
ordinary endpoint's tag and positive children use the source-radius budget. -/
noncomputable def initialChildCap (ρ : ℝ) (ordinary tagged sourced : ENNReal)
    (tags : Set (Option ℕ)) (tag : Bool) (l : ℕ) (c : Item5InputComponent) : ENNReal :=
  if c = .regular then
    if l = 0 then (if tag then if none ∈ tags then tagged else 0 else ordinary)
    else if tag then 0 else sourced / ENNReal.ofReal (ρ ^ l)
  else 0

/-- At shell zero the untouched fixed-allocation product uses the original
regular selections, the same field pin for empty children and the paid
source pin for positive children. -/
theorem untouchedInitialAllocation_env_of_endpointMass
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D)
    (hz : (X.history 0).2 = 0) (hX : SourceTranslation D.p X.initial)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b ρ c₁ cΓ M δ q Cend : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hρ : 0 < ρ)
    (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ →
    (none ∈ tags → wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q) →
    item5EndpointMass (Item5Expansion.positiveWords X.initial) κWide b s ρ ≤ ENNReal.ofReal Cend →
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    let B tag i := initialChildCap ρ (ENNReal.ofReal δ) (ENNReal.ofReal q)
      (ENNReal.ofReal Cend) tags tag (item5AllocationSlots owner i).length (c i)
    let cap := ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
        (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1))
    let row tag (u : Pt) (p : Item5UntouchedRootedColumn.FixedAllocationColumn X 0 (pivot r) owner c) :=
      Item5UntouchedRootedColumn.row F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s t u
        (Item5UntouchedRootedColumn.groupedEquiv X 0 m pivot ⟨r, owner, c, p⟩)
    Env (row false) (cap * ∏ i, B false i) ∧
    Env (row true) (cap * ∑ p, ∏ i, B (i == p) i) := by
  intro s t hOrd hTag hEnd keep B cap row
  let H : Hist 0 := fun k => X.history k.val
  let ζ := 1 + KernelChart.z H
  have hζ : ζ = 1 := by change 1 + (X.history 0).2 = 1; rw [hz, add_zero]
  have hchildren (tag : Bool) (i : Fin (r + 2)) :
      ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
        (∑' n, ∑ l, A n l) ≤ B tag i ∧
        ∀ (d : JetKernelOneStepColorDatum (r + 2)),
          let a := d.family
          let Z j := Item5ChildAllocation (L := JetLeg) a (pivot r d) owner j
          let n := (a.words i).length
          let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
          ∃ U : Z i → ENNReal,
            (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
            (c i ≠ .regular → ∀ z, U z = 0) ∧
            ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
              (z : ∀ j, Z j) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
              let α j := (jetKernelOneStepRelativeOccurrence a (pivot r d) (fun j => (z j).1) j).1
              let v : Item5UntouchedRootedLabel a m (pivot r d) := ⟨π, owner, h, c, z, x⟩
              let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
              (∀ j, c j ∈ Item5CenteredState.selection D 0 ((item5AllocationSlots owner j).map (z j).2)) →
                Env (fun u p => e * rootedRequestMass X 0 d (pivot r d) v F κ τ i (keep tag) u p) (U (z i)) := by
    by_cases hc : c i = .regular
    · cases hl : (item5AllocationSlots owner i).length with
      | zero =>
        have hi := List.length_eq_zero_iff.mp hl
        have hik : i ≠ owner 0 := by
          intro he
          have hm := item5AllocationSlots_mem owner i ⟨0, he.symm⟩
          rw [hi] at hm
          exact List.not_mem_nil hm
        refine ⟨initialEndpointEmptySlice X X (owner 0) i F κ τ b (keep tag), ?_, ?_⟩
        · refine (initialEndpointEmptySlice_tsum_le X X (owner 0) i F hb.le
            (keep tag) hτ hwide).trans ?_
          simp only [hik, ite_false, ite_self]
          unfold B initialChildCap
          rw [hc, ite_eq_left rfl, hl, ite_eq_left rfl]
          cases tag
          · simpa only [keep, ite_true, Bool.false_eq_true, ite_false] using hOrd
          · by_cases hnone : none ∈ tags
            · simpa [keep, hnone] using hTag hnone
            · simp [keep, hnone]
        · intro d a Z n g
          have he : g = sineBranchDegreeWeight b s n := by
            unfold g sineBranchDegreeWeight engineeringDimension
            ring_nf
          rw [he]
          obtain ⟨U, hU, hr⟩ := rootedRequestMass_initial_empty_env_of_regular
            X hz d (pivot r d) owner (owner 0) i hik hi c hc F κ b τ hb.le (keep tag)
          exact ⟨U, hU, fun hn => (hn hc).elim, fun π h z x _ => hr π h z x⟩
      | succ o =>
        obtain ⟨P, hP, hp⟩ := rootedRequestMass_initial_positive_of_endpointMass
          X hX owner i hl F (keep tag) hκ hb.le hρ hτ hwide hEnd
        obtain ⟨hpartition, hU⟩ := rootedRequestMass_positive_env_and_colorSum_of_majorant
          X 0 owner i hl F κ τ b (keep tag) P hp
        refine ⟨fun n α => ∑' p : Item5SourcePlacement (n + 2) o 0, P ⟨n, p, α⟩,
          hpartition.trans_le (hP.trans ?_), ?_⟩
        · cases tag <;> simp only [B, initialChildCap, hc, hl, Nat.add_one_ne_zero, keep,
            ite_true, ite_false, Bool.false_eq_true, List.not_mem_nil, false_and, exists_false, le_rfl]
        · intro d a Z n g
          obtain ⟨U, hsum, hrow⟩ := hU d (pivot r d) c (M * s)
          refine ⟨U, ?_, fun hn => (hn hc).elim, ?_⟩
          · change (∑' z, U z) ≤ _
            have ht : (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * _ := hsum
            simpa only [hζ, inv_one, one_pow, enorm_one, one_mul] using ht
          · intro π h z x α v e hsel
            have ht := (hrow π h z x).1 hsel
            rw [hl] at ht
            exact ht
    · refine ⟨fun _ _ => 0, by simp [B, initialChildCap, hc], ?_⟩
      intro d a Z n g
      refine ⟨fun _ => 0, by simp, fun _ _ => rfl, ?_⟩
      intro π h z x α v e hsel
      exact (hc (by simpa [Item5CenteredState.selection] using hsel i)).elim
  choose A hA hrows using hchildren
  have hfinite tag i : (∑' n, ∑ l, A tag i n l) < ⊤ := by
    refine (hA tag i).trans_lt ?_
    unfold B initialChildCap
    split_ifs <;> first | exact ENNReal.zero_lt_top | exact ENNReal.ofReal_lt_top |
      exact ENNReal.div_lt_top ENNReal.ofReal_ne_top
        (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ _)))
  have hbound := untouchedFixedAllocation_env_of_childLabelSlices X 0 word hw pivot owner c F tags
    hκ hτ hb hc₁ hcΓ hM hg A hfinite (by rw [show 1 + KernelChart.z H = 1 from hζ]; exact one_ne_zero)
    (by
      change 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1
      simpa only [hζ, norm_one, mul_one, div_one] using hreserve)
    (by
      intro d tag i a Z n g
      obtain ⟨U, hU, hzero, hrow⟩ := hrows tag i d
      refine ⟨U, U, ?_, ?_⟩
      · change (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * _
        rw [hζ, inv_one, one_pow, enorm_one, one_mul]
        exact hU
      · intro π h z x α v e L
        refine ⟨hrow π h z x, ?_⟩
        by_cases hc : c i = .regular
        · have hreg : L = none := by
            simp only [L, hc, Item5CenteredState.component, item5CenteredChild]
          rw [hreg, Option.elim_none, ENNReal.ofReal_one, one_mul]
        · rw [hzero hc, mul_zero])
  refine ⟨hbound.1.of_le (fun u p =>
      (fixedAllocationRow_eq_grouped pivot owner c F _ κ b u p).symm.le) ?_,
    hbound.2.of_le (fun u p =>
      (fixedAllocationRow_eq_grouped pivot owner c F _ κ b u p).symm.le) ?_⟩
  · exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hA false i) cap
  · exact mul_le_mul_right (Finset.sum_le_sum fun p _ =>
      Finset.prod_le_prod fun i _ => hA (i == p) i) cap

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
