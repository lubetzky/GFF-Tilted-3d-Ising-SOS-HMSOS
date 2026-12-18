-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointEmpty
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointPositive
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthChildCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import Mathlib.Tactic

/-! # The shell-zero endpoint comparison on ordered allocations -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Activity of an actual shell-zero child. A selected empty child
has no tag, an untouched empty child has the initial ordinary tag,
and positive children use the source-radius estimate. -/
@[expose] noncomputable def initialEndpointChildCap {r : ℕ} (k i : Fin r) (l : ℕ)
    (ρ : ℝ) (ord tagOrd endMass diff : ENNReal) (keep : List (Option ℕ) → Prop) : ENNReal :=
  if l = 0 then
    if i = k then (if keep [] then diff else 0)
    else (if keep [none] then if keep [] then ord else tagOrd else 0)
  else if keep [] then (if i = k then diff else endMass) / ENNReal.ofReal (ρ ^ l) else 0

private theorem initialEndpointChildCap_lt_top {r : ℕ} (k i : Fin r) (l : ℕ)
    {ρ : ℝ} (hρ : 0 < ρ) {ord tagOrd endMass diff : ENNReal}
    (hord : ord < ⊤) (htagOrd : tagOrd < ⊤) (hend : endMass < ⊤) (hdiff : diff < ⊤)
    (keep : List (Option ℕ) → Prop) :
    initialEndpointChildCap k i l ρ ord tagOrd endMass diff keep < ⊤ := by
  unfold initialEndpointChildCap
  split_ifs <;> first | assumption | exact ENNReal.zero_lt_top |
    exact ENNReal.div_lt_top (by first | exact hdiff.ne | exact hend.ne)
      (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ _)))

/-- Sum the fixed-allocation comparison with complete signed Wick factors.
At shell zero the regular component is the only selected component. -/
theorem initialEndpointFixedAllocation_env_of_endpointBounds
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D)
    (hh : X.history 0 = Y.history 0) (hΓ : X.source 0 = Y.source 0)
    (hz : (X.history 0).2 = 0)
    (hX : SourceTranslation D.p X.initial) (hY : SourceTranslation D.p Y.initial)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : (d : JetKernelOneStepColorDatum (r + 2)) → (i : Fin (r + 2)) →
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b c₁ cΓ M ρ δ q Cend aIn : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hρ : 0 < ρ) (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell 0
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y →
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal δ) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → none ∈ tags →
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal q) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y →
      item5EndpointMass (Item5Expansion.positiveWords Z.initial) κWide b s ρ ≤ ENNReal.ofReal Cend) →
    wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn →
    item5EndpointMass (item5Difference (Item5Expansion.positiveWords X.initial)
      (Item5Expansion.positiveWords Y.initial)) κWide b s ρ ≤ ENNReal.ofReal aIn →
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    let B tag i := initialEndpointChildCap k i (item5AllocationSlots owner i).length ρ
      (ENNReal.ofReal δ) (ENNReal.ofReal q) (ENNReal.ofReal Cend) (ENNReal.ofReal aIn) (keep tag)
    let W := ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (c₁ / cΓ) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
    ∀ tag, Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := 0)
      (pivot := pivot) (owner := owner) (c := c) (k := k) F κ τ b (keep tag))
      (if c = (fun _ => .regular) then W *
        (if tag then ∑ p, ∏ i, B (i == p) i else ∏ i, B false i) else 0) := by
  intro s hOrd hTag hEnd hDiff hDiffSource keep B W tag
  by_cases hc : c = (fun _ => .regular)
  · subst c
    simp only [ite_true]
    have hζ : 1 + KernelChart.z (fun i : Fin 1 => X.history i.val) = 1 := by
      change 1 + (X.history 0).2 = 1
      rw [hz, add_zero]
    let colorSlice (A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
        (d : JetKernelOneStepColorDatum (r + 2)) i :=
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0
    have hchildren (z : Bool) (i : Fin (r + 2)) :
        ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
          (∑' n, ∑ l, A n l) ≤ B z i ∧
          ∀ (d : JetKernelOneStepColorDatum (r + 2)),
            let a := d.family
            let Z t := Item5ChildAllocation (L := JetLeg) a (pivot d) owner t
            let n := (a.words i).length
            let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
            ∃ U : Z i → ENNReal,
              (∑' p, U p) ≤ colorSlice A d i ∧
              ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
                (p : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
                let α t := (jetKernelOneStepRelativeOccurrence a (pivot d) (fun t => (p t).1) t).1
                let v : Item5BranchRootedLabel a m (pivot d) := ⟨π, owner, h, ⟨fun _ => .regular, .inl k⟩, p, x⟩
                let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
                Env (fun u a => e * rootedRequestMass X Y 0 d (pivot d) v F κ τ i (keep z) u a) (U (p i)) := by
      let side := if i < k then Y else X
      have hside : side = X ∨ side = Y := by unfold side; split <;> simp
      cases hlen : (item5AllocationSlots owner i).length with
      | zero =>
        have hempty := List.length_eq_zero_iff.mp hlen
        refine ⟨initialEndpointEmptySlice X Y k i F κ τ b (keep z), ?_, ?_⟩
        · refine (initialEndpointEmptySlice_tsum_le X Y k i F hb.le (keep z) hτ hwide).trans ?_
          unfold B initialEndpointChildCap
          rw [hlen, ite_eq_left rfl]
          by_cases hi : i = k
          · rw [ite_eq_left hi, ite_eq_left hi]
            split <;> first | exact hDiff | exact le_rfl
          · rw [ite_eq_right hi, ite_eq_right hi]
            by_cases hkeep : keep z [none]
            · rw [ite_eq_left hkeep, ite_eq_left hkeep]
              cases z
              · rw [ite_eq_left (show keep false [] by simp [keep])]
                exact hOrd side hside
              · have hnone : none ∈ tags := by simpa [keep] using hkeep
                rw [ite_eq_right (show ¬keep true [] by simp [keep])]
                exact hTag side hside hnone
            · rw [ite_eq_right hkeep, ite_eq_right hkeep]
        · intro d a Z n g
          have he : g = sineBranchDegreeWeight b s n := by
            unfold g sineBranchDegreeWeight engineeringDimension
            ring
          rw [he]
          exact rootedRequestMass_zero_emptyEndpoint_env_and_colorSum X Y hh hΓ hz d (pivot d)
            owner k i hempty (fun _ => .regular) rfl F κ b τ hb.le (keep z)
      | succ o =>
        let cap := if i = k then ENNReal.ofReal aIn else ENNReal.ofReal Cend
        have hcap : if i = k then item5EndpointMass
            (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial))
            κWide b s ρ ≤ cap
            else item5EndpointMass (Item5Expansion.positiveWords side.initial) κWide b s ρ ≤ cap := by
          by_cases hi : i = k
          · simpa only [cap, hi, ite_true] using hDiffSource
          · simpa only [cap, hi, ite_false] using hEnd side hside
        obtain ⟨A, hA, hrow⟩ := initialPositiveEndpointColorSlices_of_endpointMass X Y hh hΓ hz hX hY
          owner k i hlen F τ (keep z) hb.le hκ hτ hρ hwide cap hcap
        refine ⟨A, ?_, ?_⟩
        · simpa only [B, initialEndpointChildCap, hlen, Nat.succ_ne_zero, ite_false, cap] using hA
        · intro d
          have he := hrow d (pivot d) (fun _ => .regular) rfl
          dsimp only at he
          rw [hlen] at he
          exact he
    choose A hA hpoint using hchildren
    have hfinite z i : (∑' n, ∑ l, A z i n l) < ⊤ :=
      (hA z i).trans_lt (initialEndpointChildCap_lt_top k i _ hρ
        ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (keep z))
    have he := inheritedFixedAllocation_env_of_childLabelSlices X Y 0 word hw pivot owner
      (fun _ => .regular) k F tags hκ hτ hb hc₁ hcΓ hM hg A hfinite
      (by rw [hζ]; exact one_ne_zero)
      (by simpa only [hζ, norm_one, mul_one, div_one] using hreserve) (by
        intro d z i a Z n g
        obtain ⟨U, hU, hrow⟩ := hpoint z i d
        refine ⟨U, U, ?_, ?_⟩
        · simpa only [hζ, inv_one, one_pow, enorm_one, one_mul] using hU
        · intro π h p x α v e L
          have hL : L = none := by
            unfold L
            simp only [Item5CenteredState.component, item5CenteredChild]
          refine ⟨fun _ => hrow π h p x, ?_⟩
          rw [hL, Option.elim_none, ENNReal.ofReal_one, one_mul])
    cases tag
    · rw [ite_eq_right Bool.false_ne_true]
      refine he.1.of_le (fun _ _ => le_rfl) (mul_le_mul_right ?_ _)
      exact Finset.prod_le_prod fun i _ => hA false i
    · rw [ite_eq_left rfl]
      refine he.2.of_le (fun _ _ => le_rfl) (mul_le_mul_right ?_ _)
      exact Finset.sum_le_sum fun p _ => Finset.prod_le_prod fun i _ => hA (i == p) i
  · rw [ite_eq_right hc]
    refine ⟨fun _ => 0, ?_, by simp⟩
    rintro u ⟨d, π, h, z, x, a⟩
    let v : Item5BranchRootedLabel d.family m (pivot d) := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
    have hbad : ¬ ∀ i, c i ∈ Item5CenteredState.selection D 0
        ((item5AllocationSlots owner i).map (z i).2) := by
      intro hall
      exact hc (funext fun i => by simpa [Item5CenteredState.selection] using hall i)
    exact (originalColumn_row_eq_zero_of_unselectedComponent X Y 0 d (pivot d) v
      hbad F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s (infraredScale D.shell 1) u a).le

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
