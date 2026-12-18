-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedSineColor

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchActivitySum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchColorSum
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic

/-! # The tagged sine arity count for the unchanged ordinary family -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- At fixed arity the tagged sine cutoff is controlled by the actual
old-unit label activities. The required tag keeps its original child choice. The only input masses are earlier ordinary
remainder rows at their original common cutoff. -/
theorem ordinaryUnchangedWickMassAtArity_sine_le_of_regularMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (j r : ℕ)
    (hD : D.loc = .sine) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hΓ : 0 < cΓ) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let θ := Real.sqrt cΓ / b
    let lam := c₁ / cΓ
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i (v : Item5OrdinaryRow) := (X.addressRemainder (j + 1) v.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ (keep p i))
    ∀ (S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M),
    ζ ≠ 0 → a + 4 * θ ≤ 1 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
    X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ (fun ts => ∃ u ∈ ts, u ∈ tags) ≤
      ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹) *
        ∑ p : Fin (r + 2),
          ∏ i, (Item5OrdinaryRow.mass (A p i) κ b s s +
            if keep p i [some (j + 1)] then
              ∑ c ∈ Item5InputComponent.all, wickSineLabelActivity b s
                (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ S.radius c l)
            else 0) := by
  intro s H ζ a θ lam keep A S hζ hreserve hA
  let I := Fin (r + 2)
  let sibling (i : I) : I := if i = 0 then ⟨1, by omega⟩ else 0
  have hsibling (i : I) : i ≠ sibling i := by
    by_cases hi : i = 0
    · intro he
      have hval := congrArg Fin.val he
      simp [sibling, hi] at hval
    · exact fun he => hi (he.trans (ite_eq_right hi))
  let B p i c := X.inheritedSineLabelSlice X j F κ τ S.radius (keep p i) (sibling i) i c
  have hR (p i : I) : X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep p i) (sibling i) i =
      A p i := by
    funext v
    simp only [inheritedOrdinaryRegularRows, hsibling, ite_false, ite_self, A]
  have hRfin (p i : I) : Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X (j + 1) F τ (keep p i) (sibling i) i) κ b s s < ⊤ := by
    rw [hR]
    exact hA p i
  let U := Item5InputComponent.all
  let Cs := Finset.univ.pi (fun _ : I => U)
  let hsel : Item5CenteredState.selection D (j + 1) [] = U := by
    simp [Item5CenteredState.selection, hD, U]
  let W (d : JetKernelOneStepColorDatum (r + 2)) (p : I) (c : I → Item5InputComponent) :=
    ENNReal.ofReal (sineBranchWeight d a θ lam *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        sineBranchDegreeWeight b s (d.degree i + 2) * B p i (c i) (d.degree i + 2) l else 0)
  have hBfin (p i : I) (c : Item5InputComponent) (hc : c ∈ U) :
      wickSineLabelActivity b s (B p i c) < ⊤ := by
    have hM : 1 ≤ max 1 M := le_max_left ..
    have hRadius : S.radius ≤ max 1 M * s := S.radius_le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) S.shell.scale_pos.le)
    have htotal : (∑ c ∈ U, wickSineLabelActivity b s (B p i c)) < ⊤ :=
      X.inheritedSineLabelSlice_sum_activity_lt_top X j F κ τ b S.radius (max 1 M)
        hb S.radius_nonneg hM hRadius (keep p i) (sibling i) i (by rw [hR]; exact hA p i)
    exact (Finset.single_le_sum (f := fun c => wickSineLabelActivity b s (B p i c))
      (fun _ _ => bot_le) hc).trans_lt htotal
  have hs := S.shell.scale_pos
  have h₁ : 0 < c₁ := pos_of_mul_pos_right S.shell.line_pos (norm_nonneg ζ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hlam : 0 ≤ lam := div_nonneg h₁.le hΓ.le
  let E := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
    ((2 : ℝ) ^ (r + 2))⁻¹)
  have hcanon : X.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ
      (fun ts => ∃ u ∈ ts, u ∈ tags) ≤
      ∑' d, ∑ c ∈ Cs, ∑ p : I, W d p (fun i => c i (Finset.mem_univ i)) := by
    have hplace := X.ordinaryUnchangedWickMassAtArity_le_completePlacement F (j + 1) r κ b τ
      (fun ts => ∃ u ∈ ts, u ∈ tags)
    dsimp only at hplace
    rw [hsel] at hplace
    refine hplace.trans ?_
    apply ENNReal.tsum_le_tsum
    intro d
    let placed (c : (i : I) → i ∈ Finset.univ → Item5InputComponent) :=
      let q := d.pairs
      let n := d.external
      let p : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
      let t := infraredScale D.shell (j + 2)
      ∑ h : ChannelIx d.family,
        ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) p)).2 = 0},
          let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
          let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
          let addr : Item5CenteredUnmarkedAddress d.family [] :=
            ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, c⟩
          ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
            ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
            (addr.addressChildren (D := D) H (X.source (j + 1)) d.mask (X.paired (j + 1)).value l x
              (X.addressRemainder (j + 1))).cutoffMass F
                (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))
    rw [Finset.sum_comm (s := (Finset.univ : Finset (ChannelIx d.family))) (t := Cs)]
    change ∑ c ∈ Cs, placed c ≤ _
    refine Finset.sum_le_sum (s := Cs) (f := placed) ?_
    intro c _
    have h := item5_ordinaryUnchangedSineBranch_tagged_color_le_of_regularMass X hD d
      (fun i => c i (Finset.mem_univ i)) sibling hsibling F tags hκ hτ hb hΓ S hζ
      hRfin
    have hc : (fun i (_ : i ∈ (Finset.univ : Finset I)) => c i (Finset.mem_univ i)) = c := by
      funext i hi
      rfl
    dsimp only at h
    rw [hc] at h
    exact h
  refine hcanon.trans ?_
  have hmove : (∑' d, ∑ c ∈ Cs, ∑ p : I,
      W d p (fun i => c i (Finset.mem_univ i))) =
      ∑ p : I, ∑ v ∈ Fintype.piFinset (fun _ : I => U), ∑' d, W d p v := by
    unfold Cs
    simp_rw [Finset.sum_univ_pi, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact Finset.sum_comm
  have hactivities (p i : I) :
      (∑ c ∈ U, wickSineLabelActivity b s (B p i c)) =
        Item5OrdinaryRow.mass (A p i) κ b s s +
          if keep p i [some (j + 1)] then
            ∑ c ∈ U, wickSineLabelActivity b s
              (fun _ l => Item5InputComponent.oldUnitLabelSlice D H κ S.radius c l)
          else 0 := by
    have he := X.inheritedSineLabelSlice_sum_activity X j F κ τ b S.radius hb
      (keep p i) (sibling i) i (by rw [hR]; exact hA p i)
    simpa only [B, U, hR, hsibling, ne_eq, not_false_eq_true, true_and, ite_self, H] using he
  refine le_trans (show _ ≤ E * ∑ p : I, ∏ i, ∑ c ∈ U,
    wickSineLabelActivity b s (B p i c) from ?_) ?_
  swap
  · apply le_of_eq
    apply congrArg (fun v : ENNReal => E * v)
    apply Finset.sum_congr rfl
    intro p _
    exact Finset.prod_congr rfl (fun i _ => hactivities p i)
  rw [hmove, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.prod_univ_sum (fun _ : I => U) (fun i c => wickSineLabelActivity b s (B p i c)),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have h := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega) a θ lam b s
    ha hθ hlam hb hs hreserve (fun i => B p i (v i))
    (fun i n l => item5_inheritedSineLabelSlice_nonneg X X j F κ τ S.radius S.radius_nonneg
      (keep p i) (sibling i) i (v i) n l)
    (fun i => hBfin p i (v i) ((Fintype.mem_piFinset.mp hv) i))
  simpa only [W, E, show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
