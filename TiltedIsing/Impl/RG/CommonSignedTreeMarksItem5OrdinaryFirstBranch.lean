-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranchColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedBranchSine

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingWickField
import Mathlib.Tactic

/-! # Summing all initial ordinary branching arities on the common cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- A nonzero complete first-shell ordinary Wick row has an initial
endpoint, so the universal tag recovers the unrestricted mass. -/
theorem ordinaryInitialWickMassAtArity_eq_universalTag {D : KernelChart}
    (X : Item5PrimitivePrefix D) (F : Item5Cutoff) (r : ℕ)
    (hz : (X.history 0).2 = 0) (κ b τ : ℝ) :
    X.ordinaryUnchangedWickMassAtArity F 0 r κ b τ (fun _ => True) =
      X.ordinaryUnchangedWickMassAtArity F 0 r κ b τ
        (fun ts => ∃ u ∈ ts, u ∈ (Set.univ : Set (Option ℕ))) := by
  unfold ordinaryUnchangedWickMassAtArity
  dsimp only
  apply congrArg (fun A => Item5OrdinaryRow.mass A κ b (infraredScale D.shell 0)
    (infraredScale D.shell 1))
  funext v
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  refine Item5AddressFamily.cutoffMass_eq_universalTag_of_endpoint ?_ D τ
  have hc := ((Item5UnmarkedFieldAddress.mem_window_iff D 0 F
    (v.slot.exteriorProbe D π).slot.positions i).mp (Finset.mem_filter.mp hi).1).2.2
  refine item5_ordinary_unmarkedWick_hasEndpoint i.2 (fun u => X.history u.val) (X.source 0)
    i.1.datum.mask _ _ _ (X.addressRemainder 0) F
    (fun s hs => X.addressRemainder_ordinary_hasEndpoint hz 0 s hs F)
    (fun he => ?_) (fun k _ => ?_)
  · have he' : he = rfl := Subsingleton.elim _ _
    cases he'
    exact hz
  · simpa [Item5UnmarkedFieldAddress.ComponentsAllowed, Item5CenteredState.selection] using hc k

/-- The tagged initial branch sum counts the actual complete ordinary
rows on the original cutoff. -/
theorem ordinaryInitialWickMass_branch_tagged_le_of_joined
    {D : KernelChart} (X : Item5PrimitivePrefix D) (F : Item5Cutoff)
    (hz₀ : (X.history 0).2 = 0) (tags : Set (Option ℕ)) {κ τ c₁ cΓ b x q : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hx : 0 ≤ x) (hq : 0 ≤ q) :
    let s := infraredScale D.shell 0
    let H : Hist 0 := fun i => X.history i.val
    let ζ := 1 + KernelChart.z H
    let lam := c₁ / cΓ
    let tag (ts : List (Option ℕ)) := ∃ u ∈ ts, u ∈ tags
    let N (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun u => (X.addressRemainder 0 u.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    JetKernelTreeShellControl (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2))
      s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    N (fun _ => True) ≤ ENNReal.ofReal x → N tag ≤ ENNReal.ofReal q →
    lam * x ≤ 1 →
    (∑' r, X.ordinaryUnchangedWickMassAtArity F 0 (r + 1) κ b τ tag) ≤
      ENNReal.ofReal (2 * lam * x * q) := by
  intro s H ζ lam tag N S hreserve hAll hTag hsmall
  have hζ : ζ ≠ 0 := by
    change 1 + (X.history 0).2 ≠ 0
    rw [hz₀, add_zero]
    exact one_ne_zero
  have hlam : 0 ≤ lam := div_nonneg ((pos_of_mul_pos_right S.line_pos (norm_nonneg ζ)).le) hΓ.le
  refine le_trans (ENNReal.tsum_le_tsum (fun r => ?_))
    (sineBranch_taggedSeries_le lam x q hlam hx hq hsmall)
  let I := Fin (r + 2)
  let sibling (i : I) : I := if i = 0 then ⟨1, by omega⟩ else 0
  have hsibling (i : I) : i ≠ sibling i := by
    by_cases hi : i = 0
    · intro he
      have hval := congrArg Fin.val he
      simp [sibling, hi] at hval
    · exact fun he => hi (he.trans (ite_eq_right hi))
  let keep (p i : I) (ts : List (Option ℕ)) := i = p → tag ts
  let A (p i : I) (v : Item5OrdinaryRow) :=
    (X.addressRemainder 0 v.slot).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ (keep p i))
  let B (p i : I) := Item5OrdinaryRow.mass (A p i) κ b s s
  have hkeep (p i : I) : keep p i = if i = p then tag else fun _ => True := by
    funext ts
    by_cases hi : i = p <;> simp [keep, hi]
  have hOther (p i : I) (hi : i ≠ p) : B p i ≤ ENNReal.ofReal x := by
    change N (keep p i) ≤ _
    rw [hkeep, ite_eq_right hi]
    exact hAll
  have hMarked (p : I) : B p p ≤ ENNReal.ofReal q := by
    change N (keep p p) ≤ _
    rw [hkeep, ite_eq_left rfl]
    exact hTag
  have hfin (p i : I) : B p i < ⊤ := by
    by_cases hi : i = p
    · subst i
      exact (hMarked p).trans_lt ENNReal.ofReal_lt_top
    · exact (hOther p i hi).trans_lt ENNReal.ofReal_lt_top
  let L p i := X.ordinaryInitialLabelSlice F κ τ (keep p i)
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let θ := Real.sqrt cΓ / b
  let W (d : JetKernelOneStepColorDatum (r + 2)) (p : I) :=
    ENNReal.ofReal (sineBranchWeight d a θ lam *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        sineBranchDegreeWeight b s (d.degree i + 2) * L p i (d.degree i + 2) l else 0)
  have hcanon : X.ordinaryUnchangedWickMassAtArity F 0 (r + 1) κ b τ tag ≤
      ∑' d, ∑ p : I, W d p := by
    have hplace := X.ordinaryUnchangedWickMassAtArity_le_completePlacement F 0 r κ b τ tag
    dsimp only at hplace
    have hsel : Item5CenteredState.selection D 0 [] = {.regular} := by
      simp [Item5CenteredState.selection]
    rw [hsel] at hplace
    refine hplace.trans ?_
    apply ENNReal.tsum_le_tsum
    intro d
    have hpi : Finset.univ.pi (fun _ : I => ({.regular} : Finset Item5InputComponent)) =
        {fun _ _ => Item5InputComponent.regular} := by
      ext f
      simp only [Finset.mem_pi, Finset.mem_singleton]
      exact ⟨fun hf => funext fun i => funext fun hi => hf i hi, fun he i hi => congrFun (congrFun he i) hi⟩
    rw [hpi]
    simp only [Finset.sum_singleton]
    exact item5_ordinaryInitialBranch_tagged_color_le_of_mass X hz₀ d sibling hsibling
      F tags hκ hτ (zero_lt_one.trans_le hb) hΓ S hζ hfin
  let E₀ := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * lam ^ (r + 1) *
    ((2 : ℝ) ^ (r + 2))⁻¹)
  have hA (p i : I) : wickSineLabelActivity b s (L p i) = B p i :=
    Item5OrdinaryRow.regularActivitySlice_mass (A p i) (zero_lt_one.trans_le hb) S.scale_pos (hfin p i)
  refine hcanon.trans (le_trans (show _ ≤ E₀ * ∑ p, ∏ i, B p i from ?_) ?_)
  · rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have h := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega) a θ lam b s
      (by unfold a; positivity) (by unfold θ; positivity) hlam (zero_lt_one.trans_le hb)
      S.scale_pos hreserve (L p)
      (fun i n l => by cases n with
        | zero => exact le_rfl
        | succ n => cases n with
          | zero => exact le_rfl
          | succ n => exact ENNReal.toReal_nonneg)
      (fun i => (hA p i).symm ▸ hfin p i)
    simpa only [W, E₀, hA, show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using h
  · apply mul_le_mul_right
    calc
      (∑ p : I, ∏ i, B p i) ≤ ∑ _p : I, ENNReal.ofReal q * ENNReal.ofReal x ^ (r + 1) := by
        apply Finset.sum_le_sum
        intro p _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
        refine mul_le_mul' (hMarked p) ?_
        calc
          _ ≤ ∏ _i ∈ Finset.univ.erase p, ENNReal.ofReal x :=
            Finset.prod_le_prod (fun i hi => hOther p i (Finset.ne_of_mem_erase hi))
          _ = _ := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p),
              Finset.card_univ, Fintype.card_fin]
            rfl
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
