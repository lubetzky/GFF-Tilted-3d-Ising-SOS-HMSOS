-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialLabelBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceCount

import Mathlib.Tactic

/-! # Initial vacuum covariance at an ordered allocation -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- At shell zero, both line and cofactor marks use the same new-side
endpoint arrays. The covariance count uses the two ordinary shell
controls and the relative line and entry bounds. -/
theorem sum_initialVacuumCovarianceAllocation_le_of_endpointBounds :
    ∃ L : ℝ, 0 < L ∧ ∀ {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrescribedExpansion D) (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (hYt : SourceTranslation D.p Y.initial)
    (e : SourceWord) (he : e.length = m + 1) (owner : Fin (m + 1) → Fin (r + 1))
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ κWide τ b ρ c₁ cΓ M δ q Cend a₀ : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hρ : 0 < ρ) (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (ha₀ : 0 ≤ a₀)
    (hreserve : 4 * (Real.sqrt cΓ / b) ≤ 1 / 4)
    (hgX : D.item5ShellControl 0 (X.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hgY : D.item5ShellControl 0 (Y.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hgXY : X.RelativePairing Y 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M a₀),
    let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
    let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    item5EndpointMass (Item5Expansion.positiveWords Y.initial) κWide b s ρ ≤ ENNReal.ofReal Cend →
    wickJoinedNormAt Y.ordinary κWide b s ≤ ENNReal.ofReal δ →
    (none ∈ tags → wickJoinedNormAt Y.ordinary κWide b s ≤ ENNReal.ofReal q) →
    let l i := (item5AllocationSlots owner i).length
    let B (flag : Bool) i := if l i = 0 then
        (if flag then ENNReal.ofReal q else ENNReal.ofReal δ)
      else if flag then 0 else ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ l i)
    let row (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
      (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
      (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
      (k : Fin h.1.val.toList.length ⊕
        (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))) :=
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, fun _ => .regular, .inr k⟩, z, x⟩
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow old new 0 F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' z, ∑' x, ∑ k, row d h z x k) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
        ((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l i).factorial : ℝ)) *
      ENNReal.ofReal (L * a₀ * ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r)) *
      (if tag then ∑ p, ∏ i, B (i == p) i else ∏ i, B false i) := by
  obtain ⟨L, hL, count⟩ := sum_weightedVacuumCovariance_allColors_le_of_labelSlices
  refine ⟨L, hL, ?_⟩
  intro D r m X Y hX hY hYt e he owner F tags tag u κ κWide τ b ρ c₁ cΓ M δ q Cend a₀
    hκ hτ hb hρ hwide hc₁ hcΓ hM ha₀ hreserve hgX hgY hgXY old new s t hEnd hOrd hTag l B row
  let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
  have htOld : SourceTranslation D.p old.initial := hYt
  have htNew : SourceTranslation D.p new.initial := hYt
  choose A hA hlabel using fun flag i =>
    initialChild_labelSlices_of_endpointBounds old new new hX hY htOld htNew htNew false
      owner i F hκ hb.le hρ hτ hwide (keep flag) (ENNReal.ofReal Cend) hEnd
  have hB flag i : (∑' n, ∑ l, A flag i n l) ≤ B flag i := by
    refine (hA flag i).trans ?_
    by_cases hl : l i = 0
    · change (if l i = 0 then _ else _) ≤ _
      simp only [hl, ite_true, Bool.false_eq_true, ite_false, B]
      cases flag
      · have h : wickJoinedNormAt new.ordinary κWide b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := hOrd
        simpa [keep] using h
      · by_cases hp : none ∈ tags
        · have h : wickJoinedNormAt new.ordinary κWide b (infraredScale D.shell 0) ≤ ENNReal.ofReal q :=
            hTag hp
          simpa [keep, hp] using h
        · simp [keep, hp]
    · change (if l i = 0 then _ else _) ≤ _
      rw [if_neg hl]
      have hl' : (item5AllocationSlots owner i).length = l i := rfl
      cases flag <;> simp [B, hl, keep, hl']
  have hfinite flag i : (∑' n, ∑ l, A flag i n l) < ⊤ := (hB flag i).trans_lt (by
    unfold B
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
    · exact ENNReal.div_lt_top ENNReal.ofReal_lt_top.ne
        (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ _))))
  have hzX : 1 + (X.history 0).2 = 1 := by rw [hX, add_zero]
  have hzY : 1 + (Y.history 0).2 = 1 := by rw [hY, add_zero]
  have hstep := count X Y 0 e he owner (fun _ => .regular) F tags tag u
    hκ hτ hb hgX hgY hgXY (by rw [hzX]; exact one_ne_zero) (by rw [hzY]; exact one_ne_zero)
    ha₀ hc₁ hcΓ hM (U := 1) (activity := a₀) le_rfl (by simp [hzX]) (by simp [hzY])
    (by simp [hzY, hX, hY]) A (by simpa [hzY] using hreserve) hfinite (by
      intro d h flag i Z K
      obtain ⟨U, hU, hpoint⟩ := hlabel flag i d
      refine ⟨U, U, ?_, ?_⟩
      · simpa only [hzY, inv_one, one_pow, enorm_one, one_mul] using hU
      · intro z _
        refine ⟨fun x k => hpoint h (.inr k) rfl _ rfl u z x, ?_⟩
        change ENNReal.ofReal 1 * U (z i) ≤ U (z i)
        rw [ENNReal.ofReal_one, one_mul])
  refine hstep.trans (mul_le_mul_right ?_ _)
  cases tag
  · simpa only [Bool.false_eq_true, ite_false] using
      (Finset.prod_le_prod (s := Finset.univ) fun i _ => hB false i)
  · simpa only [ite_true] using
      (Finset.sum_le_sum (s := Finset.univ) fun p _ =>
        Finset.prod_le_prod (s := Finset.univ) fun i _ => hB (i == p) i)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
