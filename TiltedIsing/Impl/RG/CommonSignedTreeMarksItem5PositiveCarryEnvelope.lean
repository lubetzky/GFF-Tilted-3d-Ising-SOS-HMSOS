-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonicalEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarryColumns
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCarrySupport
import Mathlib.Tactic

/-! # The dyadic reserve of the inherited positive carry -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Apply the incoming field units to an inherited remainder, with the
same selection and paid segments at every query. -/
noncomputable def item5NormalizedCarry (A : Item5RemainderSlot → Item5AddressFamily)
    (z : ℂ) (p : Item5RemainderSlot) : Item5AddressFamily :=
  (A p).scale ((1 + z)⁻¹ ^ (p.degree / 2))

/-- The predecessor degrees and jets which can contribute to a positive carry. -/
def Item5RelativeSourceSlot.CarrySupport {m : ℕ} (r : Item5RelativeSourceSlot m) : Prop :=
  Even (r.1 + 2) ∧ (r.1 = 0 → m = 0 → 1 ≤ jetWordOrder r.2.2)

private theorem Item5RelativeSourceSlot.atAnchor_degree {m : ℕ}
    (r : Item5RelativeSourceSlot m) (u : Pt) : (r.atAnchor u).degree = r.1 + 2 := rfl

/-- The sharp reserve for the original selected trim columns. If a
predecessor row vanishes, its whole column fibre contributes zero.
Every other fibre pays the degree normalization and scale change once. -/
theorem item5PositiveTrimCarryRow_env_of_support {m : ℕ}
    (D : KernelChart) (j : ℕ) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s ℓ : ℝ) (z : ℂ) (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    (hsupport : ∀ u r i, ¬ r.CarrySupport →
      item5RelativeOccurrenceRow A (pull m) F w κ b s s u ⟨r, i⟩ = 0)
    {cap : ENNReal} (h : Env (item5RelativeOccurrenceRow A (pull m) F w κ b s s) cap) :
    Env (item5PositiveTrimRow (m := m) D j F (item5NormalizedCarry A z) pull w κ b (s / 2))
      (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap) := by
  let t := s / 2
  let K := ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)))
  let I := Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix
  let C := Item5PositiveTrimColumn m (F.1.sourceTrim j)
  let O := Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) (item5NormalizedCarry A z)
  let get (o : O) : I := ⟨o.1.input D j, o.2⟩
  let W (c : C) := if (c.input D j).CarrySupport then K * c.weight D j κ b t t else 0
  have ht : 0 < t := by dsimp [t]; positivity
  refine h.of_columnPullback get (fun o => W o.1) ?_ ?_
  · intro i
    let forget (o : {o : O // get o = i}) : {c : C // c.input D j = i.1} :=
      ⟨o.val.1, congrArg Sigma.fst o.property⟩
    have hf : Function.Injective forget := by
      rintro ⟨⟨c, v⟩, hv⟩ ⟨⟨d, v'⟩, hv'⟩ eq
      have he : c = d := congrArg Subtype.val eq
      subst d
      have hpair : (⟨c.input D j, v⟩ : I) = ⟨c.input D j, v'⟩ := hv.trans hv'.symm
      exact Subtype.ext (congrArg (Sigma.mk c) (Sigma.mk.inj_iff.mp hpair).2.eq)
    refine (ENNReal.tsum_comp_le_tsum_of_injective hf (fun c => W c.val)).trans ?_
    by_cases hi : i.1.CarrySupport
    · have hw (c : {c : C // c.input D j = i.1}) :
          W c.val = K * c.val.weight D j κ b t t := by
        unfold W
        rw [ite_eq_left (c.property.symm ▸ hi)]
      simp only [hw, ENNReal.tsum_mul_left]
      simpa only [mul_one] using mul_le_mul_right
        (Item5PositiveTrimColumn.tsum_weight_le_of_carrySupport (Z := F.1.sourceTrim j)
          D j i.1 hi.2 hκ hb ht) K
    · have hw (c : {c : C // c.input D j = i.1}) : W c.val = 0 := by
        unfold W
        rw [ite_eq_right (c.property.symm ▸ hi)]
      simp only [hw, tsum_zero, zero_le]
  · intro u o
    let c := o.1
    let r := c.input D j
    let B := A (r.atAnchor u)
    let i := pull m u r o.2
    let P := ‖(c.1.relativeTrimProbe D j c.2.val).weight‖ₑ
    let a := ‖(1 + z)⁻¹ ^ ((r.1 + 2) / 2)‖ₑ
    let E := ‖B.coefficient i‖ₑ * w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i)
    have hcol := c.weight_mul_input D j κ b t t hb ht u
    have hrow :
        item5PositiveTrimRow D j F (item5NormalizedCarry A z) pull w κ b t u o =
          c.weight D j κ b t t * (r.weight κ b t t u * a) *
            (if i ∈ B.select F then E else 0) := by
      unfold item5PositiveTrimRow
      change (if i ∈ B.select F then
        c.1.weight κ b t t u * (‖(c.1.relativeTrimProbe D j c.2.val).weight *
          (((1 + z)⁻¹ ^ ((r.atAnchor u).degree / 2)) * B.coefficient i)‖ₑ *
          w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i)) else 0) = _
      split_ifs
      · rw [Item5RelativeSourceSlot.atAnchor_degree, enorm_mul, enorm_mul]
        calc
          _ = (c.1.weight κ b t t u * P) * (a * E) := by
            dsimp only [P, a, E]
            ac_rfl
          _ = _ := by
            rw [← hcol]
            ac_rfl
      · simp only [mul_zero]
    let e := if i ∈ B.select F then E else 0
    have hin : item5RelativeOccurrenceRow A (pull m) F w κ b s s u (get o) =
        r.weight κ b s s u * e := by
      unfold item5RelativeOccurrenceRow
      change (if i ∈ B.select F then r.weight κ b s s u * E else 0) = _
      by_cases hi : i ∈ B.select F <;> simp only [e, hi, ite_true, ite_false, mul_zero]
    change item5PositiveTrimRow D j F (item5NormalizedCarry A z) pull w κ b t u o ≤
      W c * item5RelativeOccurrenceRow A (pull m) F w κ b s s u (get o)
    rw [hrow, hin]
    by_cases hr : r.CarrySupport
    · have ha : r.weight κ b t t u * a ≤ K * r.weight κ b s s u :=
        r.weight_normalize_halve_le_of_ratio z κ b s ℓ u hκ hb.le hs hℓ₀ hℓ hr.1 hr.2 hz
      have hw : W c = K * c.weight D j κ b t t := ite_eq_left hr
      rw [hw]
      change c.weight D j κ b t t * (r.weight κ b t t u * a) * e ≤ _
      exact (mul_le_mul_left (mul_le_mul_right ha _) _).trans_eq (by ac_rfl)
    · have he := hsupport u r o.2 hr
      change item5RelativeOccurrenceRow A (pull m) F w κ b s s u (get o) = 0 at he
      rw [hin] at he
      have he' := (mul_eq_zero.mp he).resolve_left (r.weight_ne_zero κ b s s hb hs u)
      change e = 0 at he'
      change c.weight D j κ b t t * (r.weight κ b t t u * a) * e ≤ _
      simp only [he', mul_zero, zero_le]

end TiltedIsing.Impl.RG.Packet3
