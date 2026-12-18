-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGeometry

import Mathlib.Tactic

/-! # Envelope transport along the selected source trim columns -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Env

/-- Each output occurrence reads a single input occurrence. Grouping
the weights of its inverse images gives the column mass. -/
theorem of_columnPullback {P I O : Type*} {row : P → I → ENNReal}
    {out : P → O → ENNReal} {cap K : ENNReal} (h : Env row cap)
    (input : O → I) (w : O → ENNReal)
    (hcol : ∀ i, (∑' o : { o // input o = i }, w o.val) ≤ K)
    (hout : ∀ u o, out u o ≤ w o * row u (input o)) :
    Env out (K * cap) := by
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨fun o => w o * B (input o), fun u o => (hout u o).trans
    (mul_le_mul_right (hB u _) _), ?_⟩
  rw [← ENNReal.tsum_fiberwise (fun o => w o * B (input o)) input]
  calc
    _ = ∑' i, (∑' o : {o // input o = i}, w o.val) * B i := by
      apply tsum_congr
      intro i
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro o
      have he : input o.val = i := o.property
      rw [he]
    _ ≤ _ := (ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hcol i) _).trans
      (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right hsum K))

end Env

namespace Item5RelativeSourceSlot

variable {m : ℕ}

/-- Every normalizing factor in the positive row is strictly positive
at positive weights and outgoing scale. -/
theorem weight_ne_zero (r : Item5RelativeSourceSlot m) (κ b s t : ℝ) (hb : 0 < b)
    (ht : 0 < t) (u : Pt) :
    r.weight κ b s t u ≠ 0 := by
  unfold weight
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- The normalizing factors of one coefficient are finite. -/
theorem weight_ne_top (r : Item5RelativeSourceSlot m) (κ b s t : ℝ) (u : Pt) :
    r.weight κ b s t u ≠ ⊤ :=
  ENNReal.ofReal_ne_top

end Item5RelativeSourceSlot

/-- Outer trim columns at a common cutoff. The window is evaluated on
the relative source word, so it is shared by every physical anchor. -/
abbrev Item5PositiveTrimColumn (m : ℕ) (Z : Item5SamplingWindow) :=
  Σ r : Item5RelativeSourceSlot m, ↥(Item5SourceTrimAddress.window Z r.posWord (r.1 + 2))

namespace Item5PositiveTrimColumn

variable {m : ℕ} {Z : Item5SamplingWindow}

/-- Absolute column weights in the two spatial units. The engineering
and jet weights at the input use the outgoing shell scale. -/
noncomputable def weight (c : Item5PositiveTrimColumn m Z) (D : KernelChart) (j : ℕ)
    (κ b s t : ℝ) : ENNReal :=
  c.1.weight κ b t t 0 * ‖(c.1.relativeTrimProbe D j c.2.val).weight‖ₑ /
    (c.1.trimInput D j c.2.val).weight κ b s t 0

/-- The actual input query of the selected column. -/
noncomputable def input (c : Item5PositiveTrimColumn m Z) (D : KernelChart) (j : ℕ) :
    Item5RelativeSourceSlot m :=
  c.1.trimInput D j c.2.val

/-- After multiplying back by the input units, a column carries the
original absolute probe weight and the output norm weight. -/
theorem weight_mul_input (c : Item5PositiveTrimColumn m Z) (D : KernelChart) (j : ℕ)
    (κ b s t : ℝ) (hb : 0 < b) (ht : 0 < t) (u : Pt) :
    c.weight D j κ b s t * (c.input D j).weight κ b s t u =
      c.1.weight κ b t t u * ‖(c.1.relativeTrimProbe D j c.2.val).weight‖ₑ := by
  rw [c.1.weight_eq_zeroAnchor κ b t t u, (c.input D j).weight_eq_zeroAnchor κ b s t u]
  exact ENNReal.div_mul_cancel
    ((c.input D j).weight_ne_zero κ b s t hb ht 0) ((c.input D j).weight_ne_top κ b s t 0)

end Item5PositiveTrimColumn

/-- The relative trim keeps its marked predecessor occurrence.
The selected index consists of an output slot, one original probe
column and the corresponding occurrence in the input query. -/
abbrev Item5PositiveTrimOccurrence (D : KernelChart) (j m : ℕ) (Z : Item5SamplingWindow)
    (A : Item5RemainderSlot → Item5AddressFamily) :=
  Σ c : Item5PositiveTrimColumn m Z, (A ((c.input D j).atAnchor 0)).Ix

/-- The positive row of the selected trim. It inherits the signed
predecessor coefficient before taking the modulus and leaves all
tag and segment weights on that very same predecessor occurrence. -/
noncomputable def item5PositiveTrimRow {m : ℕ}
    (D : KernelChart) (j : ℕ) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) (u : Pt) (o : Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A) : ENNReal :=
  let r := o.1.input D j
  let B := A (r.atAnchor u)
  let i := pull m u r o.2
  let p := o.1.1.relativeTrimProbe D j o.1.2.val
  if i ∈ B.select F then
    o.1.1.weight κ b t t u * (‖p.weight * B.coefficient i‖ₑ *
      w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i))
  else 0

/-- A bound on the geometric trim columns transports the envelope
without resumming a tag, changing a coefficient sign or spending a
path weight again. It includes zero input activity. -/
theorem item5PositiveTrimRow_env_of_columnMass {m : ℕ}
    (D : KernelChart) (j : ℕ) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (hb : 0 < b) (ht : 0 < t) {K cap : ENNReal}
    (hcolumns : ∀ r : Item5RelativeSourceSlot m,
      (∑' c : {c : Item5PositiveTrimColumn m (F.1.sourceTrim j) // c.input D j = r},
        c.val.weight D j κ b s t) ≤ K)
    (h : Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap) :
    Env (item5PositiveTrimRow (m := m) D j F A pull w κ b t) (K * cap) := by
  let I := Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix
  let O := Item5PositiveTrimOccurrence D j m (F.1.sourceTrim j) A
  let get (o : O) : I := ⟨o.1.input D j, o.2⟩
  refine h.of_columnPullback get (fun o => o.1.weight D j κ b s t) ?_ ?_
  · intro i
    let forget (o : {o : O // get o = i}) :
        {c : Item5PositiveTrimColumn m (F.1.sourceTrim j) // c.input D j = i.1} :=
      ⟨o.val.1, congrArg Sigma.fst o.property⟩
    have hf : Function.Injective forget := by
      rintro ⟨⟨c, v⟩, hv⟩ ⟨⟨d, w⟩, hw⟩ eq
      have he : c = d := congrArg Subtype.val eq
      subst d
      have hpair : (⟨c.input D j, v⟩ : I) = ⟨c.input D j, w⟩ := hv.trans hw.symm
      exact Subtype.ext (congrArg (Sigma.mk c) (Sigma.mk.inj_iff.mp hpair).2.eq)
    exact (ENNReal.tsum_comp_le_tsum_of_injective hf (fun c => c.val.weight D j κ b s t)).trans
      (hcolumns i.1)
  · intro u o
    unfold item5PositiveTrimRow item5RelativeOccurrenceRow
    dsimp only [get]
    split_ifs
    · rw [enorm_mul]
      let c := o.1
      let r := c.input D j
      let B := A (r.atAnchor u)
      let i := pull m u r o.2
      let E := ‖B.coefficient i‖ₑ * w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i)
      let W := ‖(c.1.relativeTrimProbe D j c.2.val).weight‖ₑ
      calc
        _ = (c.1.weight κ b t t u * W) * E := by dsimp only [c, r, B, i, E, W]; ac_rfl
        _ = (c.weight D j κ b s t * r.weight κ b s t u) * E := by
          rw [c.weight_mul_input D j κ b s t hb ht u]
        _ ≤ _ := (mul_assoc ..).le
    · exact zero_le

end TiltedIsing.Impl.RG.Packet3
