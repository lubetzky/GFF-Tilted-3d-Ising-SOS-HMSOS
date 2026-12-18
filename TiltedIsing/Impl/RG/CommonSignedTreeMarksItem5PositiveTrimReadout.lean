-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimTransport

import Mathlib.Tactic

/-! # The actual positive trim cutoff in relative column coordinates -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RelativeSourceSlot

/-- An absolute trim cutoff uses the same selected columns at every
anchor. Each column reads the actual translated predecessor cutoff
and keeps its tag and segment weights. -/
theorem cutoffMass_trimFamily_eq {m : ℕ} (r : Item5RelativeSourceSlot m)
    (D : KernelChart) (j : ℕ) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (u : Pt) :
    ((r.atAnchor u).trimFamily D j A).cutoffMass F w =
      ∑ i ∈ Item5SourceTrimAddress.window (F.1.sourceTrim j) r.posWord (r.1 + 2),
        ‖(r.relativeTrimProbe D j i).weight‖ₑ * (A ((r.trimInput D j i).atAnchor u)).cutoffMass F w := by
  conv_lhs =>
    rw [r.atAnchor_eq_translate_zero u, r.atAnchor_zero]
  simp only [Item5RemainderSlot.translateSources, Item5RemainderSlot.trimFamily,
    Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
  change (∑ i ∈ Item5SourceTrimAddress.window (F.1.sourceTrim j)
      (item5TranslateSource u r.posWord.1, r.posWord.2.map (item5TranslateSource u)) (r.1 + 2),
    let p := Item5SourceTrimAddress.probe D (j + 1)
      (item5TranslateSource u r.posWord.1, r.posWord.2.map (item5TranslateSource u))
      (r.1 + 2) r.2.2 (fun k => r.2.1.1 k + u) i
    ‖p.weight‖ₑ * (A p.slot).cutoffMass F w) = _
  rw [Item5SourceTrimAddress.window_translate]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [r.trimInput_translate D j u i (F.1.sourceTrim j) hi]

end Item5RelativeSourceSlot

private theorem relativeOccurrence_tsum_eq_cutoffMass {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily) (pull : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (r : Item5RelativeSourceSlot m)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (u : Pt) (z : ℂ) (W : ENNReal) :
    let B := A (r.atAnchor u)
    (∑' k : (A (r.atAnchor 0)).Ix,
      let i := pull m u r k
      if i ∈ B.select F then W * (‖z * B.coefficient i‖ₑ *
        w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i)) else 0) =
      W * (‖z‖ₑ * B.cutoffMass F w) := by
  intro B
  let f (i : B.Ix) := W * (‖z * B.coefficient i‖ₑ *
    w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i))
  let g (i : B.Ix) := if i ∈ B.select F then f i else 0
  change (∑' i, g (pull m u r i)) = _
  rw [(pull m u r).tsum_eq g, tsum_eq_sum (s := B.select F) (fun i hi => ite_eq_right hi)]
  simp only [f, Finset.sum_ite_mem, Finset.inter_self, enorm_mul, mul_assoc, ← Finset.mul_sum]
  rfl

/-- Reindex the actual absolute output sum at a fixed source anchor
by the relative trim columns and their unchanged inner occurrences.
This equality keeps the common cutoff and does not combine equal probes. -/
theorem item5PositiveTrimRow_tsum_eq_cutoffMass {m : ℕ}
    (D : KernelChart) (j : ℕ) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b t : ℝ) (u : Pt) :
    (∑' o, item5PositiveTrimRow (m := m) D j F A pull w κ b t u o) =
      item5SourceAddressMassAtPin (fun s => (s.trimFamily D j A).cutoffMass F w) κ b t t m u := by
  rw [item5SourceAddressMassAtPin_eq_tsum_relative, ENNReal.tsum_sigma']
  change (∑' c : Item5PositiveTrimColumn m (F.1.sourceTrim j),
    ∑' i : (A ((c.input D j).atAnchor 0)).Ix, item5PositiveTrimRow D j F A pull w κ b t u ⟨c, i⟩) = _
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro r
  let Z := Item5SourceTrimAddress.window (F.1.sourceTrim j) r.posWord (r.1 + 2)
  let f (i : Item5SourceTrimAddress) := r.weight κ b t t u *
    (‖(r.relativeTrimProbe D j i).weight‖ₑ *
      (A ((r.trimInput D j i).atAnchor u)).cutoffMass F w)
  calc
    _ = ∑' i : Z, f i.val := by
      apply tsum_congr
      intro i
      exact relativeOccurrence_tsum_eq_cutoffMass A pull F (r.trimInput D j i.val) w u
        (r.relativeTrimProbe D j i.val).weight (r.weight κ b t t u)
    _ = ∑ i ∈ Z, f i := by
      rw [tsum_fintype]
      exact Finset.sum_attach Z f
    _ = _ := by rw [r.cutoffMass_trimFamily_eq, Finset.mul_sum]

/-- The column envelope gives the unchanged summed-anchor bound on
the actual recursive remainder trim. -/
theorem item5TrimFamily_massAtPin_le_of_columnMass {m : ℕ}
    (D : KernelChart) (j : ℕ) (F : Item5Cutoff) (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (hb : 0 < b) (ht : 0 < t) {K cap : ENNReal}
    (hcolumns : ∀ r : Item5RelativeSourceSlot m,
      (∑' c : {c : Item5PositiveTrimColumn m (F.1.sourceTrim j) // c.input D j = r},
        c.val.weight D j κ b s t) ≤ K)
    (h : Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap) (u : Pt) :
    item5SourceAddressMassAtPin (fun s => (s.trimFamily D j A).cutoffMass F w)
      κ b t t m u ≤ K * cap := by
  rw [← item5PositiveTrimRow_tsum_eq_cutoffMass D j F A pull w κ b t u]
  exact (item5PositiveTrimRow_env_of_columnMass D j F A pull w κ b s t hb ht hcolumns h).tsum_le u

end TiltedIsing.Impl.RG.Packet3
