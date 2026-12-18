-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveShellMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitCoordinates

/-! # Relative coefficient queries and their recursive occurrences -/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The field labels, all field offsets and all ordered source offsets
for a positive coefficient query. The recursive addresses are attached
to these queries before a contraction or trim is summed. -/
abbrev Item5RelativeSourceSlot (m : ℕ) :=
  Σ n : ℕ, Item5SourcePlacement (n + 2) m 0 × (Fin (n + 2) → JetLeg)

/-- Restore a relative query at the chosen first-source anchor. -/
def Item5RelativeSourceSlot.atAnchor {m : ℕ} (r : Item5RelativeSourceSlot m) (u : Pt) :
    Item5RemainderSlot :=
  let p := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
  ⟨List.ofFn p.2.val, r.1 + 2, r.2.2, p.1⟩

/-- The full weight outside the recursive occurrence family. -/
noncomputable def Item5RelativeSourceSlot.weight {m : ℕ} (r : Item5RelativeSourceSlot m)
    (κ b s t : ℝ) (u : Pt) : ENNReal :=
  let p := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
  let n := r.1 + 2
  ENNReal.ofReal (b ^ n / n.factorial *
    t ^ (-engineeringDimension n (m + 1)) * t ^ jetWordOrder r.2.2 *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val)))))

/-- Express the cutoff norm in relative outer coordinates. -/
theorem item5SourceAddressMassAtPin_eq_tsum_relative (A : Item5RemainderSlot → ENNReal)
    (κ b s t : ℝ) (m : ℕ) (u : Pt) :
    item5SourceAddressMassAtPin A κ b s t m u =
      ∑' r : Item5RelativeSourceSlot m, r.weight κ b s t u * A (r.atAnchor u) := by
  let a (n : ℕ) (p : Item5SourcePlacement (n + 2) m u) (l : Fin (n + 2) → JetLeg) :=
    ENNReal.ofReal (b ^ (n + 2) / (n + 2).factorial *
      t ^ (-engineeringDimension (n + 2) (m + 1)) * t ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s
        (Fin.append p.1 (anchor ∘ p.2.val))))) *
      A ⟨List.ofFn p.2.val, n + 2, l, p.1⟩
  rw [ENNReal.tsum_sigma' (f := fun r : Item5RelativeSourceSlot m =>
    r.weight κ b s t u * A (r.atAnchor u))]
  apply tsum_congr
  intro n
  calc
    _ = ∑' e : Item5PinnedSources m u, ∑' x : Fin (n + 2) → Pt, ∑' l, a n (x, e) l := by
      exact tsum_congr fun e => ENNReal.tsum_comm
    _ = ∑' p : Item5SourcePlacement (n + 2) m u × (Fin (n + 2) → JetLeg), a n p.1 p.2 := by
      rw [ENNReal.tsum_prod (f := a n)]
      rw [ENNReal.tsum_prod (f := fun x e => ∑' l, a n (x, e) l)]
      exact ENNReal.tsum_comm
    _ = _ := ((Equiv.prodCongr (item5TranslateSourcePlacement (n + 2) m 0 u)
      (Equiv.refl _)).tsum_eq (fun p => a n p.1 p.2)).symm

/-- The selected recursive occurrence stays a separate address, and the
cutoff is evaluated after restoring the absolute query. Here `pull` is
the reindexing of occurrence types along the translation of the query. -/
noncomputable def item5RelativeOccurrenceRow {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m), (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) : ENNReal :=
  open Classical in
  let B := A (a.1.atAnchor u)
  let i := pull u a.1 a.2
  if i ∈ B.select F then
    a.1.weight κ b s t u * (‖B.coefficient i‖ₑ *
      w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i))
  else 0

/-- The occurrence envelope projects to the original absolute sum on
the same cutoff, with the field factorial and weights included once. -/
theorem item5SourceAddressMassAtPin_le_of_occurrenceEnvelope {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m), (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) {cap : ENNReal}
    (h : Env (item5RelativeOccurrenceRow A pull F w κ b s t) cap) :
    item5SourceAddressMassAtPin (fun r => (A r).cutoffMass F w) κ b s t m u ≤ cap := by
  classical
  refine le_trans ?_ (h.tsum_le u)
  rw [item5SourceAddressMassAtPin_eq_tsum_relative,
    ENNReal.tsum_sigma' (f := item5RelativeOccurrenceRow A pull F w κ b s t u)]
  apply ENNReal.tsum_le_tsum
  intro r
  let B := A (r.atAnchor u)
  let f (i : B.Ix) := ‖B.coefficient i‖ₑ *
    w (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i)
  calc
    _ = ∑ i ∈ B.select F, r.weight κ b s t u * f i := by
      change r.weight κ b s t u * (∑ i ∈ B.select F, f i) = _
      exact Finset.mul_sum ..
    _ = ∑ i ∈ B.select F, if i ∈ B.select F then r.weight κ b s t u * f i else 0 := by
      exact Finset.sum_congr rfl fun i hi => (ite_eq_left hi).symm
    _ ≤ ∑' i : B.Ix, if i ∈ B.select F then r.weight κ b s t u * f i else 0 :=
      ENNReal.sum_le_tsum _
    _ = _ := ((pull u r).tsum_eq
      (fun i => if i ∈ B.select F then r.weight κ b s t u * f i else 0)).symm

end TiltedIsing.Impl.RG.Packet3
