-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitEnvelopeSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickEnvelopeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressExhaustion

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # A single translation-uniform majorant on the common exhaustion -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The uniform cap on nested positive cutoff rows gives one envelope
for every cutoff and anchor. The merge synchronizes the cutoffs of the
finitely many terms under each partial sum. -/
theorem Env.iSup_cutoff {P I : Type*} (row : Item5Cutoff → P → I → ENNReal)
    {cap : ENNReal}
    (hmono : ∀ {F G : Item5Cutoff}, F.Included G → ∀ u i, row F u i ≤ row G u i)
    (henv : ∀ F, Env (row F) cap) :
    Env (fun u i => ⨆ F, row F u i) cap := by
  let A (i : I) (F : Item5Cutoff) := ⨆ u, row F u i
  have hA {F G : Item5Cutoff} (h : F.Included G) (i : I) : A i F ≤ A i G :=
    iSup_mono fun u => hmono h u i
  have hsum (F : Item5Cutoff) : (∑' i, A i F) ≤ cap := by
    obtain ⟨B, hB, hcap⟩ := henv F
    exact (ENNReal.tsum_le_tsum fun i => iSup_le fun u => hB u i).trans hcap
  refine ⟨fun i => ⨆ F, A i F, fun u i => iSup_mono fun F => le_iSup (fun u => row F u i) u, ?_⟩
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  rw [ENNReal.finsetSum_iSup (f := A) (fun F G =>
    ⟨F.merge G, fun i => ⟨hA (F.included_merge_left G) i, hA (F.included_merge_right G) i⟩⟩)]
  exact iSup_le (fun F => (ENNReal.sum_le_tsum S).trans (hsum F))

/-- A finite envelope cap gives a real summable bound for any moving
signed rows that it dominates. The bound is shared by every cutoff
and absolute translation. -/
theorem Env.summable_norm_majorant_of_cutoffs {P I : Type*}
    (f : Item5Cutoff → P → I → ℂ) (row : Item5Cutoff → P → I → ENNReal)
    {cap : ENNReal} (hcap : cap < ⊤)
    (hmono : ∀ {F G : Item5Cutoff}, F.Included G → ∀ u i, row F u i ≤ row G u i)
    (henv : ∀ F, Env (row F) cap)
    (hdom : ∀ F u i, ‖f F u i‖ₑ ≤ row F u i) :
    ∃ B : I → ℝ, Summable B ∧ (∀ i, 0 ≤ B i) ∧ (∀ F u i, ‖f F u i‖ ≤ B i) := by
  obtain ⟨A, hA, hsum⟩ := Env.iSup_cutoff row hmono henv
  have hfin (i : I) : A i ≠ ⊤ := ((ENNReal.le_tsum i).trans_lt (hsum.trans_lt hcap)).ne
  refine ⟨fun i => (A i).toReal, ENNReal.summable_toReal (hsum.trans_lt hcap).ne,
    fun _ => ENNReal.toReal_nonneg, fun F u i => ?_⟩
  have h : ‖f F u i‖ₑ ≤ A i :=
    (hdom F u i).trans ((le_iSup (fun F => row F u i) F).trans (hA u i))
  simpa only [toReal_enorm] using ENNReal.toReal_mono (hfin i) h

/-- Apply the same construction to the actual sources, field offsets
and recursive occurrences. Each term uses its original cutoff selection,
its fixed segment weights and its complete signed coefficient. -/
theorem item5_relativeOccurrence_env_exhaustion {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (hA : ∀ r, (A r).Nested) {cap : ENNReal}
    (henv : ∀ F, Env (item5RelativeOccurrenceRow A pull F w κ b s t) cap) :
    Env (fun u i => ⨆ F, item5RelativeOccurrenceRow A pull F w κ b s t u i) cap := by
  classical
  refine Env.iSup_cutoff (fun F => item5RelativeOccurrenceRow A pull F w κ b s t) ?_ henv
  intro F G hFG u a
  simp only [item5RelativeOccurrenceRow]
  split
  · rename_i hselected
    rw [ite_eq_left (hA (a.1.atAnchor u) F G hFG hselected)]
  · exact bot_le

/-- The complete selected signed coefficient at a relative query has
a single weighted positive bound through the moving cutoffs. The
triangle inequality is applied to the already evaluated coefficients. -/
theorem item5_relativeSigned_env_exhaustion_of_occurrences {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (hA : ∀ r, (A r).Nested)
    (hw : ∀ tags lines edges, 1 ≤ w tags lines edges) {cap : ENNReal}
    (henv : ∀ F, Env (item5RelativeOccurrenceRow A (T m) F w κ b s t) cap) :
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      ⨆ F : Item5Cutoff, r.weight κ b s t u * ‖((A (r.atAnchor u)).restrict F).value‖ₑ) cap := by
  let row (F : Item5Cutoff) (u : Pt) (r : Item5RelativeSourceSlot m) :=
    r.weight κ b s t u * (A (r.atAnchor u)).cutoffMass F w
  have hmono {F G : Item5Cutoff} (h : F.Included G) (u : Pt) (r : Item5RelativeSourceSlot m) :
      row F u r ≤ row G u r := by
    apply mul_le_mul_right
    exact Finset.sum_le_sum_of_subset_of_nonneg (hA (r.atAnchor u) F G h) fun _ _ _ => bot_le
  refine (Env.iSup_cutoff row hmono
    (fun F => item5RelativeCutoffMass_env_of_occurrences A T F w κ b s t (henv F))).of_le
    (fun u r => iSup_mono fun F => ?_) le_rfl
  apply mul_le_mul_right
  let C := A (r.atAnchor u)
  change ‖∑ i ∈ C.select F, C.coefficient i‖ₑ ≤ C.cutoffMass F w
  apply (enorm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (mul_one ‖C.coefficient i‖ₑ).symm.trans_le (mul_le_mul_right (hw _ _ _) _)

/-- On the actual moving prefix, finite occurrence envelopes at one
uniform cap control the complete weighted remainder coefficients at
all cutoffs and anchors. The sampler validity is used in the signed
identification of the recursive addresses. -/
theorem Item5PrimitivePrefix.relativeRemainder_env_exhaustion_of_occurrences {D : KernelChart}
    (B : Item5PrimitivePrefix D) (j m : ℕ)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (T : Item5RelativeOccurrenceTransport (B.addressRemainder j))
    (κ b s t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {cap : ENNReal}
    (henv : ∀ F, Env (item5RelativeOccurrenceRow (B.addressRemainder j) (T m) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t) cap) :
    Env (fun u (r : Item5RelativeSourceSlot m) => ⨆ F : Item5Cutoff,
      r.weight κ b s t u * ‖(r.atAnchor u).read (B.centeredPrefix F.1 j)‖ₑ) cap := by
  let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  have hw (tags lines edges) : 1 ≤ w tags lines edges := by
    simp only [w, Item5AddressFamily.allSegmentsWeight, ite_eq_left trivial]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hτ
      (add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))))
  refine (item5_relativeSigned_env_exhaustion_of_occurrences (B.addressRemainder j) T w κ b s t
    (B.nested_addressRemainder j) hw henv).of_le (fun u r => iSup_mono fun F => ?_) le_rfl
  rw [B.restrict_addressRemainder hValid, B.value_expandRemainder F.1 hValid]

/-- The original unary or branch selection, each exterior probe and
all of its recursive child requests survive common-cutoff enlargement. -/
theorem Item5PrimitivePrefix.nested_sourceWickAddresses {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool) (r : Item5RemainderSlot) :
    (X.sourceWickAddresses Y j unary r).Nested := by
  classical
  unfold Item5PrimitivePrefix.sourceWickAddresses
  refine Item5AddressFamily.nested_bind _ _ (fun _ _ _ => Finset.Subset.rfl) fun π => ?_
  let p := r.exteriorProbe D π
  apply Item5AddressFamily.Nested.scale
  refine Item5AddressFamily.nested_bind _ _ (fun _ _ h => ?_) fun i => ?_
  · exact Finset.filter_subset_filter _ (Item5FieldRootAddress.window_subset (h.1 j) D j p.slot.positions)
  · exact i.2.nested_addressChildren (D := D) _ _ _ _ _ _ _ _ _
      (X.nested_addressRemainder j) (Y.nested_addressRemainder j) (X.nested_addressRemainderChange Y j)

end TiltedIsing.Impl.RG.Packet3
