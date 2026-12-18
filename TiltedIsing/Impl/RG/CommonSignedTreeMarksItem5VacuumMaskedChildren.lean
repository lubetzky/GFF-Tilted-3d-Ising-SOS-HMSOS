-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumSourceActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAddressActivity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineAbsoluteRow
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainChildMass

/-! # Masked field slices for counting shell-zero vacuum colours -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The ordinary child uses one field pin. The mask stays in the total so
the colour sum can use the partition of complete field labels. -/
theorem item5_vacuumOrdinaryMaskedEnvelope_of_joinedNorm
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {κ b s : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hfin : wickJoinedNormAt K κ b s < ⊤)
    (n : ℕ) (pivot : Fin (n + 2)) (mask : (Fin (n + 2) → JetLeg) → Prop) :
    ∃ A : {z : Fin (n + 2) → JetLeg × Pt // (z pivot).2 = 0} → ℝ,
      (∀ z, 0 ≤ A z) ∧ Summable A ∧
      (∀ t z, ‖(s : ℂ) ^ jetWordOrder (Prod.fst ∘ z.val) *
        (if mask (Prod.fst ∘ z.val) then
          K.value (n + 2) (Prod.fst ∘ z.val) (fun i => (z.val i).2 + t) else 0)‖ ≤ A z) ∧
      (∑' z, A z) = ∑ l, if mask l then wickChildLabelBudget K κ s l else 0 := by
  let Z := {z : Fin (n + 2) → JetLeg × Pt // (z pivot).2 = 0}
  let L := Fin (n + 2) → JetLeg
  let A (l : L) (z : Z) :=
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z.val))) *
      ‖if mask (Prod.fst ∘ z.val) ∧ Prod.fst ∘ z.val = l then
        (K.rescaleJets s).value (n + 2) (Prod.fst ∘ z.val) (Prod.snd ∘ z.val) else 0‖
  have hA (l : L) : Summable (A l) ∧
      (∑' z, A l z) = if mask l then wickChildLabelBudget K κ s l else 0 :=
    pinnedOrdinaryChild K κ b s hb hs hfin (by omega) pivot mask l
  refine ⟨fun z => ∑ l, A l z, fun z => Finset.sum_nonneg (fun _ _ => by unfold A; positivity),
    summable_sum (fun l _ => (hA l).1), ?_, ?_⟩
  · intro t z
    let l : L := Prod.fst ∘ z.val
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun l => A l z) (fun _ _ => by unfold A; positivity) (Finset.mem_univ l))
    have he : 1 ≤ Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z.val))) :=
      Real.one_le_exp (mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)))
    by_cases hm : mask l
    · simp only [A, show Prod.fst ∘ z.val = l from rfl, hm, true_and, ite_true]
      have ht := (K.rescaleJets s).norm_translate (n + 2) l (Prod.snd ∘ z.val) t
      change ‖(K.rescaleJets s).value (n + 2) l (fun i => (Prod.snd ∘ z.val) i + t)‖ ≤ _
      rw [ht]
      exact le_mul_of_one_le_left (norm_nonneg _) he
    · have hm' : ¬ mask (Prod.fst ∘ z.val) := hm
      simp [A, hm']
  · rw [Summable.tsum_finsetSum (fun l _ => (hA l).1)]
    exact Finset.sum_congr rfl (fun l _ => (hA l).2)

/-- The sourced child may use its actual absolute masked sum as the
budget of its field-pinned envelope. Fixing the field translation
selects one term of the translation sum at each relative placement. -/
theorem item5_vacuumSourceMaskedEnvelope_of_finite
    (U : SourceWord → Raw) (s : ℝ) (hs : 0 < s) (e : SourceWord)
    (n : ℕ) (pivot : Fin n) (mask : (Fin n → JetLeg) → Prop)
    (hfin : (∑ l, item5VacuumSourceLabelSlice U s e n l) < ⊤) :
    ∃ A : {z : Fin n → JetLeg × Pt // (z pivot).2 = 0} → ℝ,
      (∀ z, 0 ≤ A z) ∧ Summable A ∧
      (∀ t z, ‖(s : ℂ) ^ jetWordOrder (Prod.fst ∘ z.val) *
        (if mask (Prod.fst ∘ z.val) then
          U e n (Prod.fst ∘ z.val) (fun i => (z.val i).2 + t) else 0)‖ ≤ A z) ∧
      (∑' z, A z) = (∑ l, if mask l then item5VacuumSourceLabelSlice U s e n l else 0).toReal := by
  let P := {z : Fin n → JetLeg × Pt // (z pivot).2 = 0}
  let E := (Equiv.prodComm P Pt).trans (absolutePlacementEquiv pivot)
  let f (z : Fin n → JetLeg × Pt) :=
    ‖(s : ℂ) ^ jetWordOrder (Prod.fst ∘ z) *
      (if mask (Prod.fst ∘ z) then U e n (Prod.fst ∘ z) (Prod.snd ∘ z) else 0)‖
  obtain ⟨hf, hsum⟩ := item5_vacuumSourceMaskedSlice_sum U s hs e n mask hfin
  change Summable f at hf
  change (∑' z, f z) = _ at hsum
  have hE : Summable (f ∘ E) := E.summable_iff.mpr hf
  refine ⟨fun z => ∑' t, f (E (z, t)),
    fun z => tsum_nonneg (fun _ => norm_nonneg _), hE.prod, ?_, ?_⟩
  · intro t z
    exact (hE.prod_factor z).le_tsum t (fun _ _ => norm_nonneg _)
  · exact hE.tsum_prod.symm.trans ((E.tsum_eq f).trans hsum)

/-- Finiteness in the endpoint norm supplies every complete positive
label slice needed by the vacuum integration, even before the mask. -/
theorem item5_vacuumSourceLabelSlices_lt_top_of_endpointMass
    (U : SourceWord → Raw) {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) (n : ℕ)
    {κ b s ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hρ : 0 < ρ)
    {C : ENNReal} (hC : C < ⊤) (hMass : item5EndpointMass U κ b s ρ ≤ C) :
    (∑ l, item5VacuumSourceLabelSlice U s (List.ofFn e) (n + 2) l) < ⊤ := by
  have hρm : 0 < ENNReal.ofReal (ρ ^ (m + 1)) := ENNReal.ofReal_pos.mpr (pow_pos hρ _)
  have htotal := item5_vacuumSourceLabelActivity_le_of_endpointMass U e hκ hb hs hρ hMass
  have hterm := (ENNReal.le_tsum (f := fun k : ℕ =>
    ENNReal.ofReal (sineBranchDegreeWeight b s (k + 2) * s ^ (m + 1)) *
      ∑ l, item5VacuumSourceLabelSlice U s (List.ofFn e) (k + 2) l) n).trans htotal
  have hd : 0 < ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2) * s ^ (m + 1)) := by
    apply ENNReal.ofReal_pos.mpr
    unfold sineBranchDegreeWeight
    positivity
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.mul_top hd.ne'] at hterm
  exact (not_le_of_gt (ENNReal.div_lt_top hC.ne hρm.ne')) hterm

end TiltedIsing.Impl.RG.Packet3
