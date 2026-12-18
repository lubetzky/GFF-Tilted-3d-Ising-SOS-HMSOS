-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningChild
public import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Counted native channels at fixed physical source positions -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The absolute native Wick row for a complete color datum and one
labelled allocation. Every source position stays fixed while the
internal and retained field positions are summed. -/
@[expose] noncomputable def runningSourceAllocationRow (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (κ : ℝ) {r m : ℕ} (D : JetKernelOneStepColorDatum (r + 1))
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
    (z : Fin (D.pairs + D.pairs + D.external) → JetLeg × (ℤ × ℤ)) : ℝ := by
  classical
  exact
    let s := infraredScale T.native.shell j
    let C := jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value
      (fun k => z (Fin.castAdd D.external k))
    let ext := fun k => z (sourceRetainedBlock D.pairs D.external k)
    let K (i : Fin (r + 1)) (α : Fin (D.family.words i).length → JetLeg)
        (x : Fin (D.family.words i).length → ℤ × ℤ) :=
      if D.mask i α then
        coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A _ α x)
          (fun k => e (labels i k).val)
      else 0
    (s ^ 2) ^ r * sourceRGFixedMarkOutgoingWeight κ s (fun k => (ext k).2) e *
      (‖jetKernelOneStepDatumNormalization D.family *
        ((s : ℂ) ^ jetWordOrder (fun k => (ext k).1) *
          (jetKernelOneStepInputProduct D.family K z *
            renormalizedVertexBBFChannel D.family C h.1.val h.2.val))‖ /
        (D.external.factorial : ℝ))

/-- Sum the compatible Wick histories without expanding the signed
residual determinant. The number of pinned children is the number of
occupied source owners minus one (Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem runningSourceAllocation_histories_le_of_fixedRows
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {r m : ℕ} (D : JetKernelOneStepColorDatum (r + 1))
    (owner : Fin m → Fin (r + 1)) (rootMark : Fin m) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    U.FiniteAt κ ρ s →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    let child (i : Fin (r + 1)) :=
      T.runningSourceFixedRow j κ (jetKernelOneStepWordColorMask (D.color i)) (fun k => e (labels i k).val)
    (∀ i, 0 < count i → Summable (child i)) →
    let marked := Finset.univ.image owner
    let row := T.runningSourceAllocationRow j κ D owner e count labels
    let mass (i : Fin (r + 1)) :=
      if count i = 0 then (U.maskedDegreeNorm κ s (D.degree i) (jetKernelOneStepWordColorMask (D.color i))).toReal
      else (∑' z, child i z) / ((D.degree i + 2).factorial : ℝ)
    (∀ h, Summable (row h)) ∧
      (∑ h, ∑' z, row h z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => D.degree i + 2 - D.retained i)) : ℝ) *
        ((Cgram * s) ^ (D.pairs - r) *
          ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card))) *
        ∏ i, mass i := by
  classical
  intro s U hU hA child hRows marked row mass
  let Hist := JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex
  let root := owner rootMark
  let pivot (i : Fin (r + 1)) : Fin (D.family.words i).length := ⟨0, by have := D.length i; omega⟩
  let pins := (Finset.univ : Finset {v : Fin (r + 1) // v ≠ root}).filter (fun i => i.val ∈ marked)
  have ho (i : Fin (r + 1)) : i ∈ marked ↔ ∃ k, owner k = i := by simp [marked]
  have hroot : root ∈ marked := (ho _).mpr ⟨rootMark, rfl⟩
  let mark (i : pins) : Fin m := ((ho i.val.val).mp (Finset.mem_filter.mp i.property).2).choose
  have hm (i : pins) : owner (mark i) = i.val.val :=
    ((ho i.val.val).mp (Finset.mem_filter.mp i.property).2).choose_spec
  have hpins : pins.card = marked.card - 1 := by
    have hmap : pins.map ⟨Subtype.val, Subtype.val_injective⟩ = marked.erase root := by
      ext i
      simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.property, (Finset.mem_filter.mp hv).2⟩
      · intro hi
        exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
    rw [← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := pins),
      hmap, Finset.card_erase_of_mem hroot]
  have hrest : Fintype.card {v : {v : Fin (r + 1) // v ≠ root} // v ∉ pins} =
      r + 1 - marked.card := by
    have hc : Fintype.card {v : Fin (r + 1) // v ≠ root} = r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hc, hpins]
    have := Finset.card_pos.mpr ⟨root, hroot⟩
    omega
  let K := (Cgram * s) ^ (D.pairs - r) *
    ((Cpoint * s ^ 3) ^ (marked.card - 1) * (Cint * s) ^ (r + 1 - marked.card)) * ∏ i, mass i
  have hrow (h : Hist) : Summable (row h) ∧ (∑' z, row h z) ≤ K := by
    have ht : h.1.val.toList.length = r := by
      have hc := wickSpanningTrees_card h.1.property
      rw [Fintype.card_fin] at hc
      rw [Finset.length_toList]
      omega
    have he := T.runningSourceInput_channel_le_of_pinnedMasses j σ hσ hMarked G hpoint
      (q := D.pairs) (n := D.external) D.family D.mask h root pivot owner e count labels rootMark rfl pins mark hm mass hA
    have hPinned (i : Fin (r + 1)) := T.runningSourceChild_pinnedMass_of_fixedRow σ hσ hMarked j
      G.kappa_nonneg hρ (D.degree i) (D.length i) (pivot i) (D.mask i)
      (fun k => e (labels i k).val) (fun E => hA E _)
    have hmask (i : Fin (r + 1)) : (fun α => D.mask i (α ∘ Fin.cast (D.length i))) =
        jetKernelOneStepWordColorMask (D.color i) :=
      funext fun α => propext (D.mask_original i α)
    have hcast (i : Fin (r + 1)) := T.runningSourceFixedRow_cast j κ (D.length i)
      (D.mask i) (fun k => e (labels i k).val)
    simp only [hmask] at hcast
    have hBound := he (fun i => by
      let eqv := Equiv.prodCongr
        (Equiv.refl {z : Fin (D.family.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0})
        (Equiv.arrowCongr (labels i).symm (Equiv.refl (ℤ × ℤ)))
      let eligible := {v : {z : Fin (D.family.words i).length → JetLeg × (ℤ × ℤ) //
          (z (pivot i)).2 = 0} × (Fin (count i) → ℤ × ℤ) |
        ∃ t : ℤ × ℤ, ∀ k, v.2 k = selectedPatchFourierCoord (e (labels i k).val).1 + t}
      let W := eligible.indicator (fun v =>
        T.runningSourceFixedRow j κ (D.mask i)
          (fun k => (selectedPatchFourierCoord (v.2 k), (e (labels i k).val).2)) v.1.val)
      have hP := hPinned i (fun hm => (hcast i).1.mpr (hRows i hm)) hU
      change Summable W ∧ _ at hP
      have hP' : Summable W ∧ (∑' v, W v) ≤ ((D.family.words i).length.factorial : ℝ) * mass i := by
        refine ⟨hP.1, hP.2.trans_eq ?_⟩
        simp only [hmask, (hcast i).2, D.length i, mass, child, U, s]
      have hequiv := (eqv.summable_iff.mpr hP'.1)
      have ht := (eqv.tsum_eq W).trans_le hP'.2
      let native (z : {z : Fin (D.family.words i).length → JetLeg × (ℤ × ℤ) //
          (z (pivot i)).2 = 0} × ({k : Fin m // owner k = i} → ℤ × ℤ)) :=
        let α := fun k => (z.1.val k).1
        let x := fun k => (z.1.val k).2
        let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
          Set.range (fun k => rgIntegerDisplacement (z.2 k))
        if ∃ t : ℤ × ℤ, ∀ k : {k : Fin m // owner k = i},
            selectedPatchFourierCoord (selectedPatchFourierCoord (z.2 k)) =
              selectedPatchFourierCoord (e k.val).1 + t then
          ‖(s : ℂ) ^ jetWordOrder α *
            (if D.mask i α then coefficientRgSourceTupleReadout
              (fun E A => T.runningSourceInput j E A _ α x)
              (fun k => (selectedPatchFourierCoord (z.2 (labels i k)), (e (labels i k).val).2))
            else 0)‖ * Real.exp (κ * Real.sqrt (s * Metric.diam X))
        else 0
      have hEq : native = W ∘ eqv := by
        funext z
        have hsecond (k : Fin (count i)) : (eqv z).2 k = z.2 (labels i k) := by
          change z.2 ((labels i).symm.symm k) = _
          rw [Equiv.symm_symm]
        have helig : eqv z ∈ eligible ↔
            ∃ t : ℤ × ℤ, ∀ k : {k : Fin m // owner k = i},
              z.2 k = selectedPatchFourierCoord (e k.val).1 + t := by
          change (∃ t, ∀ k, (eqv z).2 k = _) ↔ _
          simp only [hsecond]
          constructor
          · rintro ⟨t, ht⟩
            refine ⟨t, fun k => ?_⟩
            obtain ⟨l, rfl⟩ := (labels i).surjective k
            exact ht l
          · rintro ⟨t, ht⟩
            exact ⟨t, fun k => ht (labels i k)⟩
        have hRange : Set.range (fun k => rgIntegerDisplacement (z.2 (labels i k))) =
            Set.range (fun k => rgIntegerDisplacement (z.2 k)) :=
          (labels i).surjective.range_comp (fun k => rgIntegerDisplacement (z.2 k))
        have hcoord (u : ℤ × ℤ) :
            selectedPatchFourierCoord (selectedPatchFourierCoord u) = u := by
          ext <;> simp [selectedPatchFourierCoord]
        have hfirst : (eqv z).1 = z.1 := rfl
        simp only [native, Function.comp_apply, W, Set.indicator_apply, helig, hfirst,
          runningSourceFixedRow, sourceRGFixedMarkOutgoingWeight, hcoord, hsecond, hRange]
        have hs : 0 < s := G.scale_pos
        split_ifs <;> simp only [mul_zero, norm_zero, zero_mul, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, s]; ring
      change Summable native ∧ (∑' z, native z) ≤ _
      rw [hEq]
      exact ⟨hequiv, ht⟩)
    change Summable (row h) ∧ (∑' z, row h z) ≤
      (Cgram * s) ^ (D.pairs - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {v : {v : Fin (r + 1) // v ≠ root} // v ∉ pins}, Cint * s) *
        ∏ i, mass i at hBound
    simpa only [ht, K, Finset.prod_const, Finset.card_univ, hpins, hrest] using hBound
  have hmass (i : Fin (r + 1)) : 0 ≤ mass i := by
    dsimp only [mass]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact div_nonneg (tsum_nonneg fun z => T.runningSourceFixedRow_nonneg j κ _ _ z)
        (by positivity)
  have hK : 0 ≤ K := by
    have := G.scale_pos
    have := G.gram_pos
    have := G.line_pos
    dsimp only [K]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hmass i)
  refine ⟨fun h => (hrow h).1, ?_⟩
  refine (Finset.sum_le_sum fun h _ => (hrow h).2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCount := jetKernelOneStep_wick_histories_card_le D.family.blackVertex D.family.whiteVertex
  have he : (fun v => Nat.card {k : Fin D.pairs ⊕ Fin D.pairs //
      Sum.elim D.family.blackVertex D.family.whiteVertex k = v}) =
      (fun i => D.degree i + 2 - D.retained i) := funext D.capacity
  have hTree := congrArg (fun c : Fin (r + 1) → ℕ =>
    Nat.card (JetKernelOneStepAssignedWickTrees c)) he
  have hCard : Fintype.card Hist ≤
      Nat.card (JetKernelOneStepAssignedWickTrees (fun i => D.degree i + 2 - D.retained i)) :=
    (Nat.card_eq_fintype_card (α := Hist)).symm.trans_le (hCount.trans_eq hTree)
  have hCount' : (Fintype.card Hist : ℝ) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => D.degree i + 2 - D.retained i)) : ℝ) := by
    exact_mod_cast hCard
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hCount' hK

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

