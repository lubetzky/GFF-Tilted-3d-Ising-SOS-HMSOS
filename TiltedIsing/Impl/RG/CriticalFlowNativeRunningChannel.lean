-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPinned
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningWickMass
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel
import Mathlib.Tactic

/-! # The native spatial bound at one allocated Wick channel -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Lozenge
open scoped NNReal ENNReal

/-- After anchoring the allocated children, a native sourced channel uses
one pointwise line bound for every extra pinned child. This preserves the
joint diameter of the outgoing fields and all marks, and cancels the
fermion factorials before summing channels (Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem runningSourceInput_channel_le_of_pinnedMasses
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ Cint Cgram Cpoint : ℝ}
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val) (N : Fin (r + 1) → ℝ) :
    let s := infraredScale T.native.shell j
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      if mask i α then
        coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A _ α x)
          (v ∘ labels i)
      else 0
    let eligible (i : Fin (r + 1)) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      ∃ t : ℤ × ℤ, ∀ k, selectedPatchFourierCoord (v k).1 =
        selectedPatchFourierCoord (e k.val).1 + t
    let P (i : Fin (r + 1)) :=
      {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
    let Z (i : Fin (r + 1)) := {k : Fin m // owner k = i} → ℤ × ℤ
    let W (i : Fin (r + 1)) (z : P i × Z i) :=
      let α := fun k => (z.1.val k).1
      let x := fun k => (z.1.val k).2
      let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
        Set.range (fun k => rgIntegerDisplacement (z.2 k))
      let v (k : {k : Fin m // owner k = i}) :=
        (selectedPatchFourierCoord (z.2 k), (e k.val).2)
      if eligible i v then
        ‖(s : ℂ) ^ jetWordOrder α * K i α x v‖ * Real.exp (κ * Real.sqrt (s * Metric.diam X))
      else 0
    (∀ (E : Finset CoefficientRgEdge) n α x,
      AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    (∀ i, Summable (W i) ∧ ∑' z, W i z ≤ ((a.words i).length.factorial : ℝ) * N i) →
    let points (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Set.range (fun k => rgIntegerDisplacement (z (sourceRetainedBlock q n k)).2) ∪
        Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1))
    let weight (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Real.exp (κ * Real.sqrt (s * Metric.diam (points z)))
    let row (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing T.native T.shells j).value
        (fun k => z (Fin.castAdd n k))
      let out := jetWordOrder (fun k => (z (sourceRetainedBlock q n k)).1)
      (s ^ 2) ^ r * weight z * (‖jetKernelOneStepDatumNormalization a *
        ((s : ℂ) ^ out *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun k => e k.val)) z *
            renormalizedVertexBBFChannel a C h.1.val h.2.val))‖ / (n.factorial : ℝ))
    Summable row ∧ (∑' z, row z) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) * ∏ i, N i := by
  intro s K eligible P Z W hAnalytic hChild points weight row
  let KR (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
    if eligible i v then (s : ℂ) ^ jetWordOrder α * K i α x v else 0
  have hFourier (u τ : ℤ × ℤ) :
      selectedPatchFourierCoord (u + selectedPatchFourierCoord τ) = selectedPatchFourierCoord u + τ := by
    ext <;> simp [selectedPatchFourierCoord, Prod.fst_add, Prod.snd_add, add_comm]
  have hEligible (i) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) (t : ℤ × ℤ) :
      eligible i (fun k => ((v k).1 + selectedPatchFourierCoord t, (v k).2)) ↔ eligible i v := by
    dsimp only [eligible, Prod.fst]
    simp only [hFourier]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u - t, fun k => ?_⟩
      have hk := congrArg (· - t) (hu k)
      simpa only [add_sub_cancel_right, add_sub_assoc] using hk
    · rintro ⟨u, hu⟩
      exact ⟨u + t, fun k => by rw [hu k, add_assoc]⟩
  have hKR (i) (α) (x) (v) (t : ℤ × ℤ) :
      ‖KR i α (fun k => x k + t)
        (fun k => ((v k).1 + selectedPatchFourierCoord t, (v k).2))‖ = ‖KR i α x v‖ := by
    have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
      ext <;> simp [selectedPatchFourierCoord]
    simp only [KR, hEligible, K]
    by_cases hE : eligible i v
    · by_cases hM : mask i α
      · simp only [hE, hM, ite_true, norm_mul]
        apply congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·)
        simpa only [ht, Function.comp_def, movingSourceEdgeShift_apply] using
          T.runningSourceTuple_norm_translate_of_markedNorm σ hσ hMarked j α x
            (v ∘ labels i) (selectedPatchFourierCoord t) (fun E => hAnalytic E _ α x)
      · simp only [hE, hM, ite_true, ite_false]
    · simp only [hE, ite_false]
  have hFull (i) : eligible i (fun k => e k.val) := ⟨0, by simp⟩
  have hWeighted (i) (α) (x) :
      KR i α x (fun k => e k.val) = (s : ℂ) ^ jetWordOrder α * K i α x (fun k => e k.val) := by
    simp only [KR, ite_eq_left (hFull i)]
  have hW (i) : W i = fun y =>
      let X := Set.range (fun k => rgIntegerDisplacement (y.1.val k).2) ∪
        Set.range (fun k => rgIntegerDisplacement (y.2 k))
      ‖KR i (fun k => (y.1.val k).1) (fun k => (y.1.val k).2)
        (fun k => (selectedPatchFourierCoord (y.2 k), (e k.val).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X)) := by
    funext y
    dsimp only [W, KR]
    split_ifs <;> simp
  obtain ⟨hSum, hBound⟩ := jetKernelOneStep_sourceAllocation_sum_le_of_childMasses_and_outputWeight
    (SourceMergerRowBounds.ofRescaled G hpoint) a h root pivot owner e rootMark hr pins mark hm
    KR hKR weight (fun _ => Real.exp_nonneg _) (fun z X hX hfld hsrc => by
      have hsub : points z ⊆ ⋃ i, X i := by
        rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
        · exact Set.mem_iUnion.mpr ⟨_, hfld _⟩
        · exact hsrc k
      have hdiam := Metric.diam_mono hsub (Set.finite_iUnion hX).isBounded
      have hω : weight z ≤ Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hdiam G.scale_pos.le)) G.kappa_nonneg)
      exact hω.trans (jetKernelOneStep_childUnionWeight_le_of_childMarks a h root
        (fun k => (z k).2) X hfld κ s G.kappa_nonneg G.scale_pos.le))
    (fun i => ((a.words i).length.factorial : ℝ) * N i) (fun i => by
      have hi := hChild i
      rw [hW i] at hi
      exact hi)
  let dNorm := ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ)
  have eqRow (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      row z = dNorm * ((s ^ 2) ^ r * weight z *
        ‖jetKernelOneStepInputProduct a (fun i α x => KR i α x (fun k => e k.val)) z *
          renormalizedVertexBBFChannel a
            (jetKernelOneStepCovariance (sourceRGRescaledPairing (sourceRGPairing T.native T.shells j) s).value
              (fun k => z (Fin.castAdd n k))) h.1.val h.2.val‖) := by
    have he := sourceRGFieldChannel_norm_eq_rescaled (sourceRGPairing T.native T.shells j) G.scale_pos a h z
      (fun i α x => K i α x (fun k => e k.val))
    dsimp only at he
    dsimp only [row, dNorm]
    simp only [hWeighted]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos, he]
    ring
  rw [show row = _ from funext eqRow]
  refine ⟨hSum.mul_left dNorm, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hBound (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
  let fact : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hF : fact ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hd : dNorm = fact⁻¹ := by
    simpa only [dNorm, fact, mul_one, norm_one, one_div] using jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  have hProd : (∏ i, ((a.words i).length.factorial : ℝ) * N i) = fact * ∏ i, N i :=
    Finset.prod_mul_distrib
  rw [hProd]
  let A := (Cgram * s) ^ (q - h.1.val.toList.length) *
    ((∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)
  change dNorm * (A * (fact * ∏ i, N i)) = A * ∏ i, N i
  rw [hd]
  calc
    _ = (fact⁻¹ * fact) * (A * ∏ i, N i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hF, one_mul]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

