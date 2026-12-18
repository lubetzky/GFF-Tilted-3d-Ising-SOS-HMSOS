-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialMass
import Mathlib.Tactic

/-! # A fixed mixed allocation in the first signed vacuum contraction -/

public section

namespace TiltedIsing.Impl.RG

open Classical Topology Lozenge
open scoped ENNReal NNReal

/-- The first infrared vacuum channel with ordinary and marked children.
The ordinary child is evaluated on the sampled input, and the marked
child on the moving first integration. The same signed channel is bounded
after jet rescaling. Its field normalization cancels the product of the
child word factorials (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem movingFirstStepMixedSourceChannel_sum_le_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    {r q m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (degree : Fin (r + 1) → ℕ) (length : ∀ i, (a.words i).length = degree i + 2)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i})
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val) :
    let s := infraredScale D.shell 0
    let w := movingFirstStepBulkKernel Q Kf L₀ M sites y
    let U := sourceRGSampledSourceFreeInput D shells H V 0
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {j : Fin m // owner j = i} → CoefficientRgEdge) :=
      sourceRGMixedInitialChild w U (mask i) α x (v ∘ labels i)
    let row (z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D shells 0).value
        (fun i => z (Fin.castAdd 0 i))
      (s ^ 2) ^ r * Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepDatumNormalization a *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun j => e j.val)) z *
            renormalizedVertexBBFChannel a C h.1.val h.2.val)‖
    let f (i : Fin (r + 1)) := (a.words i).length
    let N (i : Fin (r + 1)) :=
      if count i = 0 then
        (U.maskedDegreeNorm κ s (degree i) (fun α => mask i (fun j => α (Fin.cast (length i) j)))).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (f i) (count i) / (f i).factorial
    Summable row ∧ (∑' z, row z) ≤
      ((Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)) * ∏ i, N i := by
  intro s w U K row f N
  let g := sourceRGPairing D shells 0
  let KR (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) (v : {j : Fin m // owner j = i} → CoefficientRgEdge) :=
    (s : ℂ) ^ jetWordOrder α * K i α x v
  let pivot (i : Fin (r + 1)) : Fin (a.words i).length := ⟨0, by have := length i; omega⟩
  have hKR (i) (α) (x) (v) (t : ℤ × ℤ) :
      ‖KR i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖KR i α x v‖ := by
    dsimp only [KR, K, sourceRGMixedInitialChild]
    simp only [norm_mul]
    apply congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·)
    split_ifs with hmask hempty
    · rw [U.translate]
      simp only [norm_mul, renormalizedLatticeCharacter_norm, mul_one]
    · have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
        ext <;> simp [selectedPatchFourierCoord]
      simpa only [ht, Function.comp_def, w] using
        norm_movingFirstStepSourceTupleReadout_translate Q Kf L₀ M sites y a₀ c ρm hρm
          (hMarked.trans_lt hB) D.shell.p (a.words i).length α x (v ∘ labels i)
          (selectedPatchFourierCoord t)
    · rfl
  let budget (i : Fin (r + 1)) := (f i).factorial * N i
  have hChild (i : Fin (r + 1)) :
      let P := {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
      let O := {j : Fin m // owner j = i} → ℤ × ℤ
      let W (z : P × O) :=
        let X := Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
          Set.range (fun j => rgIntegerDisplacement (z.2 j))
        ‖KR i (fun j => (z.1.val j).1) (fun j => (z.1.val j).2)
          (fun j => (selectedPatchFourierCoord (z.2 j), (e j.val).2))‖ *
            Real.exp (κ * Real.sqrt (s * Metric.diam X))
      Summable W ∧ (∑' z, W z) ≤ budget i := by
    intro P O W
    let O₀ := Fin (count i) → ℤ × ℤ
    let E : (P × O) ≃ (P × O₀) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (labels i).symm (Equiv.refl _))
    let W₀ (z : P × O₀) :=
      let X := Set.range (fun j => rgIntegerDisplacement (z.1.val j).2) ∪
        Set.range (fun j => rgIntegerDisplacement (z.2 j))
      ‖(s : ℂ) ^ jetWordOrder (fun j => (z.1.val j).1) *
        sourceRGMixedInitialChild w U (mask i) (fun j => (z.1.val j).1)
          (fun j => (z.1.val j).2)
          (fun j => (selectedPatchFourierCoord (z.2 j), (e ((labels i j).val)).2))‖ *
            Real.exp (κ * Real.sqrt (s * Metric.diam X))
    have hEq (z : P × O) : W z = W₀ (E z) := by
      have hRange : Set.range (fun j => rgIntegerDisplacement ((E z).2 j)) =
          Set.range (fun j => rgIntegerDisplacement (z.2 j)) := by
        change Set.range ((fun j => rgIntegerDisplacement (z.2 j)) ∘ (labels i).symm.symm) = _
        rw [Equiv.symm_symm]
        exact (labels i).surjective.range_comp _
      have hFirst : (E z).1 = z.1 := rfl
      have hSecond (j : Fin (count i)) : (E z).2 j = z.2 (labels i j) := by
        change z.2 ((labels i).symm.symm j) = _
        rw [Equiv.symm_symm]
      dsimp only [W, W₀, KR, K, Function.comp_def]
      rw [hRange, hFirst]
      simp only [hSecond]
    have hM := sourceRGMixedInitialChild_mass_le_of_budgets
      (fun j => (e ((labels i j).val)).2) D shells H V w a₀ c ρm hρm B hB hMarked
      G.kappa_nonneg hρ hScale hU hs₁
      (a.words i).length (degree i) (length i) (mask i)
    change Summable W₀ ∧ (∑' z, W₀ z) ≤ _ at hM
    have hBudget : (∑' z, W₀ z) ≤ budget i := by
      refine hM.2.trans_eq ?_
      dsimp only [budget, N]
      split_ifs
      · rfl
      · have hn : ((f i).factorial : ℝ) ≠ 0 := by positivity
        field_simp
        rfl
    change Summable W ∧ (∑' z, W z) ≤ budget i
    rw [show W = W₀ ∘ E from funext hEq]
    exact ⟨E.summable_iff.mpr hM.1, (E.tsum_eq W₀).trans_le hBudget⟩
  obtain ⟨hSum, hBound⟩ := jetKernelOneStep_sourceAllocation_sum_le_of_childMasses
    (SourceMergerRowBounds.ofRescaled G hpoint) a h root pivot owner e rootMark hr pins mark hm
    KR hKR budget hChild
  let d := ‖jetKernelOneStepDatumNormalization a‖
  have hd : d = 1 / ∏ i, ((f i).factorial : ℝ) := by
    simpa only [d, f, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, norm_one] using
      jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  have he (z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ)) :
      row z = d * ((s ^ 2) ^ r *
        Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepInputProduct a (fun i α x => KR i α x (fun j => e j.val)) z *
          renormalizedVertexBBFChannel a
            (jetKernelOneStepCovariance (sourceRGRescaledPairing g s).value
              (fun i => z (Fin.castAdd 0 i))) h.1.val h.2.val‖) := by
    have hRescale := sourceRGVacuumChannel_norm_eq_rescaled g G.scale_pos a h z
      (fun i α x => K i α x (fun j => e j.val))
    dsimp only at hRescale
    dsimp only [row, d, KR]
    rw [norm_mul, hRescale]
    simp only [g]
    ring
  rw [show row = _ from funext he]
  refine ⟨hSum.mul_left d, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hBound (norm_nonneg _)).trans_eq ?_
  dsimp only [d] at hd
  rw [hd, show (∏ i, budget i) = (∏ i, ((f i).factorial : ℝ)) * ∏ i, N i from
    Finset.prod_mul_distrib]
  have hn : (∏ i, ((f i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  let P : ℝ := ∏ i, ((f i).factorial : ℝ)
  let A := (Cgram * s) ^ (q - h.1.val.toList.length) *
    ((∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)
  change (1 / P) * (A * (P * ∏ i, N i)) = A * ∏ i, N i
  calc
    _ = (P⁻¹ * P) * (A * ∏ i, N i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hn, one_mul]

/-- The pinned bound for a vacuum datum presented with a proved empty
external word. The internal carrier and its signed labels are unchanged. -/
theorem movingFirstStepVacuumChannel_sum_le_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    {r q m n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (degree : Fin (r + 1) → ℕ) (length : ∀ i, (a.words i).length = degree i + 2)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i})
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val) :
    let s := infraredScale D.shell 0
    let w := movingFirstStepBulkKernel Q Kf L₀ M sites y
    let U := sourceRGSampledSourceFreeInput D shells H V 0
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {j : Fin m // owner j = i} → CoefficientRgEdge) :=
      sourceRGMixedInitialChild w U (mask i) α x (v ∘ labels i)
    let row (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D shells 0).value z
      let X := jetKernelOneStepOccurrences z (fun i => (Fin.cast hn i).elim0)
        (fun i => (Fin.cast hn i).elim0)
      (s ^ 2) ^ r * Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepDatumNormalization a *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun j => e j.val)) X *
            renormalizedVertexBBFChannel a C h.1.val h.2.val)‖
    let f (i : Fin (r + 1)) := (a.words i).length
    let N (i : Fin (r + 1)) :=
      if count i = 0 then
        (U.maskedDegreeNorm κ s (degree i) (fun α => mask i (fun j => α (Fin.cast (length i) j)))).toReal
      else sourceRGInitialMarkedChildBudget c ρm B (f i) (count i) / (f i).factorial
    Summable row ∧ (∑' z, row z) ≤
      ((Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)) * ∏ i, N i := by
  subst n
  have hb := movingFirstStepMixedSourceChannel_sum_le_of_budgets Q Kf L₀ M sites y
    a₀ c ρm hρm B hB hMarked D shells H V hρ G hpoint hs₁ hScale hU a degree length mask h root owner e count labels rootMark hr pins mark hm
  dsimp only at hb ⊢
  have he (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepOccurrences z (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) = z := by
    simpa only [jetKernelOneStepOccurrences, Fin.cast_eq_self, Function.comp_def] using
      Fin.append_right_nil z (fun i : Fin 0 => (i.elim0, i.elim0)) rfl
  simp only [Fin.castAdd_zero, he, Fin.cast_eq_self] at hb ⊢
  exact hb

end TiltedIsing.Impl.RG

end
