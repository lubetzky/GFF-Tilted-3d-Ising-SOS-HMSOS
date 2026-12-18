-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedChannel
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredJetTransport
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerWeight
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates
import Mathlib.Tactic

/-! # Spatial and derivative weights of an outgoing sampled field channel -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge

/-- In a field channel the rescaled covariance cancels the jet powers of
the contracted occurrences. Only the jet weight on the actual outgoing
fermion word remains (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRGFieldChannel_norm_eq_rescaled
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {s : ℝ} (hs : 0 < s) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) :
    let C (P : JetKernelOneStepPairingData p) :=
      jetKernelOneStepCovariance P.value (fun i => z (Fin.castAdd n i))
    ‖jetKernelOneStepInputProduct a (fun i α x => (s : ℂ) ^ jetWordOrder α * K i α x) z *
        renormalizedVertexBBFChannel a (C (sourceRGRescaledPairing g s)) h.1.val h.2.val‖ =
      s ^ jetWordOrder (fun i => (z (sourceRetainedBlock q n i)).1) *
        ‖jetKernelOneStepInputProduct a K z *
          renormalizedVertexBBFChannel a (C g) h.1.val h.2.val‖ := by
  intro C
  let L (i : Fin (r + 1)) := ‖K i (fun j => (z ((a.words i).get j)).1)
    (fun j => (z ((a.words i).get j)).2)‖
  have hchan (P : JetKernelOneStepPairingData p) :
      ‖renormalizedVertexBBFChannel a (C P) h.1.val h.2.val‖ =
        ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val (C P)‖ := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    simp only [renormalizedVertexBBFChannel, sourceShellHistoryValue, norm_mul, hε,
      firstTree_unitSign_norm, one_mul]
    have hc := renormalizedExternalExtractionCost_eq_one n
    unfold renormalizedExternalExtractionCost at hc
    rw [hc, mul_one]
  have hScale := sourceRGCenteredHistory_withChildJetWeight g hs a h z L none none 0 0
  dsimp only at hScale
  simp only [sourceShellHistoryMoveSite, zero_mul, zero_sub, norm_neg] at hScale
  simp only [norm_mul, jetKernelOneStepInputProduct, norm_prod, hchan, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [mul_comm (∏ i, _)]
  exact hScale.trans ((mul_assoc _ _ _).trans (congrArg (_ * ·) (mul_comm _ _)))

/-- A selected outgoing channel of the actual running field
difference, at fixed source labels. The output row includes the
retained jet orders and the joint diameter of the retained fields and
physical marks. Dividing by the output word factorial cancels the
datum normalization against the incoming word factorials. -/
theorem sourceRGRunningFieldChannel_sum_le_of_childMasses
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ Cint Cgram Cpoint : ℝ}
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i})
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val) (N : Fin (r + 1) → ℝ) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      sourceRGMixedRunningChild D g H V w j (mask i) α x (v ∘ labels i)
    let P (i : Fin (r + 1)) :=
      {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
    let Z (i : Fin (r + 1)) := {k : Fin m // owner k = i} → ℤ × ℤ
    let W (i : Fin (r + 1)) (z : P i × Z i) :=
      let α := fun k => (z.1.val k).1
      let x := fun k => (z.1.val k).2
      let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
        Set.range (fun k => rgIntegerDisplacement (z.2 k))
      ‖(s : ℂ) ^ jetWordOrder α * K i α x
        (fun k => (selectedPatchFourierCoord (z.2 k), (e k.val).2))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    (∀ i, Summable (W i) ∧ ∑' z, W i z ≤ ((a.words i).length.factorial : ℝ) * N i) →
    let points (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Set.range (fun k => rgIntegerDisplacement (z (sourceRetainedBlock q n k)).2) ∪
        Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (e k).1))
    let weight (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      Real.exp (κ * Real.sqrt (s * Metric.diam (points z)))
    let row (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value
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
  intro s w K P Z W hAnalytic hChild points weight row
  let KR (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
    (s : ℂ) ^ jetWordOrder α * K i α x v
  have hKR (i) (α) (x) (v) (t : ℤ × ℤ) :
      ‖KR i α (fun k => x k + t)
        (fun k => ((v k).1 + selectedPatchFourierCoord t, (v k).2))‖ = ‖KR i α x v‖ := by
    have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
      ext <;> simp [selectedPatchFourierCoord]
    simp only [KR, norm_mul, K]
    apply congrArg (‖(s : ℂ) ^ jetWordOrder α‖ * ·)
    simpa only [ht, Function.comp_def, w] using
      norm_sourceRGMixedRunningChild_translate_of_analytic Q Kf L M sites y D g H V j
        (mask i) α x (v ∘ labels i) (selectedPatchFourierCoord t)
        (fun E u => hAnalytic E _ α u)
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
    (fun i => ((a.words i).length.factorial : ℝ) * N i) hChild
  let d := ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ)
  have eqRow (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      row z = d * ((s ^ 2) ^ r * weight z *
        ‖jetKernelOneStepInputProduct a (fun i α x => KR i α x (fun k => e k.val)) z *
          renormalizedVertexBBFChannel a
            (jetKernelOneStepCovariance (sourceRGRescaledPairing (sourceRGPairing D g j) s).value
              (fun k => z (Fin.castAdd n k))) h.1.val h.2.val‖) := by
    have he := sourceRGFieldChannel_norm_eq_rescaled (sourceRGPairing D g j) G.scale_pos a h z
      (fun i α x => K i α x (fun k => e k.val))
    dsimp only at he
    dsimp only [row, d, KR]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos, he]
    ring
  rw [show row = _ from funext eqRow]
  refine ⟨hSum.mul_left d, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hBound (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))).trans_eq ?_
  let F : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hd : ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ) = F⁻¹ := by
    simpa only [F, mul_one, norm_one, one_div] using jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  rw [hd, show (∏ i, ((a.words i).length.factorial : ℝ) * N i) = F * ∏ i, N i from
    Finset.prod_mul_distrib]
  let A := (Cgram * s) ^ (q - h.1.val.toList.length) *
    ((∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)
  change F⁻¹ * (A * (F * ∏ i, N i)) = A * ∏ i, N i
  calc
    _ = (F⁻¹ * F) * (A * ∏ i, N i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hF, one_mul]

end TiltedIsing.Impl.RG

end
