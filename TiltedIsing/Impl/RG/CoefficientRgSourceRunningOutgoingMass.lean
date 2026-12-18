-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingMass
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFieldChannel
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningSampledAllocation
import Mathlib.Tactic

/-! # Sampled outgoing field mass with the full labelled source offsets -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The anchored absolute row of a mixed child, before dividing by its
complete field factorial. The color mask is imposed on the original word. -/
@[expose] noncomputable def sourceRGMixedRunningRootedRow
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {f m : ℕ} (pivot : Fin f) (mask : (Fin f → JetLeg) → Prop)
    (typ : Fin m → Fin 3)
    (z : {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)) : ℝ :=
  let s := infraredScale D.shell j
  let α := fun k => (z.1.val k).1
  let x := fun k => (z.1.val k).2
  let e := fun k => (selectedPatchFourierCoord (z.2 k), typ k)
  let X := Set.range (fun k => rgIntegerDisplacement (x k)) ∪
    Set.range (fun k => rgIntegerDisplacement (z.2 k))
  ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j mask α x e‖ *
    Real.exp (κ * Real.sqrt (s * Metric.diam X))

/-- The sampled outgoing channel bounded by the actual rooted mass in
each color mask. This form keeps the color refinement for the sum over
retained selections. The covariance rescaling preserves the outgoing
derivative factors and the datum normalization cancels the field
factorials (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningOutgoingChannel_sum_le_of_rootedRows
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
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
    (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      sourceRGMixedRunningChild D g H V w j (mask i) α x (v ∘ labels i)
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    let W (i : Fin (r + 1)) :=
      sourceRGMixedRunningRootedRow D g H V w j κ (pivot i) (mask i)
        (fun k => typ (labels i k).val)
    (∀ i, Summable (W i)) →
    let N (i : Fin (r + 1)) := (∑' z, W i z) / ((a.words i).length.factorial : ℝ)
    let Z := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (z ((a.words root).get (pivot root))).2 = 0} × (Fin m → ℤ × ℤ)
    let row (v : Z) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value (fun k => v.1.val (Fin.castAdd n k))
      let out := jetWordOrder (fun k => (v.1.val (sourceRetainedBlock q n k)).1)
      let X := Set.range (fun k => rgIntegerDisplacement (v.1.val (sourceRetainedBlock q n k)).2) ∪
        Set.range (fun k => rgIntegerDisplacement (v.2 k))
      (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
        (‖jetKernelOneStepDatumNormalization a *
          ((s : ℂ) ^ out * (jetKernelOneStepInputProduct a
            (fun i α x => K i α x (fun k => (selectedPatchFourierCoord (v.2 k.val), typ k.val))) v.1.val *
              renormalizedVertexBBFChannel a C h.1.val h.2.val))‖ / (n.factorial : ℝ))
    Summable row ∧ (∑' v, row v) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s) * ∏ i, N i := by
  intro s w K hAnalytic W₀ hW N Z row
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
  let P (i : Fin (r + 1)) := {z : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
  let O (i : Fin (r + 1)) := {k : Fin m // owner k = i} → ℤ × ℤ
  let W (i : Fin (r + 1)) (z : P i × O i) :=
    let X := Set.range (fun k => rgIntegerDisplacement (z.1.val k).2) ∪
      Set.range (fun k => rgIntegerDisplacement (z.2 k))
    ‖KR i (fun k => (z.1.val k).1) (fun k => (z.1.val k).2)
      (fun k => (selectedPatchFourierCoord (z.2 k), typ k.val))‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
  have hChild (i : Fin (r + 1)) :
      Summable (W i) ∧ (∑' z, W i z) ≤ ((a.words i).length.factorial : ℝ) * N i := by
    let E : (P i × O i) ≃ (P i × (Fin (count i) → ℤ × ℤ)) :=
      Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (labels i).symm (Equiv.refl _))
    have hEq (z : P i × O i) : W i z = W₀ i (E z) := by
      have hRange : Set.range (fun k => rgIntegerDisplacement ((E z).2 k)) =
          Set.range (fun k => rgIntegerDisplacement (z.2 k)) := by
        change Set.range ((fun k => rgIntegerDisplacement (z.2 k)) ∘ (labels i).symm.symm) = _
        rw [Equiv.symm_symm]
        exact (labels i).surjective.range_comp _
      have hFirst : (E z).1 = z.1 := rfl
      have hSecond (k : Fin (count i)) : (E z).2 k = z.2 (labels i k) := by
        change z.2 ((labels i).symm.symm k) = _
        rw [Equiv.symm_symm]
      dsimp only [W, W₀, sourceRGMixedRunningRootedRow, KR, K, Function.comp_def]
      rw [hRange, hFirst]
      simp only [hSecond, s]
    rw [show W i = W₀ i ∘ E from funext hEq]
    refine ⟨E.summable_iff.mpr (hW i), (E.tsum_eq (W₀ i)).trans_le ?_⟩
    dsimp only [N]
    rw [mul_div_cancel₀ _ (by positivity : ((a.words i).length.factorial : ℝ) ≠ 0)]
  let F₀ : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hF₀ : F₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  obtain ⟨hSum, hBound⟩ := jetKernelOneStep_outgoingAllocation_sum_le_of_childMasses
    (SourceMergerRowBounds.ofRescaled G hpoint) a h root pivot owner typ KR hKR
    (fun i => ((a.words i).length.factorial : ℝ) * N i) hChild
  let rowR (v : Z) :=
    let C := jetKernelOneStepCovariance (sourceRGRescaledPairing (sourceRGPairing D g j) s).value
      (fun k => v.1.val (Fin.castAdd n k))
    let X := Set.range (fun k => rgIntegerDisplacement (v.1.val (sourceRetainedBlock q n k)).2) ∪
      Set.range (fun k => rgIntegerDisplacement (v.2 k))
    (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
      ‖jetKernelOneStepInputProduct a
        (fun i α x => KR i α x (fun k => (selectedPatchFourierCoord (v.2 k.val), typ k.val))) v.1.val *
          renormalizedVertexBBFChannel a C h.1.val h.2.val‖
  have hd : ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ) = F₀⁻¹ := by
    simpa only [F₀, mul_one, norm_one, one_div] using jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  have he (v : Z) : row v = F₀⁻¹ * rowR v := by
    have hscale := sourceRGFieldChannel_norm_eq_rescaled (sourceRGPairing D g j) G.scale_pos a h v.1.val
      (fun i α x => K i α x (fun k => (selectedPatchFourierCoord (v.2 k.val), typ k.val)))
    dsimp only at hscale
    dsimp only [row, rowR, KR]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos]
    rw [hscale, ← hd]
    ring
  rw [show row = (fun v => F₀⁻¹ * rowR v) from funext he]
  change Summable rowR at hSum
  change (∑' v, rowR v) ≤ _ at hBound
  refine ⟨hSum.mul_left _, ?_⟩
  rw [tsum_mul_left]
  have hInv : 0 ≤ F₀⁻¹ := by dsimp only [F₀]; positivity
  refine (mul_le_mul_of_nonneg_left hBound hInv).trans_eq ?_
  rw [show (∏ i, ((a.words i).length.factorial : ℝ) * N i) = F₀ * ∏ i, N i from Finset.prod_mul_distrib]
  calc
    _ = (F₀⁻¹ * F₀) * ((Cgram * s) ^ (q - h.1.val.toList.length) *
      (∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s) * ∏ i, N i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hF₀, one_mul]

/-- One normalized outgoing row in the sampled field recursion. The
ordinary slots use the trimmed input and the marked slots use the
running Taylor budget. The sum pins one retained field and ranges over
all source offsets of the specified types. The covariance rescaling
leaves the retained derivative weight, and the complete field
factorials cancel before the degree sum (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningOutgoingChannel_sum_le_of_sampledBudgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : ℕ → ℕ → ℝ)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (degree : Fin (r + 1) → ℕ) (length : ∀ i, (a.words i).length = degree i + 2)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (typ : Fin m → Fin 3)
    (count : Fin (r + 1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {k : Fin m // owner k = i}) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) (v : {k : Fin m // owner k = i} → CoefficientRgEdge) :=
      sourceRGMixedRunningChild D g H V w j (mask i) α x (v ∘ labels i)
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningMarkedChildMassBound D g H V w j κ B →
    let N (i : Fin (r + 1)) :=
      if count i = 0 then
        ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ s (degree i)
          (fun α => mask i (fun k => α (Fin.cast (length i) k)))).toReal
      else B (a.words i).length (count i)
    let Z := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (z ((a.words root).get (pivot root))).2 = 0} × (Fin m → ℤ × ℤ)
    let row (v : Z) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value (fun k => v.1.val (Fin.castAdd n k))
      let out := jetWordOrder (fun k => (v.1.val (sourceRetainedBlock q n k)).1)
      let X := Set.range (fun k => rgIntegerDisplacement (v.1.val (sourceRetainedBlock q n k)).2) ∪
        Set.range (fun k => rgIntegerDisplacement (v.2 k))
      (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
        (‖jetKernelOneStepDatumNormalization a *
          ((s : ℂ) ^ out * (jetKernelOneStepInputProduct a
            (fun i α x => K i α x (fun k => (selectedPatchFourierCoord (v.2 k.val), typ k.val))) v.1.val *
              renormalizedVertexBBFChannel a C h.1.val h.2.val))‖ / (n.factorial : ℝ))
    Summable row ∧ (∑' v, row v) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        (∏ _ : {i : Fin (r + 1) // i ≠ root}, Cint * s) * ∏ i, N i := by
  intro s w K hAnalytic hMarked N Z row
  let W (i : Fin (r + 1)) :=
    sourceRGMixedRunningRootedRow D g H V w j κ (pivot i) (mask i)
      (fun k => typ (labels i k).val)
  have hW (i : Fin (r + 1)) :
      Summable (W i) ∧ ∑' z, W i z ≤ ((a.words i).length.factorial : ℝ) * N i :=
    sourceRGMixedRunningChild_mass_le_of_sampledBudgets D g H V w j G.kappa_nonneg hρ hU
      B hMarked _ (degree i) (count i) (length i) (pivot i) (mask i)
      (fun k => typ (labels i k).val)
  have h := sourceRGRunningOutgoingChannel_sum_le_of_rootedRows Q Kf L M sites y D g H V j
    G hpoint a mask h root pivot owner typ count labels hAnalytic (fun i => (hW i).1)
  refine ⟨h.1, h.2.trans ?_⟩
  have hfac (i : Fin (r + 1)) : 0 < ((a.words i).length.factorial : ℝ) := by positivity
  have hle (i : Fin (r + 1)) :
      (∑' z, W i z) / ((a.words i).length.factorial : ℝ) ≤ N i :=
    (div_le_iff₀ (hfac i)).mpr ((hW i).2.trans_eq (mul_comm _ _))
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀
      (fun i _ => div_nonneg (tsum_nonneg fun z => by
        simp only [sourceRGMixedRunningRootedRow]
        positivity) (hfac i).le)
      (fun i _ => hle i))
    (mul_nonneg (pow_nonneg (mul_nonneg G.gram_pos.le G.scale_pos.le) _)
      (Finset.prod_nonneg fun _ _ => mul_nonneg G.line_pos.le G.scale_pos.le))

end TiltedIsing.Impl.RG

end
