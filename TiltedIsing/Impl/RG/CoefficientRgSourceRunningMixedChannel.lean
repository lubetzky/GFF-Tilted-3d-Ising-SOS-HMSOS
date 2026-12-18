-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningChildTranslation
public import TiltedIsing.Impl.RG.CoefficientRgSourceMixedInitialChannel
public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerAllocationSum
import TiltedIsing.Impl.RG.CoefficientRgSourceOrdinaryChildMass
import Mathlib.Tactic

/-! # A fixed-position vacuum channel with running mixed children -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A child without source labels has the masked degree mass of the
actual sampled ordinary input. This is the empty allocation in the
running channel, at the trim of the same shell (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGMixedRunningChild_empty_mass_le_of_finiteAt
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j n : ℕ) (pivot : Fin (n + 2)) (mask : (Fin (n + 2) → JetLeg) → Prop)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j)) :
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let row (z : {z : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0}) :=
      let α := fun k => (z.val k).1
      let x := fun k => (z.val k).2
      ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j mask α x
        (Fin.elim0 : Fin 0 → CoefficientRgEdge)‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range fun k => rgIntegerDisplacement (x k))))
    Summable row ∧ (∑' z, row z) ≤ (n + 2).factorial * (U.maskedDegreeNorm κ s n mask).toReal := by
  classical
  intro s U row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let f (z : {z : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0}) :=
    ‖if mask (fun k => (z.val k).1) then (U.rescaleJets s).value (n + 2)
      (fun k => (z.val k).1) (fun k => (z.val k).2) else 0‖ *
      Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range fun k => rgIntegerDisplacement (z.val k).2)))
  have he : row = f := by
    funext z
    by_cases hm : mask (fun k => (z.val k).1) <;>
      simp only [row, f, U, sourceRGMixedRunningChild, hm, ite_true, ite_false,
        JetKernel.rescaleJets, mul_zero]
  rw [he]
  exact hU.maskedDegree_pinnedSourceMass_le hκ hρ hs n pivot mask

/-- The spatial sum for one running vacuum channel on a labelled source
tuple. It keeps a pointwise shell factor for each pinned merger branch
and a stretched exponential at the shell scale. The input word
factorials cancel before any sum over degrees. The normalized child
masses and coordinate analyticity are the inputs for the running
induction (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGRunningVacuumChannel_sum_le_of_childMasses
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
    {r q m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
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
    let row (z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ)) :=
      let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value (fun k => z (Fin.castAdd 0 k))
      (s ^ 2) ^ r * Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepDatumNormalization a *
          (jetKernelOneStepInputProduct a (fun i α x => K i α x (fun k => e k.val)) z *
            renormalizedVertexBBFChannel a C h.1.val h.2.val)‖
    Summable row ∧ (∑' z, row z) ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) * ∏ i, N i := by
  intro s w K P Z W hAnalytic hChild row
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
  obtain ⟨hSum, hBound⟩ := jetKernelOneStep_sourceAllocation_sum_le_of_childMasses
    (SourceMergerRowBounds.ofRescaled G hpoint) a h root pivot owner e rootMark hr pins mark hm
    KR hKR (fun i => ((a.words i).length.factorial : ℝ) * N i) hChild
  let d := ‖jetKernelOneStepDatumNormalization a‖
  have eqRow (z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ)) :
      row z = d * ((s ^ 2) ^ r *
        Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepInputProduct a (fun i α x => KR i α x (fun k => e k.val)) z *
          renormalizedVertexBBFChannel a
            (jetKernelOneStepCovariance (sourceRGRescaledPairing (sourceRGPairing D g j) s).value
              (fun k => z (Fin.castAdd 0 k))) h.1.val h.2.val‖) := by
    have he := sourceRGVacuumChannel_norm_eq_rescaled (sourceRGPairing D g j) G.scale_pos a h z
      (fun i α x => K i α x (fun k => e k.val))
    dsimp only at he
    dsimp only [row, d, KR]
    rw [norm_mul, he]
    ring
  rw [show row = _ from funext eqRow]
  refine ⟨hSum.mul_left d, ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hBound (norm_nonneg _)).trans_eq ?_
  let P : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  have hd : d = P⁻¹ := by
    simpa only [d, P, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, norm_one, one_div] using
      jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  dsimp only [d] at hd
  rw [hd, show (∏ i, ((a.words i).length.factorial : ℝ) * N i) = P * ∏ i, N i from
    Finset.prod_mul_distrib]
  let A := (Cgram * s) ^ (q - h.1.val.toList.length) *
    ((∏ _ ∈ pins, Cpoint * s ^ 3) *
      ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s)
  change P⁻¹ * (A * (P * ∏ i, N i)) = A * ∏ i, N i
  calc
    _ = (P⁻¹ * P) * (A * ∏ i, N i) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hP, one_mul]

end TiltedIsing.Impl.RG

end
