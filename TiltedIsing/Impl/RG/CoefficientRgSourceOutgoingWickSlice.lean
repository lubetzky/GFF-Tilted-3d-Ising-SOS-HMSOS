-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingCount
import Mathlib.Tactic

/-! # Restricting the counted outgoing mass to a physical word -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- Restrict one of the rooted outgoing masses to a fixed external word
and fixed source labels. The root of the external word is moved to zero
with the entire Wick row, including the physical sources. The absolute
series still uses the actual internal jet coordinates, and the outgoing
jet power appears explicitly in the comparison (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGOutgoingColorRow_slice_le_of_summable
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (pin : Fin d.external) (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (owner : Fin m → Fin (r + 1)) (count : Fin (r + 1) → ℕ)
    (labels : ∀ i, Fin (count i) ≃ {l : Fin m // owner l = i})
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let G := sourceRGPairing D g j
    let row := sourceRGOutgoingColorRow D g H V w j κ d pin owner (fun l => (e l).2) count labels h
    (∀ (E : Finset CoefficientRgEdge) n a u, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n a u) 0) →
    Summable row →
    let f (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :=
      let K (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg)
          (u : Fin (d.family.words i).length → ℤ × ℤ) :=
        sourceRGMixedRunningChild D g H V w j (d.mask i) a u (fun l => e (labels i l).val)
      let C := jetKernelOneStepCovariance (q := d.pairs) G.value z
      ‖jetKernelOneStepDatumNormalization d.family *
        (jetKernelOneStepInputProduct d.family K (jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) z α x) *
          renormalizedVertexBBFChannel d.family C h.1.val h.2.val)‖
    Summable f ∧
      ((s ^ 2) ^ r * s ^ jetWordOrder α / (d.external.factorial : ℝ)) * ∑' z, f z ≤ ∑' v, row v := by
  intro s w G row hAnalytic hRow f
  let t := -(x pin)
  let shift (l : JetLeg × (ℤ × ℤ)) := (l.1, l.2 + t)
  let shiftEdge (e : CoefficientRgEdge) : CoefficientRgEdge :=
    (e.1 + selectedPatchFourierCoord t, e.2)
  have hFourier (u : HexCoord) : selectedPatchFourierCoord (selectedPatchFourierCoord u) = u := by
    ext <;> simp [selectedPatchFourierCoord]
  have happ (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) (shift ∘ z) α (fun k => x k + t) =
        shift ∘ jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) z α x := by
    funext k
    refine Fin.addCases ?_ ?_ k <;>
      intro i <;> simp [jetKernelOneStepOccurrences, Function.comp_def, shift]
  let E (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :
      {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
        (v (sourceRetainedBlock d.pairs d.external pin)).2 = 0} × (Fin m → ℤ × ℤ) :=
    (⟨jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) (shift ∘ z) α (fun k => x k + t), by
      simp [jetKernelOneStepOccurrences, sourceRetainedBlock, t]⟩,
      fun k => selectedPatchFourierCoord (shiftEdge (e k)).1)
  have hE : Function.Injective E := by
    intro z z' hEq
    funext k
    have hk := congrArg (fun u => u.1.val (Fin.castAdd d.external k)) hEq
    have hShift : Function.Injective shift := by
      intro a b he
      have h1 := congrArg Prod.fst he
      have h2 : a.2 + t = b.2 + t := congrArg Prod.snd he
      exact Prod.ext h1 (add_right_cancel h2)
    apply hShift
    simpa only [E, jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply] using hk
  have hCov (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepCovariance (q := d.pairs) G.value (shift ∘ z) = jetKernelOneStepCovariance (q := d.pairs) G.value z := by
    ext i k
    exact G.translate t _ _
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let factor := (s ^ 2) ^ r * s ^ jetWordOrder α / (d.external.factorial : ℝ)
  have hf : 0 < factor := by dsimp only [factor]; positivity
  have hle (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :
      factor * f z ≤ row (E z) := by
    let X := jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) z α x
    let KR (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg)
        (u : Fin (d.family.words i).length → ℤ × ℤ) :=
      sourceRGMixedRunningChild D g H V w j (d.mask i) a u (fun l => shiftEdge (e (labels i l).val))
    let K (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg)
        (u : Fin (d.family.words i).length → ℤ × ℤ) :=
      sourceRGMixedRunningChild D g H V w j (d.mask i) a u (fun l => e (labels i l).val)
    have hInput :
        ‖jetKernelOneStepInputProduct d.family KR (shift ∘ X)‖ =
          ‖jetKernelOneStepInputProduct d.family K X‖ := by
      simp only [jetKernelOneStepInputProduct, norm_prod]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [KR, K, shift, shiftEdge, Function.comp_def, hFourier, w] using
        (norm_sourceRGMixedRunningChild_translate_of_analytic Q Kf L M sites y D g H V j
          (d.mask i) (fun l => (X ((d.family.words i).get l)).1)
          (fun l => (X ((d.family.words i).get l)).2) (fun l => e (labels i l).val)
          (selectedPatchFourierCoord t) (fun E u => hAnalytic E _ _ u))
    let Y : Set (ℝ × ℝ) := Set.range (fun k : Fin d.external => rgIntegerDisplacement (x k + t)) ∪
      Set.range (fun k => rgIntegerDisplacement (selectedPatchFourierCoord (shiftEdge (e k)).1))
    have hweight : 1 ≤ Real.exp (κ * Real.sqrt (s * Metric.diam Y)) :=
      Real.one_le_exp (by positivity)
    have hOut (k : Fin d.external) :
        ((E z).1.val (sourceRetainedBlock d.pairs d.external k)) = (α k, x k + t) := by
      simp [E, jetKernelOneStepOccurrences, sourceRetainedBlock]
    have hIn (k : Fin (d.pairs + d.pairs)) :
        (E z).1.val (Fin.castAdd d.external k) = (shift ∘ z) k := by
      simp [E, jetKernelOneStepOccurrences]
    have he : row (E z) = Real.exp (κ * Real.sqrt (s * Metric.diam Y)) * (factor * f z) := by
      dsimp only [row, sourceRGOutgoingColorRow]
      have hSrc (k : Fin m) :
          selectedPatchFourierCoord ((E z).2 k) = (shiftEdge (e k)).1 :=
        hFourier _
      simp only [hOut, hIn, hSrc]
      rw [show (E z).1.val = jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) (shift ∘ z) α (fun k => x k + t) from rfl]
      change (s ^ 2) ^ r * Real.exp (κ * Real.sqrt (s * Metric.diam Y)) *
        (‖jetKernelOneStepDatumNormalization d.family * ((s : ℂ) ^ jetWordOrder α *
          (jetKernelOneStepInputProduct d.family KR
            (jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) (shift ∘ z) α (fun k => x k + t)) *
             renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance (q := d.pairs) G.value (shift ∘ z))
               h.1.val h.2.val))‖ / (d.external.factorial : ℝ)) = _
      have hShiftInput :
          ‖jetKernelOneStepInputProduct d.family KR
            (jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) (shift ∘ z) α (fun k => x k + t))‖ =
              ‖jetKernelOneStepInputProduct d.family K X‖ :=
        (congrArg (fun u => ‖jetKernelOneStepInputProduct d.family KR u‖) (happ z)).trans hInput
      have hWick :
          ‖renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance (q := d.pairs) G.value
            (shift ∘ z)) h.1.val h.2.val‖ =
          ‖renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance (q := d.pairs) G.value z)
            h.1.val h.2.val‖ :=
        congrArg (fun c => ‖renormalizedVertexBBFChannel d.family c h.1.val h.2.val‖) (hCov z)
      change _ = Real.exp (κ * Real.sqrt (s * Metric.diam Y)) *
        (factor * ‖jetKernelOneStepDatumNormalization d.family *
          (jetKernelOneStepInputProduct d.family K X *
            renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance (q := d.pairs) G.value z)
              h.1.val h.2.val)‖)
      simp only [norm_mul, hShiftInput, hWick, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, factor]
      ring
    rw [he]
    have hfz : 0 ≤ f z := norm_nonneg _
    exact le_mul_of_one_le_left (mul_nonneg hf.le hfz) hweight
  have hs' := (hRow.comp_injective hE).of_nonneg_of_le
    (fun z => mul_nonneg hf.le (norm_nonneg _)) hle
  change Summable (fun z => factor * f z) at hs'
  have hsf : Summable f := by
    have h' := hs'.mul_left factor⁻¹
    rw [show (fun z => factor⁻¹ * (factor * f z)) = f from
      funext fun z => by rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul]] at h'
    exact h'
  refine ⟨hsf, ?_⟩
  change factor * ∑' z, f z ≤ _
  rw [← tsum_mul_left]
  refine (hs'.tsum_le_tsum hle (hRow.comp_injective hE)).trans ?_
  exact tsum_comp_le_tsum_of_inj hRow (fun u => by
    dsimp only [row, sourceRGOutgoingColorRow]
    positivity) hE

end TiltedIsing.Impl.RG

end
