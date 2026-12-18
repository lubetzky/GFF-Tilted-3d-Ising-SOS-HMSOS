-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusPeriodGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImagePointCap
import Mathlib.Tactic

/-! # The relative-image sum of the fully allocated connected bulk vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

/-- The first native contraction takes the untrimmed corrected ordinary
kernel and the corrected positive-source coefficients. The initial
local source vector enters only after this step. -/
theorem physicalKernelChart_nativeSourceInput_zero
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p) (U₀ : SourceWord → Raw)
    (v : ℕ → JetFlowLocalVector) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
    let A := movingNativeChart O
    let D := physicalKernelChart A false
    let W := physicalNativeUVBulkKernel O V
    let R₀ := fun e : PosWord => physicalNativeUVBulkSource O U₀ (e.1 :: e.2)
    D.sourceInput (D.generated W v 0) R₀ l =
      fun w => match w with
        | [] => W.value
        | f :: fs => physicalNativeUVBulkSource O U₀ (f :: fs) := by
  intro A D W R₀
  funext w
  cases w with
  | nil =>
    exact congrArg JetKernel.value (physicalKernelInitialInput A W v)
  | cons f fs =>
    funext n α x
    simp only [D, KernelChart.sourceInput, KernelChart.generated, KernelChart.z, R₀,
      sourceRGRawAdd, sourceRGRawNormalize, add_zero, inv_one, one_pow, one_mul,
      ne_eq, not_true_eq_false, false_and, ite_false]

private theorem imageRows_of_envelope {Γ I : Type*} [Zero Γ]
    (row : Γ → I → ℂ) (coeff : Γ → ℂ) {a : Γ → ℝ} {B C decay : ℝ}
    (hB : 0 ≤ B) (ha : Summable a) (ha0 : a 0 = 1) (hA : ∑' γ, a γ ≤ 1 + C * decay)
    (hRow : ∀ γ, Summable (fun i => ‖row γ i‖) ∧ (∑' i, ‖row γ i‖) ≤ B * a γ)
    (hCoeff : ∀ γ, HasSum (row γ) (coeff γ)) :
    let Γ' := {γ : Γ // γ ≠ 0}
    Summable (fun i : Γ × I => ‖row i.1 i.2‖) ∧
    HasSum (fun i : Γ × I => row i.1 i.2) (∑' γ, coeff γ) ∧
    Summable (fun γ => ‖coeff γ‖) ∧
    (∑' i : Γ' × I, ‖row i.1.val i.2‖) ≤ B * C * decay ∧
    (∑' γ : Γ', ‖coeff γ.val‖) ≤ B * C * decay ∧
    (∑' γ, coeff γ) = coeff 0 + ∑' γ : Γ', coeff γ.val := by
  intro Γ'
  let f (u : Γ × I) := ‖row u.1 u.2‖
  let g (u : Γ' × I) := ‖row u.1.val u.2‖
  have houter := (ha.mul_left B).of_nonneg_of_le
    (fun γ => tsum_nonneg fun i => norm_nonneg (row γ i)) (fun γ => (hRow γ).2)
  have hAll : Summable f :=
    (summable_prod_of_nonneg (fun u => norm_nonneg (row u.1 u.2))).mpr
      ⟨fun γ => (hRow γ).1, houter⟩
  have hNorm (γ : Γ) : ‖coeff γ‖ ≤ ∑' i, ‖row γ i‖ := by
    rw [← (hCoeff γ).tsum_eq]
    exact norm_tsum_le_tsum_norm (hRow γ).1
  have hCoeffAbs := houter.of_nonneg_of_le (fun γ => norm_nonneg (coeff γ)) hNorm
  let Z : Set Γ := {0}
  have hzero : (∑' γ : Z, a γ.val) = 1 := by simpa [Z] using ha0
  have hTail : (∑' γ : Γ', a γ.val) ≤ C * decay := by
    rw [← ha.tsum_subtype_add_tsum_subtype_compl Z, hzero] at hA
    exact (add_le_add_iff_left 1).mp hA
  let emb (u : Γ' × I) : Γ × I := (u.1.val, u.2)
  have hInjective : Function.Injective emb := by
    intro i j hij
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hij)
    · exact congrArg (Prod.snd : Γ × I → I) hij
  have hRowsTail : Summable g := hAll.comp_injective hInjective
  refine ⟨hAll, ?_, hCoeffAbs, ?_, ?_, ?_⟩
  · convert hAll.of_norm.hasSum using 1
    rw [hAll.of_norm.tsum_prod]
    exact (tsum_congr fun γ => (hCoeff γ).tsum_eq).symm
  · change (∑' i, g i) ≤ _
    rw [hRowsTail.tsum_prod]
    refine ((houter.subtype _).tsum_le_tsum (fun γ : Γ' => (hRow γ.val).2)
      ((ha.mul_left B).subtype _)).trans ?_
    rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left hTail hB
  · refine ((hCoeffAbs.subtype _).tsum_le_tsum (fun γ : Γ' => (hNorm γ.val).trans (hRow γ.val).2)
      ((ha.mul_left B).subtype _)).trans ?_
    rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left hTail hB
  · have hz : (∑' γ : Z, coeff γ.val) = coeff 0 := by simp [Z]
    rw [← hCoeffAbs.of_norm.tsum_subtype_add_tsum_subtype_compl Z, hz]
    rfl

private theorem strip_image_weight {I : Type*} (row : I → ℂ) {B x y : ℝ}
    (hB : 0 ≤ B) (hxy : y ≤ x)
    (h : Summable (fun i => Real.exp x * ‖row i‖) ∧
      (∑' i, Real.exp x * ‖row i‖) ≤ B) :
    Summable (fun i => ‖row i‖) ∧ (∑' i, ‖row i‖) ≤ B * Real.exp (-y) := by
  have hx : 0 < Real.exp x := Real.exp_pos _
  have hmass := h.2
  rw [tsum_mul_left, mul_comm] at hmass
  have hle := (le_div_iff₀ hx).mpr hmass
  rw [div_eq_mul_inv, ← Real.exp_neg] at hle
  exact ⟨(summable_mul_left_iff hx.ne').mp h.1,
    hle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) hB)⟩

/-- Sum the complete signed connected histories over the relative
source images, including the one-vertex contraction. The exponential
reserve on the two true source positions yields an absolute tail on
the fine row index and hence on the scalar coefficients it represents.
The period norm uses the physical torus shape. Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem bulkVacuumBBFRows_repeatedImages_of_weightedMass
    {κ H lo : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
        (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
        ∀ (s : ℝ), 0 < s → lo ≤ (T.scale : ℝ) * s →
        ∀ (e : CoefficientRgEdge) (B : ℝ), 0 ≤ B →
        let Γ := torusFirstStepModePeriodLattice T
        let f (γ : Γ) := (repeatedSourceImageEquiv Γ e γ).val
        let word (γ : Γ) : SourceWord := [e, f γ]
        let δ (γ : Γ) := coefficientRgEdgeTupleDiameter (Fin.cons e (fun _ : Fin 1 => f γ))
        let row (γ : Γ) (i : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U (word γ) i
        (∀ γ, Summable (fun i => Real.exp (κ * Real.sqrt (s * δ γ)) * ‖row γ i‖) ∧
          (∑' i, Real.exp (κ * Real.sqrt (s * δ γ)) * ‖row γ i‖) ≤ B) →
        let coeff (γ : Γ) := connectedScalar g U (word γ)
        let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s))
        let Γ' := {γ : Γ // γ ≠ 0}
        Summable (fun i : Γ × BulkVacuumRowIndex 2 => ‖row i.1 i.2‖) ∧
        HasSum (fun i : Γ × BulkVacuumRowIndex 2 => row i.1 i.2) (∑' γ, coeff γ) ∧
        Summable (fun γ => ‖coeff γ‖) ∧
        (∑' i : Γ' × BulkVacuumRowIndex 2, ‖row i.1.val i.2‖) ≤ B * C * decay ∧
        (∑' γ : Γ', ‖coeff γ.val‖) ≤ B * C * decay ∧
        (∑' γ, coeff γ) = connectedScalar g U [e,e] + ∑' γ : Γ', coeff γ.val := by
  let b := H⁻¹
  let c := (κ / 2) * Real.sqrt (b / 2)
  have hb : 0 < b := inv_pos.mpr hH
  obtain ⟨C, hC, hEnv⟩ := hmsosSampledShell_imageEnvelope_le_one_add_winding κ b lo hκ hb hlo
  refine ⟨C, c, hC, by positivity, ?_⟩
  intro p g U T hT s hs hstop e B hB Γ f word δ row hRows coeff decay Γ'
  let N : ℝ := T.scale
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.property
  let a (γ : Γ) := Real.exp (-κ * Real.sqrt (s * momentumNorm (rgIntegerDisplacement γ.val)))
  have ha := hEnv Γ (physicalTorusPeriodBasis T) N s hN hs hstop
    (physicalTorusPeriodBounds T H hH hT).2 0
  simp only [zero_add] at ha
  have hdecay :
      Real.exp (-(κ / 2) * Real.sqrt (s * (b * N / 2))) = decay := by
    dsimp only [decay, c, N]
    rw [show s * (b * (T.scale : ℝ) / 2) = b / 2 * ((T.scale : ℝ) * s) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ b / 2)]
    congr 1
    ring
  rw [hdecay] at ha
  have hRow (γ : Γ) : Summable (fun i => ‖row γ i‖) ∧
      (∑' i, ‖row γ i‖) ≤ B * a γ := by
    have hd : momentumNorm (rgIntegerDisplacement γ.val) ≤ δ γ :=
      repeatedSourceImage_displacement_le_diameter Γ e γ
    have hle := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs.le)) hκ.le
    simpa only [a, neg_mul] using strip_image_weight (row γ) hB hle (hRows γ)
  have hCoeff (γ : Γ) : HasSum (row γ) (coeff γ) :=
    bulkVacuumBBFRows_hasSum_of_summable g U (show word γ ≠ [] by simp [word]) (hRow γ).1
  have ha0 : a 0 = 1 := by simp [a, rgIntegerDisplacement, momentumNorm]
  have h := imageRows_of_envelope row coeff hB ha.1 ha0 ha.2 hRow hCoeff
  have hf0 : f 0 = e := by
    apply Prod.ext
    · apply Prod.ext <;> simp [f, repeatedSourceImageEquiv]
    · rfl
  have h0 : coeff 0 = connectedScalar g U [e,e] :=
    congrArg (fun t => connectedScalar g U [e, t]) hf0
  rw [h0] at h
  exact h

end TiltedIsing.Impl.RG.Packet3

