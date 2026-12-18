-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedLiftIndex
public import TiltedIsing.Impl.RG.InfraredTorusBasisDecay
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImagePointCap
import Mathlib.Tactic

/-! # The nonzero relative-image tail on the corrected bulk endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

/-- The displacement of the second lifted source is dominated by the
joint source diameter. The displacement is measured after the
physical reflection of the source anchor. -/
theorem repeatedSourceImage_displacement_le_diameter
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) (γ : Γ) :
    momentumNorm (rgIntegerDisplacement γ.val) ≤
      coefficientRgEdgeTupleDiameter (Fin.cons e (fun _ : Fin 1 => (repeatedSourceImageEquiv Γ e γ).val)) := by
  rw [coefficientRgEdgeTupleDiameter, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ((1,0) : Fin 2 × Fin 2)))
  change momentumNorm (rgIntegerDisplacement γ.val) ≤
    Real.sqrt (((e.1.1 + γ.val.1 - e.1.1 : ℤ) : ℝ) ^ 2 +
      ((e.1.2 - γ.val.2 - e.1.2 : ℤ) : ℝ) ^ 2)
  rw [show e.1.1 + γ.val.1 - e.1.1 = γ.val.1 by abel,
    show e.1.2 - γ.val.2 - e.1.2 = -γ.val.2 by abel]
  simp only [momentumNorm, rgIntegerDisplacement, Int.cast_neg, neg_sq, le_refl]

/-- One connected order and its original colour datum in the ordered
plane vacuum. The contraction and its allocation are evaluated on
the supplied raw endpoint family. -/
@[expose] noncomputable def connectedScalarRoot {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (i : Σ k : ℕ, SourceRGVacuumColorDatum (k+1)) : ℂ :=
  ((i.1+1).factorial : ℂ)⁻¹ * allocate e U (fun K => sourceRGVacuumContraction g (i.1+1) i.2
    (fun j => if e = [] ∧ j.val = 0 then pin (K j) else K j))

/-- Absolute summability on the order and colour carrier recovers
exactly the scalar of the recursing ordered endpoint. -/
theorem connectedScalarRoot_hasSum_of_summable {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (h : Summable (fun i => ‖connectedScalarRoot g U e i‖)) :
    HasSum (connectedScalarRoot g U e) (connectedScalar g U e) := by
  have hsum := h.of_norm
  have hEq := hsum.tsum_sigma' (fun k => hsum.sigma_factor k)
  change (∑' i, connectedScalarRoot g U e i) = connectedScalar g U e at hEq
  exact hEq ▸ hsum.hasSum

private theorem bulkZeroImage (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) :
    (repeatedSourceImageEquiv Γ e 0).val = e := by
  apply Prod.ext
  · apply Prod.ext <;> simp [repeatedSourceImageEquiv]
  · rfl

private theorem tsum_nonzero_images {I A : Type*} [Zero I] [DecidableEq I]
    [AddCommMonoid A] [TopologicalSpace A] (f : I → A) :
    (∑' i : {i : I // i ≠ 0}, f i.val) = ∑' i : I, if i = 0 then 0 else f i := by
  let D : Set I := {i | i ≠ 0}
  refine (tsum_subtype D f).trans ?_
  apply tsum_congr
  intro i
  by_cases he : i = 0 <;> simp [D, Set.indicator, he]

/-- At the actual corrected bulk endpoint, a diameter-weighted bound
on the independently indexed connected rows gives the joint signed
image sum and an absolutely bounded nonzero-image tail. The principal
image is exactly the fixed-plane repeated coefficient. This extraction
uses the displacement between source lifts, independently of the choice
of origin. Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalNativeUVBulkScalar_repeated_tail_of_weightedRows
    {κ b lo : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hlo : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ (O : AdaptedInfraredCutoffData)
      (V : JetKernel O.shell.p) (U₀ : SourceWord → Raw)
      (g : JetKernelOneStepPairingData (movingNativeChart O).shell.p)
      (Γ : AddSubgroup Pt) (P : InfraredTorusPeriodBasis Γ) (N : ℝ), 0 < N →
      let s := infraredScale (movingNativeChart O).shell 0
      lo ≤ N*s →
      (∀ u, b*N*momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (e : CoefficientRgEdge) (B : ℝ), 0 ≤ B →
      let U : SourceWord → Raw := fun w => match w with
        | [] => (physicalNativeUVBulkKernel O V).value
        | f :: fs => physicalNativeUVBulkSource O U₀ (f :: fs)
      let f (γ : Γ) := (repeatedSourceImageEquiv Γ e γ).val
      let δ (γ : Γ) := coefficientRgEdgeTupleDiameter (Fin.cons e (fun _ : Fin 1 => f γ))
      let row (γ : Γ) (i : Σ k : ℕ, SourceRGVacuumColorDatum (k+1)) :=
        connectedScalarRoot g U [e, f γ] i
      (∀ γ, Summable (fun i => ‖row γ i‖) ∧
        Real.exp (κ * Real.sqrt (s * δ γ)) * (∑' i, ‖row γ i‖) ≤ B) →
      let coeff (γ : Γ) := connectedScalar g U [e, f γ]
      Summable (fun i : Γ × (Σ k : ℕ, SourceRGVacuumColorDatum (k+1)) => ‖row i.1 i.2‖) ∧
      HasSum (fun i : Γ × (Σ k : ℕ, SourceRGVacuumColorDatum (k+1)) => row i.1 i.2) (∑' γ, coeff γ) ∧
      Summable (fun γ => ‖coeff γ‖) ∧
      (∑' γ : {γ : Γ // γ ≠ 0}, ‖coeff γ.val‖) ≤
        B * C * Real.exp (-(κ/2) * Real.sqrt (s * (b*N/2))) ∧
      (∑' γ, coeff γ) = connectedScalar g U [e,e] + ∑' γ : {γ : Γ // γ ≠ 0}, coeff γ.val := by
  obtain ⟨C, hC, hEnvelope⟩ := hmsosSampledShell_imageEnvelope_le_one_add_winding κ b lo hκ hb hlo
  refine ⟨C, hC, ?_⟩
  intro O V U₀ g Γ P N hN s hstop hgeom e B hB U f δ row hrow coeff
  let a (γ : Γ) := Real.exp (-κ * Real.sqrt (s * momentumNorm (rgIntegerDisplacement γ.val)))
  have hs : 0 < s := div_pos (movingNativeChart O).shell.dStar.property (by positivity)
  have ha := hEnvelope Γ P N s hN hs hstop hgeom 0
  simp only [zero_add] at ha
  change Summable a ∧ _ at ha
  have ha0 : a 0 = 1 := by simp [a, rgIntegerDisplacement, momentumNorm]
  have hmain (γ : Γ) : (∑' i, ‖row γ i‖) ≤ B * a γ := by
    have hk : κ * Real.sqrt (s * momentumNorm (rgIntegerDisplacement γ.val)) ≤
        κ * Real.sqrt (s * δ γ) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
          (repeatedSourceImage_displacement_le_diameter Γ e γ) hs.le)) hκ.le
    have hh := (le_div_iff₀ (Real.exp_pos (κ * Real.sqrt (s * δ γ)))).mpr (by
      simpa only [mul_comm (Real.exp _)] using (hrow γ).2)
    rw [div_eq_mul_inv, ← Real.exp_neg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hk)) hB)
  have houter := (ha.1.mul_left B).of_nonneg_of_le
    (fun γ => tsum_nonneg (fun i => norm_nonneg (row γ i))) hmain
  have habs := (summable_prod_of_nonneg (fun i : Γ × (Σ k : ℕ, SourceRGVacuumColorDatum (k+1)) =>
    norm_nonneg (row i.1 i.2))).mpr
    ⟨fun γ => (hrow γ).1, houter⟩
  have hcoeff (γ : Γ) : HasSum (row γ) (coeff γ) :=
    connectedScalarRoot_hasSum_of_summable g U [e, f γ] (hrow γ).1
  have hc (γ : Γ) : ‖coeff γ‖ ≤ B * a γ := by
    rw [← (hcoeff γ).tsum_eq]
    exact (norm_tsum_le_tsum_norm (hrow γ).1).trans (hmain γ)
  have hcoeffAbs := (ha.1.mul_left B).of_nonneg_of_le (fun γ => norm_nonneg (coeff γ)) hc
  refine ⟨habs, ?_, hcoeffAbs, ?_, ?_⟩
  · convert habs.of_norm.hasSum using 1
    rw [habs.of_norm.tsum_prod]
    exact (tsum_congr fun γ => (hcoeff γ).tsum_eq).symm
  · have hsplit := ha.1.tsum_eq_add_tsum_ite 0
    rw [ha0] at hsplit
    rw [← tsum_nonzero_images a] at hsplit
    have ht : (∑' γ : {γ : Γ // γ ≠ 0}, a γ.val) ≤
        C * Real.exp (-(κ/2) * Real.sqrt (s * (b*N/2))) :=
      (add_le_add_iff_left 1).mp (hsplit.symm.trans_le ha.2)
    calc
      _ ≤ ∑' γ : {γ : Γ // γ ≠ 0}, B * a γ.val :=
        (hcoeffAbs.subtype _).tsum_le_tsum (fun γ => hc γ.val) ((ha.1.mul_left B).subtype _)
      _ ≤ _ := by rw [tsum_mul_left, mul_assoc]; exact mul_le_mul_of_nonneg_left ht hB
  · rw [hcoeffAbs.of_norm.tsum_eq_add_tsum_ite 0]
    congr 1
    · rw [show coeff 0 = connectedScalar g U [e, f 0] from rfl]
      rw [show f 0 = e from bulkZeroImage Γ e]
    · exact (tsum_nonzero_images coeff).symm

end TiltedIsing.Impl.RG.Packet3

