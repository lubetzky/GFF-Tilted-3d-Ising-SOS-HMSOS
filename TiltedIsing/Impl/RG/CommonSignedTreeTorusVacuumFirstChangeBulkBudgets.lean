-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedOrdinaryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumUniformReserve
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Numerical budgets for the corrected bulk vacuum input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal

private abbrev BulkVacuumSourceTypes :=
  Σ l : Fin 2, Fin (l.val+1) → Fin 3

/-- Numerical relative sector bounds at the corrected scale control the
complete degree mass of the marked vacuum children. There are three
one-mark sectors and nine two-mark sectors. The actual ordered children
retain the field factorial and their colour mask. -/
theorem bulkVacuumRawChild_commonDegreeBudget_of_sectorBounds
    (U : SourceWord → Raw) (κ : ℝ) {ρ s Cgram sMax M₁ M₂ : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hg : 0 ≤ Cgram) (hscale : s ≤ sMax)
    (hρg : 8 * Real.sqrt Cgram ≤ ρ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h : ∀ {m : ℕ}, 0 < m → m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s) ∧
      (∑' z, correctionSectorRow U typ κ ρ s z) ≤ if m = 1 then M₁ else M₂) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
      Summable (fun n => (8 * Real.sqrt (Cgram * s))^(n+2) * B n) ∧
      (∑' n, (8 * Real.sqrt (Cgram * s))^(n+2) * B n) ≤ sMax^2 * (3*M₁ + 9*M₂) ∧
      ∀ r (owner : Fin 2 → Fin (r+1)) (d : SourceRGVacuumColorDatum (r+1))
        (i : Fin (r+1)) (_hi : i ∈ Finset.univ.image owner) (typ : Fin 2 → Fin 3),
        let row := bulkVacuumRawChild U κ s owner d i typ
        Summable row ∧
          (∑' z, row z) ≤ ((d.family.words i).length.factorial : ℝ) * B (d.degree i) := by
  let E (n : ℕ) := ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2)
  have hE (n : ℕ) : 0 < E n := by unfold E; positivity
  let mass (n : ℕ) (i : BulkVacuumSourceTypes) :=
    correctionRelativeSourceMass U (0 : Fin (n+2)) i.2 κ s
  have hMass (n i) (z) : 0 ≤ mass n i z := by
    unfold mass correctionRelativeSourceMass correctionRetainedWordWeight
    positivity
  let B (n : ℕ) := ∑ i : BulkVacuumSourceTypes, ∑' z, mass n i z
  have hM (i : BulkVacuumSourceTypes) :
      (∀ n, Summable (mass n i)) ∧ Summable (fun n => E n * ∑' z, mass n i z) ∧
      (∑' n, E n * ∑' z, mass n i z) ≤ if i.1.val = 0 then M₁ else M₂ := by
    obtain ⟨ha, hBound⟩ := h (by omega : 0 < i.1.val+1) (by omega) i.2
    have hF := (summable_sigma_of_nonneg (fun u : Σ n, CorrectionPositiveWord n (i.1.val+1) =>
      mul_nonneg (hE u.1).le (hMass u.1 i u.2))).mp ha
    have he (n : ℕ) : (∑' z : CorrectionPositiveWord n (i.1.val+1),
        correctionSectorRow U i.2 κ ρ s ⟨n,z⟩) = E n * ∑' z, mass n i z := by
      change (∑' z, E n * mass n i z) = _
      rw [tsum_mul_left]
    refine ⟨fun n => (summable_mul_left_iff (hE n).ne').mp (hF.1 n), hF.2.congr he, ?_⟩
    have htag : (i.1.val+1 = 1) ↔ i.1.val = 0 := by omega
    simpa only [ha.tsum_sigma, he, htag] using hBound
  have hS : Summable (fun n => E n * B n) := by
    simp only [B, Finset.mul_sum]
    exact summable_sum fun i _ => (hM i).2.1
  have hNorm (n : ℕ) : (ρ * Real.sqrt s)^(n+2) / s^2 = E n := by
    unfold E
    rw [← initialOutgoingEngineering_eq _ hs]
    simp only [mul_pow, div_eq_mul_inv]
    ring
  have hOne (n : ℕ) (i : BulkVacuumSourceTypes) : (∑' z, mass n i z) ≤ B n :=
    Finset.single_le_sum (f := fun k : BulkVacuumSourceTypes => ∑' z, mass n k z)
      (fun l _ => tsum_nonneg (hMass n l)) (Finset.mem_univ i)
  have hBudget (n f : ℕ) (hf : f = n+2) (pin : Fin f) (hpin : pin.val = 0)
      (l : ℕ) (hl₀ : 0 < l) (hl₂ : l ≤ 2) (types : Fin l → Fin 3) :
      Summable (correctionRelativeSourceMass U pin types κ s) ∧
        (∑' z, correctionRelativeSourceMass U pin types κ s z) ≤ B n := by
    subst f
    have he : pin = (0 : Fin (n+2)) := Fin.ext hpin
    subst pin
    have h12 : l = 1 ∨ l = 2 := by omega
    rcases h12 with rfl | rfl
    · let k : BulkVacuumSourceTypes := ⟨0,types⟩
      exact ⟨(hM k).1 n, hOne n k⟩
    · let k : BulkVacuumSourceTypes := ⟨1,types⟩
      exact ⟨(hM k).1 n, hOne n k⟩
  have hSumBounds : (∑' n, E n * B n) ≤ 3*M₁ + 9*M₂ := by
    unfold B
    simp only [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun i _ => (hM i).2.1)]
    refine (Finset.sum_le_sum fun i _ => (hM i).2.2).trans_eq ?_
    rw [Fintype.sum_sigma]
    norm_num [Fin.sum_univ_two, nsmul_eq_mul]
  have hp : 8 * Real.sqrt (Cgram * s) ≤ ρ * Real.sqrt s := by
    rw [Real.sqrt_mul hg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hρg (Real.sqrt_nonneg _)
  have hB (n : ℕ) : 0 ≤ B n :=
    Finset.sum_nonneg fun i _ => tsum_nonneg (hMass n i)
  have hle (n : ℕ) : (8 * Real.sqrt (Cgram * s))^(n+2) * B n ≤ s^2 * (E n * B n) := by
    rw [← hNorm]
    have he : s^2 * ((ρ * Real.sqrt s)^(n+2) / s^2 * B n) =
        (ρ * Real.sqrt s)^(n+2) * B n := by field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (hB n)
  have hDegree := (hS.mul_left (s^2)).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (hB n)) hle
  have hSize : (∑' n, (8 * Real.sqrt (Cgram * s))^(n+2) * B n) ≤
      sMax^2 * (3*M₁ + 9*M₂) := by
    refine (hDegree.tsum_le_tsum hle (hS.mul_left (s^2))).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul (pow_le_pow_left₀ hs.le hscale _) hSumBounds
      (tsum_nonneg fun n => mul_nonneg (hE n).le (hB n)) (by positivity)
  refine ⟨B, hB, hDegree, hSize, ?_⟩
  intro r owner d i hi typ row
  let I := {j : Fin 2 // owner j = i}
  have hcard₀ : 0 < Fintype.card I := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact Fintype.card_pos_iff.mpr ⟨⟨j,hj⟩⟩
  have hcard₂ : Fintype.card I ≤ 2 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : I → Fin 2) Subtype.val_injective
  let M (_ : ℕ) := B (d.degree i)
  apply bulkVacuumRawChild_relativeMass_le_of_orderedMass U κ hs owner d i typ M
  intro l types hl
  have h₀ : 0 < l := hl.symm ▸ hcard₀
  have h₂ : l ≤ 2 := hl.symm ▸ hcard₂
  exact hBudget (d.degree i) (d.family.words i).length (d.length i) _ rfl l h₀ h₂ types

/-- Choose the corrected ordinary cap and series margin using the outer
norm cap and a common bound on the actual native shell ratios. The
reserve limits the correction Gram ratio before taking a chart. -/
theorem physicalNativeUVBulkVacuum_ordinaryMargin_of_outerCaps
    {x₀ lam : ℝ} (hx₀ : 0 ≤ x₀)
    (hsmall : 2 * lam * (40*x₀) ≤ 1/2) :
    ∀ (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p) {κ ρ Ci Cg : ℝ}
      (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
        κ (infraredScale O.shell 0) Ci Cg),
    0 < ρ → (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt Cg/ρ) ≤ 1 →
    V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x₀ →
    (Ci/Cg) * x₀ ≤ 1 →
    ∀ Cline CGram Cpt : ℝ, max (Cpt/CGram) (Cline/CGram) ≤ lam →
      let W := physicalNativeUVBulkKernel O V
      let s := infraredScale (movingNativeChart O).shell 0
      W.FiniteAt κ ρ s ∧ (W.normAt κ ρ s).toReal ≤ 38*x₀ ∧
        1/2 ≤ 1 - 2 * max (Cpt/CGram) (Cline/CGram) * (40*x₀) := by
  intro O V κ ρ Ci Cg P hρ hreserve hV hCi Cline CGram Cpt hRatio W s
  have hτ₀ : 0 ≤ Real.sqrt Cg / ρ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hτ : Real.sqrt Cg / ρ ≤ 1/4 := by
    have hp := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1/2 : ℝ))
    linarith
  have hsq : (Real.sqrt Cg / ρ)^2 ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ hτ₀ hτ _
  have hcoef : 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt Cg / ρ)^2 ≤ 38 := by
    have hC : jetKernelOneStepSelfConstant ≤ 125 := by
      unfold jetKernelOneStepSelfConstant
      exact ciSup_le jetKernelOneStep_self_sequence_bound
    have hm := mul_le_mul_of_nonneg_right hC (sq_nonneg (Real.sqrt Cg / ρ))
    nlinarith
  have hn := physicalNativeUVBulkKernel_normAt_le_of_outerNorm O V P hρ hreserve hx₀ hV hCi
  have hBound : W.normAt κ ρ s ≤ ENNReal.ofReal (38*x₀) :=
    hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef hx₀))
  refine ⟨hBound.trans_lt ENNReal.ofReal_lt_top, ?_, ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio (by norm_num : (0:ℝ) ≤ 2))
      (show 0 ≤ 40*x₀ by positivity)
    linarith

/-- Apply the common bulk-image tail to the actual native cutoff
correction, with the numerical constants selected before the member,
torus and repeated edge. The marked input is measured on the
corrected ordered source sectors. Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalNativeUVBulkVacuum_repeatedImages_of_outerCaps_and_sectorBounds
    {κ H lo x₀ lam sMax M₁ M₂ : ℝ}
    (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) (hx₀ : 0 < x₀)
    (hsmall : 2 * lam * (40*x₀) ≤ 1/2) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
      (U₀ : SourceWord → Raw)
      (v : ℕ → JetFlowLocalVector) (l : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
      {ρ Ci Cg : ℝ}
      (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
        κ (infraredScale O.shell 0) Ci Cg),
    0 < ρ → (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt Cg/ρ) ≤ 1 →
    V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x₀ →
    (Ci/Cg) * x₀ ≤ 1 →
    let D := physicalKernelChart (movingNativeChart O) false
    let W := physicalNativeUVBulkKernel O V
    let u := D.generated W v 0
    let R₀ (w : PosWord) := physicalNativeUVBulkSource O U₀ (w.1 :: w.2)
    let U := D.sourceInput u R₀ l
    let g := D.pair u.1
    let s := infraredScale D.shell 0
    ∀ {Cline CGram Cpt : ℝ},
    JetKernelTreeShellControl g κ s Cline CGram →
    (∀ a b : JetLeg × Pt, ‖g.value a b‖ * jetKernelOneStepLineWeight κ s (a.2 - b.2) ≤
      Cpt * s ^ (1 + (a.1.2.order + b.1.2.order))) →
    0 ≤ Cpt → 8 * Real.sqrt CGram ≤ ρ → s ≤ sMax →
    max (Cpt/CGram) (Cline/CGram) ≤ lam →
    (∀ w t n α y, ‖U (w.map (fun a => (a.1 + selectedPatchFourierCoord t,a.2))) n α
      (fun j => y j + t)‖ = ‖U w n α y‖) →
    (∀ {m : ℕ}, 0 < m → m ≤ 2 → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow U typ κ ρ s) ∧
      (∑' z, correctionSectorRow U typ κ ρ s z) ≤ if m = 1 then M₁ else M₂) →
    ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ)*s →
    ∀ e : CoefficientRgEdge,
      let Γ := torusFirstStepModePeriodLattice T
      let word (γ : Γ) : SourceWord := [e, (repeatedSourceImageEquiv Γ e γ).val]
      let row (i : Γ × BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U (word i.1) i.2
      let coeff (γ : Γ) := connectedScalar g U (word γ)
      let Γ' := {γ : Γ // γ ≠ 0}
      let decay := Real.exp (-c * Real.sqrt ((T.scale : ℝ)*s))
      Summable (fun i => ‖row i‖) ∧ HasSum row (∑' γ, coeff γ) ∧
      Summable (fun γ => ‖coeff γ‖) ∧
      (∑' i : Γ' × BulkVacuumRowIndex 2, ‖row (i.1.val,i.2)‖) ≤ C * decay ∧
      (∑' γ : Γ', ‖coeff γ.val‖) ≤ C * decay ∧
      (∑' γ, coeff γ) = connectedScalar g U [e,e] + ∑' γ : Γ', coeff γ.val := by
  obtain ⟨C,c,hC,hc,hTail⟩ := bulkVacuum_repeatedImages_of_commonDegreeBudgets
    (x := 40*x₀) (q := 38*x₀) (M := sMax^2 * (3*M₁+9*M₂)) (η := 1/2)
    hκ hH hlo (by positivity) (by linarith) (by positivity) (by norm_num)
  refine ⟨C,c,hC,hc,?_⟩
  intro O V U₀ v l ρ Ci Cg P hρ hreserve hV hCi D W u R₀ U g s Cline CGram Cpt
    G hpoint hCpt hρg hscale hRatio hTranslate hSector T hT hSize e
  obtain ⟨hW,hNorm,hMargin⟩ :=
    physicalNativeUVBulkVacuum_ordinaryMargin_of_outerCaps hx₀.le hsmall
      O V P hρ hreserve hV hCi Cline CGram Cpt hRatio
  have hUzero : U [] = W.value := congrFun (physicalKernelChart_nativeSourceInput_zero O V U₀ v l) []
  obtain ⟨B,hB,hSumm,hCap,hChild⟩ :=
    bulkVacuumRawChild_commonDegreeBudget_of_sectorBounds U κ hρ G.scale_pos
      G.gram_pos.le hscale hρg hM₁ hM₂ (fun hm hm₂ => hSector hm hm₂)
  exact hTail g W U hUzero G hpoint hCpt hρ
    (by linarith [Real.sqrt_nonneg CGram]) hW hNorm hMargin hTranslate
    B hB hSumm hCap hChild T hT hSize e

end TiltedIsing.Impl.RG.Packet3

