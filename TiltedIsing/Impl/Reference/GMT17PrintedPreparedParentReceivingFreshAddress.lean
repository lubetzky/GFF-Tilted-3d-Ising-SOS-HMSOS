-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # Signed cancellation at each actual fresh fast-unary address -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal InnerProductSpace

private theorem freshOnePair_lowForm_eq_zero (D : InfraredShellData)
    (j : ℕ) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (w : ℂ)
    {q N : ℕ} (hq : q = 1) (hN : N = 2)
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + N)) (hn : 2 ≤ N)
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (T : ℝ) (hT : 0 < T)
    (φ : JetLowFamily (chartCellSamplingRadius D j) N)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue (Fin.cast hN.symm 0) l x‖)) :
    let K := preparedParentPrintedQuarticKernel D j w
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    (∀ u v, ‖g.value u v‖ ≤ T ^ 2) →
    Summable (fun v : {v : Fin (q + q + N) → JetLeg × Position //
      (v (Fin.natAdd (q + q) (Fin.cast hN.symm 0))).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value
        (jetKernelOneStepMaskedInput a mask (fun _ => K)) T (fun _ _ => 1) v.val) →
    (JetKernel.oneStepMaskedContraction g a hn heven mask (fun _ => K)).lowForm 0
      (fun i => φ (Fin.cast hN.symm i)) = 0 := by
  subst q N
  intro K g hcov hpin
  have hh := jetWick_output_wick_sum rfl a hn heven g mask (fun _ => K) T hT hcov φ hφ hpin
  rw [hh]
  have hzero (π : Equiv.Perm (Fin 2)) (ω : Equiv.Perm (Fin 1)) :
      (∑' v : Fin 4 → JetLeg × Position,
        jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask (fun _ => K)) ω v *
          ∏ i : Fin 2, φ.jetValue (π i) (v (Fin.natAdd 2 i)).1 (v (Fin.natAdd 2 i)).2) = 0 := by
    apply freshOnePair_wickTerm_tsum_eq_zero D j hj h hz w a mask ω π φ
    have hF := jetWickMatchingTerm_permutedLowForm_summable a heven g mask (fun _ => K) ω
      T hT hcov φ hφ π.symm hpin
    have hprod (v : Fin 4 → JetLeg × Position) :
        (∏ i : Fin 2, φ.jetValue i (v (Fin.natAdd 2 (π.symm i))).1
          (v (Fin.natAdd 2 (π.symm i))).2) =
          ∏ i : Fin 2, φ.jetValue (π i) (v (Fin.natAdd 2 i)).1 (v (Fin.natAdd 2 i)).2 := by
      let F (i : Fin 2) := φ.jetValue i (v (Fin.natAdd 2 (π.symm i))).1
        (v (Fin.natAdd 2 (π.symm i))).2
      simpa only [F, Function.comp_apply, Equiv.symm_apply_apply] using (Equiv.prod_comp π F).symm
    have hf' := hF.of_norm
    simp only [hprod] at hf'
    exact hf'
  simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- Every canonical fast-unary contraction of the sampled fresh
quartic is zero as a class on the producing shell's plateau. The
contraction keeps its own selection, colour mask and exterior signs. -/
theorem printedPreparedFreshSelf_lowEquivalent_zero (D : InfraredShellData)
    (j : ℕ) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ ≤ 1 / 2)
    (w : ℂ) (i : JetKernelOneStepCanonicalSelfIndex) :
    (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h)
      i (preparedParentPrintedQuarticKernel D j w)).LowEquivalent
        (chartCellSamplingRadius D j) (JetKernel.zero chartCellFermi) := by
  let C := chartTwoStartUnitCandidate D
  let g : JetKernelOneStepPairingData chartCellFermi := C.pair h
  let K := preparedParentPrintedQuarticKernel D j w
  let d := i.datum
  intro n φ hφ
  change (JetKernel.oneStepCanonicalSelf g i K).lowForm n φ =
    (JetKernel.zero chartCellFermi).lowForm n φ
  have zform : (JetKernel.zero chartCellFermi).lowForm n φ = 0 := by
    simp [JetKernel.lowForm, JetKernel.zero]
  rw [zform]
  by_cases hn : n = 0
  swap
  · have hv (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Position) :
      (JetKernel.oneStepCanonicalSelf g i K).value (n + 2) α x = 0 :=
      printedPreparedFreshSelf_value_zero_of_degree_ne D j h w i _ _ _ (Or.inl (by omega))
    change (JetKernel.oneStepCanonicalSelf g i K).lowForm n φ = 0
    simp [JetKernel.lowForm, hv]
  subst n
  by_cases hdeg : d.external = 2 ∧ d.pairs = 1
  swap
  · have hlen := jetKernelOneStep_single_word_length d.family
    change (d.family.words 0).length = d.pairs + d.pairs + d.external at hlen
    have hpair : 0 < d.pairs := i.pairs_pos
    have hret : 2 ≤ d.external := d.nonconstant
    have hd : (d.family.words 0).length ≠ 4 := by
      intro h
      exact hdeg ⟨by omega, by omega⟩
    have hv (α : Fin 2 → JetLeg) (x : Fin 2 → Position) :
      (JetKernel.oneStepCanonicalSelf g i K).value 2 α x = 0 :=
      printedPreparedFreshSelf_value_zero_of_degree_ne D j h w i _ _ _ (Or.inr hd)
    change (JetKernel.oneStepCanonicalSelf g i K).lowForm 0 φ = 0
    simp [JetKernel.lowForm, hv]
  obtain ⟨hN, hP⟩ := hdeg
  let s := infraredScale D j
  obtain ⟨c₁, cΓ, cap, _, _, hcap, hShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  obtain ⟨S⟩ := hShell (κ := 0) le_rfl hcap.le hj h hz
  let ζ : ℂ := 1 + KernelChart.z h
  have hζ : ζ ≠ 0 := by
    intro he
    have hz' : KernelChart.z h = -1 := by
      change 1 + KernelChart.z h = 0 at he
      linear_combination he
    rw [hz', norm_neg, norm_one] at hz
    norm_num at hz
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  have hs := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [C.rescale_oldUnitPair h hζ] at hs
  let G : JetKernelTreeShellControl g 0 s (2 * c₁) (2 * cΓ) := by
    simp only [zero_mul] at hs
    exact hs
  letI := G.normedGroup
  letI := G.innerSpace
  let b (ℓ : JetLeg) := Real.sqrt (2 * cΓ * s) * s ^ ℓ.2.order
  let T := 1 + ∑ ℓ, b ℓ
  have hb (ℓ) : 0 ≤ b ℓ := by
    exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  have hT : 0 < T := by
    have hsum : 0 ≤ ∑ ℓ : JetLeg, b ℓ := Finset.sum_nonneg (fun ℓ _ => hb ℓ)
    exact add_pos_of_pos_of_nonneg zero_lt_one hsum
  have hbT (ℓ) : b ℓ ≤ T := by
    have hh := Finset.single_le_sum (f := b) (fun ℓ _ => hb ℓ) (Finset.mem_univ ℓ)
    dsimp only [T]
    linarith
  have hcov (u v : JetLeg × Position) : ‖g.value u v‖ ≤ T ^ 2 := by
    rw [G.gram, sq]
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul ((G.left_bound u).trans (hbT u.1))
      ((G.right_bound v).trans (hbT v.1)) (norm_nonneg _) hT.le
  obtain ⟨M, cap', _, hcap', hbnd⟩ := preparedParentPrintedQuarticKernel_normAt_le
  have hK : K.FiniteAt 0 1 s :=
    (hbnd D j hj 0 1 hcap'.le w).trans_lt ENNReal.ofReal_lt_top
  have hpin := jetWickPhysical_pinned_majorant_summable d g G.left G.right 0 1 s
    (2 * c₁) (2 * cΓ) T zero_lt_one le_rfl G.scale_pos G.line_pos.le G.gram_pos
    hT.le G.gram G.left_bound G.right_bound G.line_summable G.line_bound
    (fun _ => K) (fun _ => hK)
  let ψ : JetLowFamily (chartCellSamplingRadius D j) d.external :=
    fun i => φ (Fin.cast hN i)
  have hcast (k : Fin 2) : Fin.cast hN (Fin.cast hN.symm k) = k := by simp
  have hψ (ℓ) : Summable (fun x => ‖ψ.jetValue (Fin.cast hN.symm 0) ℓ x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, hcast] using hφ ℓ
  have heven (i : Fin 1) : Even (d.family.words i).length :=
    (d.length i).symm ▸ d.even i
  have H := freshOnePair_lowForm_eq_zero D j hj h (hz.trans_lt (by norm_num)) w
    hP hN d.family d.nonconstant heven d.mask T hT ψ hψ hcov hpin
  change (JetKernel.oneStepMaskedContraction g d.family d.nonconstant heven d.mask
    (fun _ => K)).lowForm 0 (fun i => ψ (Fin.cast hN.symm i)) = 0 at H
  change (JetKernel.oneStepMaskedContraction g d.family d.nonconstant heven d.mask
    (fun _ => K)).lowForm 0 φ = 0
  simpa only [ψ, hcast] using H

/-- In the actual output of the receiving family, every fast-unary
address of the freshly inserted quartic evaluates to zero on the
next shell's common slow packets. -/
theorem printedPreparedFreshSelf_contract_lowForm_eq_zero
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j)
    (hz : ‖KernelChart.z h‖ ≤ 1 / 2) (w : ℂ)
    (R : KernelRoots chartCellFermi) (i : JetKernelOneStepCanonicalSelfIndex)
    (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) :
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let U := R.insert (preparedParentPrintedQuarticKernel D j w)
    let O := U.contract g
    (O.term (.inr (.inl (i, .inl ())))).lowForm (2 * d) (preparedParentCellProbe D q) = 0 := by
  intro g U O
  have hr : chartCellSamplingRadius D (j + 1) ≤ chartCellSamplingRadius D j := by
    unfold chartCellSamplingRadius
    rw [infraredScale_succ D j, max_eq_left hj, max_eq_left (by omega : 1 ≤ j + 1), pow_succ]
    apply max_le_max
    · linarith [show 0 < infraredScale D j from div_pos D.dStar.property (by positivity)]
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [show (0 : ℝ) < 2 ^ j by positivity])
  have hzero := ((printedPreparedFreshSelf_lowEquivalent_zero D j hj h hz w i).mono hr)
    (2 * d) (preparedParentCellProbe D q) (preparedParentCellProbe_summableFirst D (by omega) q)
  change (JetKernel.oneStepCanonicalSelf g i (preparedParentPrintedQuarticKernel D j w)).lowForm
    (2 * d) (preparedParentCellProbe D q) = 0
  have h0 : (JetKernel.zero chartCellFermi).lowForm (2 * d) (preparedParentCellProbe D q) = 0 := by
    simp [JetKernel.lowForm, JetKernel.zero]
  exact hzero.trans h0

end TiltedIsing.Impl.Reference.GMT17Printed
