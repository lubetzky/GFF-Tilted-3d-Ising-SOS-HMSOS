-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticPairing
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticChargePairing
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTest
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticStencil
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # The printed two-leg subtraction on arbitrary shell-one packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory Filter
open scoped ENNReal Topology

private theorem quadratic_lowForm_eq_zero_of_values (D : InfraredShellData)
    (K : JetKernel chartCellFermi) (q : Probe 1 2)
    (hK : ∀ (m : Fin 2 → JetMultiIndex) x, K.value 2 (fun i => (q.color i, m i)) x = 0) :
    K.lowForm 0 (preparedParentCellProbe D q) = 0 := by
  let φ (i : Fin 2) := preparedParentCellPacket D (q.packet i) (q.color i)
  have hForm : K.lowForm 0 (preparedParentCellProbe D q) =
      K.lowForm 0 (jetLowSelectLabels q.color φ) := by
    simp only [φ, K.lowForm_eq_sum_jetSectors, JetKernel.sectorForm,
      preparedParentCellProbe_select_value D q]
  rw [hForm, K.lowForm_selectLabels]
  simp [hK]

private theorem quadratic_stencil_lowForm_eq_zero (D : InfraredShellData)
    (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) (q : Probe 1 2)
    (h : ∀ w : Fin 2, q.color ≠ jetQuadraticLabels w ∧
      q.color ≠ jetQuadraticLabels w ∘ Equiv.swap 0 1) :
    (preparedParentPrintedQuadraticStencil D 1 c v).lowForm 0 (preparedParentCellProbe D q) = 0 := by
  apply quadratic_lowForm_eq_zero_of_values
  intro m x
  unfold preparedParentPrintedQuadraticStencil preparedParentQuadraticRow
  change jetAntisymmetrize _ 2 (fun i => (q.color i, m i)) x = 0
  unfold jetAntisymmetrize
  have hcases : ∀ π : Equiv.Perm (Fin 2), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  have hz (π : Equiv.Perm (Fin 2)) (w : Fin 2) :
      (fun i => (q.color i, m i)) ∘ π ≠ jetQuadraticWord w JetMultiIndex.zero := by
    intro hπ
    have hc : q.color = jetQuadraticLabels w ∘ π.symm := by
      funext i
      have hh := congrArg Prod.fst (congrFun hπ (π.symm i))
      have hv (j : Fin 2) : (jetQuadraticWord w JetMultiIndex.zero j).1 = jetQuadraticLabels w j := by
        fin_cases j <;> rfl
      simpa only [Function.comp_apply, π.apply_symm_apply, hv] using hh
    rcases hcases π with rfl | rfl
    · apply (h w).1
      funext i
      exact congrFun hc i
    · exact (h w).2 (by simpa using hc)
  simp only [jetRestoreRelative]
  simp [hz]

private theorem quadratic_conserving_tuple (p : FreeMomenta 1) :
    conservingMomenta p = ![-p 0, p 0] := by
  funext i
  fin_cases i <;> simp [conservingMomenta]

private theorem quadratic_charge_density_continuous
    (α : Fin 2 → Fin 4) (F : (Fin 2 → Fin 4) → (Fin 2 → Momentum) → ℂ)
    (hF : ∀ γ, Continuous (F γ)) :
    Continuous (preparedParentChargeDensity α F ∘ conservingMomenta : FreeMomenta 1 → ℂ) := by
  apply Continuous.comp _ continuous_conservingTuple
  unfold preparedParentChargeDensity
  apply continuous_finsetSum
  intro γ _
  split_ifs
  · apply (hF γ).mul
    apply continuous_finsetProd
    intro i _
    unfold positionCharacter
    fun_prop
  · exact continuous_const

private theorem wordSymbol_quadratic_flip (f : Fin 2 → PlaneField) (c : Fin 4) (p : Momentum) :
    wordSymbol f (fun _ => c) ![-(-p), -p] = -wordSymbol f (fun _ => c) ![-p, p] := by
  unfold wordSymbol
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
  ring

private theorem bareQuadratic_symbol_flip (a : ℝ) (e : BareEndpoint) (c : Fin 4) (p : Momentum) :
    topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i)
      0 (fun _ => c) ![-(-p), -p] =
      -topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i)
        0 (fun _ => c) ![-p, p] := by
  simp only [printedBareUnaryTopSymbol, wordSymbol_quadratic_flip, mul_neg, Finset.sum_neg_distrib]

private theorem wordsQuadratic_symbol_flip (P : TreeWords) (c : Fin 4) (p : Momentum) :
    P.symbol 0 (fun _ => c) ![-(-p), -p] = -P.symbol 0 (fun _ => c) ![-p, p] := by
  induction P with
  | nil => simp [TreeWords.symbol]
  | cons M P ih =>
    rw [← List.singleton_append, TreeWords.symbol_append_eq, TreeWords.symbol_append_eq, ih]
    by_cases h : M.1 = 0
    · obtain ⟨d, M⟩ := M
      change d = 0 at h
      subst d
      have hw := wordSymbol_quadratic_flip M.field c p
      simp only [neg_neg] at hw
      simp [TreeWords.symbol, hw, add_comm]
    · simp [TreeWords.symbol, h]

private abbrev quadraticSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def quadraticSwapProbe (q : Probe 1 2) : Probe 1 2 :=
  ⟨q.color ∘ quadraticSwap, q.packet ∘ quadraticSwap⟩

private theorem quadraticSwap_cellProbe (D : InfraredShellData) (q : Probe 1 2) :
    preparedParentCellProbe D (quadraticSwapProbe q) = fun i => preparedParentCellProbe D q (quadraticSwap i) := rfl

private theorem quadraticChargePairing_swap (q : Probe 1 2)
    (F : (Fin 2 → Fin 4) → (Fin 2 → Momentum) → ℂ) (hF : ∀ γ, Continuous (F γ))
    (hodd : ∀ (c : Fin 4) (p : Momentum), F (fun _ => c) ![-(-p), -p] = -F (fun _ => c) ![-p,p]) :
    (∑ γ, torusPairing (preparedParentChargeProbe (quadraticSwapProbe q) γ) (F γ)) =
      -(∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) := by
  rw [preparedParent_chargeQuadratic_conservingPairing _ _ hF,
    preparedParent_chargeQuadratic_conservingPairing _ _ hF]
  unfold conservingPairing
  rw [← mul_neg, ← integral_neg]
  congr 1
  rw [← integral_neg_eq_self
    (fun p => (preparedParentChargeDensity (quadraticSwapProbe q).color F ∘ conservingMomenta) p *
      conservingWeight (quadraticSwapProbe q) p) volume]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.comp_apply, quadratic_conserving_tuple, Pi.neg_apply,
    preparedParentChargeDensity_quadratic_conserving, quadraticSwapProbe,
    Equiv.swap_apply_left, Equiv.swap_apply_right, hodd]
  have hχ : positionCharacter (-p 0) (chartCellSite (q.color 0) 0 - chartCellSite (q.color 1) 0) =
      positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) := by
    simp only [char_sub_position, neg_neg, mul_comm]
  rw [hχ]
  have hW : conservingWeight (quadraticSwapProbe q) (-p) = conservingWeight q p := by
    simp [conservingWeight, Fin.prod_univ_two, quadratic_conserving_tuple, quadraticSwapProbe, mul_comm]
  dsimp only [quadraticSwapProbe] at hW
  rw [hW]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, mul_comm (chartMajoranaInverseEntry _ (q.color 1))
    (chartMajoranaInverseEntry _ (q.color 0))]

private theorem bareQuadratic_equalCharge_sine_eq_zero
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (α : Fin 2 → Fin 4)
    (hα : ¬ InfraredBalancedLabels α)
    (hRaw : ∀ q : Probe 1 2, (∑ i : PrintedPreparedBareUnarySector e 0,
      ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm 0
        (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0 γ)) :
    let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
    let g (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    ∀ p : Momentum,
      (∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
        printedQuadraticSineJet (g c) p) = 0 := by
  intro F g p
  let G (k : Momentum) := ∑ c : Fin 4,
    (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) * g c k
  let V (q : Probe 1 2) := ∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)
  have hV (q : Probe 1 2) (hc : q.color = α) : V q = 0 := by
    have h := hRaw q
    change _ = printedPreparedFibreFactor 2 * V q at h
    have hz (i : PrintedPreparedBareUnarySector e 0) :
        ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm 0
          (preparedParentCellProbe D q) = 0 := by
      apply quadratic_lowForm_eq_zero_of_values
      intro m x
      exact JetKernel.support _ 2 _ (fun hh => hα (hc ▸ hh.2.2)) x
    simp only [hz, Finset.sum_const_zero, printedPreparedFibreFactor_two] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have hNative : HasConservingGerm V α (preparedParentChargeDensity α F ∘ conservingMomenta) :=
    preparedParent_charge_hasConservingGerm α F (continuous_topPlacementFastSymbol a _ _ 0)
  have hZero : HasConservingGerm V α (fun _ => 0) :=
    ⟨1, zero_lt_one, continuousOn_const, fun q hq _ => by simp [hV q hq, conservingPairing]⟩
  let L : Momentum → FreeMomenta 1 := fun k _ => k
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    have hc : Continuous L := continuous_pi fun _ => continuous_id
    exact hc.continuousAt
  have hgerm : G =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [(hNative.eventuallyEq hZero).comp_tendsto hL] with k hk
    change preparedParentChargeDensity α F (conservingMomenta (L k)) = 0 at hk
    rw [quadratic_conserving_tuple, preparedParentChargeDensity_quadratic_conserving] at hk
    exact (mul_eq_zero.mp hk).resolve_left (Complex.exp_ne_zero _)
  have hx : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 0) (𝓝 (0 : Momentum)) :=
    (show ContinuousAt (fun t : ℝ => (t, (0 : ℝ))) 0 by fun_prop)
  have hy : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 (0 : Momentum)) :=
    (show ContinuousAt (fun t : ℝ => ((0 : ℝ), t)) 0 by fun_prop)
  have hz : printedQuadraticSineJet G p = 0 := by
    have h₁ := (hgerm.comp_tendsto hx).deriv_eq
    have h₂ := (hgerm.comp_tendsto hy).deriv_eq
    simpa [printedQuadraticSineJet, Function.comp_def, deriv_const] using
      congrArg₂ (fun x y : ℂ => x * (Real.sin p.1 : ℂ) + y * (Real.sin p.2 : ℂ)) h₁ h₂
  have hdiff (c : Fin 4) : DifferentiableAt ℝ (fun t : ℝ => g c (t, 0)) 0 ∧
      DifferentiableAt ℝ (fun t : ℝ => g c (0, t)) 0 := by
    have hc := bareQuadratic_symbol_differentiable a e c
    exact ⟨(hc.comp (by fun_prop)).differentiableAt, (hc.comp (by fun_prop)).differentiableAt⟩
  have hsum : printedQuadraticSineJet G p =
      ∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
        printedQuadraticSineJet (g c) p := by
    unfold G
    rw [quadraticSineJet_sum Finset.univ _ (fun c _ => ⟨(hdiff c).1.const_mul _, (hdiff c).2.const_mul _⟩)]
    apply Finset.sum_congr rfl
    intro c _
    exact quadraticSineJet_mul _ _ (hdiff c) _
  exact hsum.symm.trans hz

private theorem bareQuadratic_subtraction_pairing (a w z : ℝ)
    (e : BareEndpoint) (he : 0 < e.degree)
    (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (q : Probe 1 2) :
    let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
    let P : TreeWords := (ShellTree.words a 0 (fun _ => (w, 0)) ⟨0, fun _ => e⟩ 0 s).flatMap (prepareWord z)
    let g (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    rescaleEven z 0 * (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
      (∑ γ, torusPairing (preparedParentChargeProbe q γ) (P.symbol 0 γ)) =
      rescaleEven z 0 * conservingPairing q (fun p =>
        positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) *
          ∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
            printedQuadraticSineJet (g c) (p 0)) := by
  intro F P g
  have hF : ∀ γ, Continuous (F γ) := continuous_topPlacementFastSymbol a _ _ 0
  rw [preparedParent_chargeQuadratic_conservingPairing _ _ hF,
    preparedParent_chargeQuadratic_conservingPairing _ _ (P.continuous_symbol 0)]
  let A := preparedParentChargeDensity q.color F ∘ conservingMomenta
  let B := preparedParentChargeDensity q.color (P.symbol 0) ∘ conservingMomenta
  let C (p : FreeMomenta 1) :=
    positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) *
      ∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
        printedQuadraticSineJet (g c) (p 0)
  let ζ := rescaleEven z 0
  have hB (p : FreeMomenta 1) : ζ * A p - B p = ζ * C p := by
    dsimp only [A, B, C, Function.comp_apply]
    rw [quadratic_conserving_tuple, preparedParentChargeDensity_quadratic_conserving,
      preparedParentChargeDensity_quadratic_conserving]
    have hP (c : Fin 4) : P.symbol 0 (fun _ => c) ![-p 0,p 0] =
        ζ * (g c (p 0) - printedQuadraticSineJet (g c) (p 0)) :=
      printedPreparedBare_unaryPreparedQuadratic_symbol a w z e he s c (p 0)
    let d (c : Fin 4) := chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)
    have hmul (c : Fin 4) : d c * (ζ * (g c (p 0) - printedQuadraticSineJet (g c) (p 0))) =
        ζ * (d c * g c (p 0) - d c * printedQuadraticSineJet (g c) (p 0)) := by ring
    have hSum : (∑ c : Fin 4, d c * P.symbol 0 (fun _ => c) ![-p 0,p 0]) =
        ζ * ((∑ c, d c * g c (p 0)) - ∑ c, d c * printedQuadraticSineJet (g c) (p 0)) := by
      calc
        _ = ∑ c : Fin 4, ζ * (d c * g c (p 0) - d c * printedQuadraticSineJet (g c) (p 0)) := by
          apply Finset.sum_congr rfl
          intro c _
          rw [hP]
          exact hmul c
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    let χ := positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0)
    change ζ * (χ * ∑ c, d c * g c (p 0)) -
      χ * (∑ c : Fin 4, d c * P.symbol 0 (fun _ => c) ![-p 0,p 0]) =
        ζ * (χ * ∑ c : Fin 4, d c * printedQuadraticSineJet (g c) (p 0))
    rw [hSum]
    ring
  have hAint := integrable_quadraticConservingTest q A (quadratic_charge_density_continuous _ _ hF)
  have hBint := integrable_quadraticConservingTest q B (quadratic_charge_density_continuous _ _ (P.continuous_symbol 0))
  change ζ * conservingPairing q A - conservingPairing q B = ζ * conservingPairing q C
  unfold conservingPairing
  have hmul (p : FreeMomenta 1) :
      ζ * (A p * conservingWeight q p) - B p * conservingWeight q p =
        ζ * (C p * conservingWeight q p) := by
    simpa only [sub_mul, mul_assoc] using congrArg (· * conservingWeight q p) (hB p)
  have hInt := integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hmul)
  rw [integral_sub (hAint.const_mul _) hBint, integral_const_mul, integral_const_mul] at hInt
  linear_combination (((2 * Real.pi : ℝ) : ℂ) ^ (2 * 1))⁻¹ * hInt

private theorem quadraticInverse_mul_eq_zero_of_cross (α : Fin 2 → Fin 4)
    (hf : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1)) (c : Fin 4) :
    chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1) = 0 := by
  unfold chartMajoranaInverseEntry chartMajoranaEntry
  have hf' : (infraredLabelFlavor (α 0)).val ≠ (infraredLabelFlavor (α 1)).val :=
    fun he => hf (Fin.ext he)
  split_ifs <;> simp_all

private theorem quadratic_sine_sum_eq_zero_of_other_labels
    (D : InfraredShellData) (a : ℝ) (e : BareEndpoint) (α : Fin 2 → Fin 4)
    (h : ∀ w : Fin 2, α ≠ jetQuadraticLabels w ∧ α ≠ jetQuadraticLabels w ∘ quadraticSwap)
    (hRaw : ∀ q : Probe 1 2, (∑ i : PrintedPreparedBareUnarySector e 0,
      ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).lowForm 0
        (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0 γ)) :
    let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
    ∀ p : Momentum, (∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
        printedQuadraticSineJet (fun k => F (fun _ => c) ![-k,k]) p) = 0 := by
  intro F p
  by_cases hb : InfraredBalancedLabels α
  · by_cases hf : infraredLabelFlavor (α 0) = infraredLabelFlavor (α 1)
    · have hn : ¬ jetCrossQuadratic (fun i => (α i, JetMultiIndex.zero)) := by
        intro hh
        apply hh.2
        intro i j
        fin_cases i <;> fin_cases j
        · rfl
        · exact hf
        · exact hf.symm
        · rfl
      rcases jetQuadratic_balanced_not_cross_cases α hb hn with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact False.elim ((h w).1 hw)
      · apply False.elim
        apply (h w).2
        refine hw.trans ?_
        funext i
        fin_cases i <;> rfl
    · simp only [quadraticInverse_mul_eq_zero_of_cross α hf, zero_mul, Finset.sum_const_zero]
  · exact bareQuadratic_equalCharge_sine_eq_zero D a e α hb hRaw p

/-- The two-leg stencil on the aggregate raw unary contour agrees with the
full printed subtraction on every shell-one packet, including reversed
orders and the suppressed charge sectors. -/
theorem printedPreparedBare_unaryQuadratic_stencil_pairing_all (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w₀ : ℝ), |a| < r → ∀ (e : BareEndpoint), 0 < e.degree →
      ∀ (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (q : Probe 1 2),
      let K := printedPreparedBareRawQuadratic D a e
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope
      let P : TreeWords := (ShellTree.words a 0 (fun _ => (w₀, 0)) ⟨0, fun _ => e⟩ 0 s).flatMap (prepareWord 0)
      let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
      J.lowForm 0 (preparedParentCellProbe D q) = printedPreparedFibreFactor 2 *
        ((∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
          ∑ γ, torusPairing (preparedParentChargeProbe q γ) (P.symbol 0 γ)) := by
  obtain ⟨r₀, hr₀, hOrdered⟩ := printedPreparedBare_unaryQuadratic_stencil_pairing D
  obtain ⟨r₁, hr₁, hRaw⟩ := printedPreparedBare_sum_lowerSector_printedFast D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a w₀ ha e he s q K t v J P F
  have hord (w : Fin 2) (q' : Probe 1 2) (hq' : q'.color = jetQuadraticLabels w) :=
    hOrdered a w₀ (ha.trans_le (min_le_left _ _)) e he s w q' hq'
  by_cases h : ∃ w, q.color = jetQuadraticLabels w
  · obtain ⟨w, hw⟩ := h
    exact hord w q hw
  by_cases hs : ∃ w, q.color = jetQuadraticLabels w ∘ quadraticSwap
  · obtain ⟨w, hw⟩ := hs
    have hq' : (quadraticSwapProbe q).color = jetQuadraticLabels w := by
      funext i
      change q.color (quadraticSwap i) = _
      rw [hw]
      simp [quadraticSwap]
    have hflip := hord w (quadraticSwapProbe q) hq'
    change J.lowForm 0 (preparedParentCellProbe D (quadraticSwapProbe q)) =
      printedPreparedFibreFactor 2 *
        ((∑ γ, torusPairing (preparedParentChargeProbe (quadraticSwapProbe q) γ) (F γ)) -
          ∑ γ, torusPairing (preparedParentChargeProbe (quadraticSwapProbe q) γ) (P.symbol 0 γ)) at hflip
    rw [quadraticSwap_cellProbe, J.lowForm_permute,
      quadraticChargePairing_swap q F (continuous_topPlacementFastSymbol a _ _ 0) (bareQuadratic_symbol_flip a e),
      quadraticChargePairing_swap q _ (P.continuous_symbol 0) (wordsQuadratic_symbol_flip P)] at hflip
    have hs : (Equiv.Perm.sign quadraticSwap : ℂ) = -1 := by
      simp [quadraticSwap]
    rw [hs] at hflip
    linear_combination -hflip
  have hz₁ := quadratic_stencil_lowForm_eq_zero D (fun b => (t : ℂ) * v.nu b) v.slope q
    (fun w => ⟨fun hw => h ⟨w, hw⟩, fun hw => hs ⟨w, hw⟩⟩)
  change J.lowForm 0 (preparedParentCellProbe D q) = 0 at hz₁
  rw [hz₁]
  apply (mul_eq_zero_of_right _ ?_).symm
  have hSub := bareQuadratic_subtraction_pairing a w₀ 0 e he s q
  simp only [rescaleEven, add_zero, inv_one, one_pow, Complex.ofReal_one, one_mul] at hSub
  change (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
      (∑ γ, torusPairing (preparedParentChargeProbe q γ) (P.symbol 0 γ)) = _ at hSub
  rw [hSub]
  unfold conservingPairing
  have hz₂ (p : FreeMomenta 1) :
      (∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
        printedQuadraticSineJet (fun k => F (fun _ => c) ![-k,k]) (p 0)) = 0 := by
    exact quadratic_sine_sum_eq_zero_of_other_labels D a e q.color
      (fun w => ⟨fun hw => h ⟨w, hw⟩, fun hw => hs ⟨w, hw⟩⟩)
      (hRaw a (ha.trans_le (min_le_right _ _)) e 0 he) (p 0)
  have hzero (p : FreeMomenta 1) :
      positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) *
        (∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
          printedQuadraticSineJet (fun k => F (fun _ => c) ![-k,k]) (p 0)) *
          conservingWeight q p = 0 := by rw [hz₂, mul_zero, zero_mul]
  calc
    _ = (((2 * Real.pi : ℝ) : ℂ) ^ (2 * 1))⁻¹ * ∫ _ : FreeMomenta 1, (0 : ℂ) := by
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall hzero)
    _ = _ := by simp

private theorem quadratic_stencil_smul (D : InfraredShellData) (k : ℕ)
    (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) (b : ℂ) :
    preparedParentPrintedQuadraticStencil D k (fun w => b * c w) (fun w e => b * v w e) =
      (preparedParentPrintedQuadraticStencil D k c v).smul b := by
  unfold preparedParentPrintedQuadraticStencil preparedParentQuadraticRow
  rw [← JetKernel.ofRelative_smul]
  congr 1
  funext d a x
  rcases d with _ | _ | d
  · exact (mul_zero b).symm
  · let C (w : Fin 2) := preparedParentCarryRow (chartCellSamplingRadius D k)
        preparedParentCarryWhiteOffset (-x.val 1)
    change (∑ w : Fin 2, if a = jetQuadraticWord w JetMultiIndex.zero then
      2 * (b * c w * C w + preparedParentPrintedSineRow
        (b * v w 0 + b * v w 1 - Complex.I * (b * c w)) (b * v w 0 - b * v w 1) (x.val 1))
      else 0) = b * ∑ w : Fin 2, if a = jetQuadraticWord w JetMultiIndex.zero then
        2 * (c w * C w + preparedParentPrintedSineRow (v w 0 + v w 1 - Complex.I * c w)
          (v w 0 - v w 1) (x.val 1)) else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs
    · unfold preparedParentPrintedSineRow
      ring
    · ring
  · exact (mul_zero b).symm

private theorem normalizedQuadratic_stencil_eq_smul (D : InfraredShellData) (k : ℕ)
    (K : JetKernel chartCellFermi) (ζ : ℂ) (t : ℝ) :
    let v := (K.normalize ζ).localReadout t
    let u := K.localReadout t
    preparedParentPrintedQuadraticStencil D k (fun w => (t : ℂ) * v.nu w) v.slope =
      (preparedParentPrintedQuadraticStencil D k (fun w => (t : ℂ) * u.nu w) u.slope).smul ζ⁻¹ := by
  intro v u
  have h := K.localReadout_normalize ζ t
  have hν (w : Fin 2) : (t : ℂ) * v.nu w = ζ⁻¹ * ((t : ℂ) * u.nu w) := by
    have hν := congrArg (fun x => x.1 w) h
    change v.nu w = ζ⁻¹ * u.nu w at hν
    rw [hν]
    ring
  have hv (w i : Fin 2) : v.slope w i = ζ⁻¹ * u.slope w i :=
    congrArg (fun x => x.2.1 w i) h
  rw [funext hν, funext fun w => funext (hv w)]
  exact quadratic_stencil_smul D k _ _ _

/-- At any prescribed ratio the physical sine subtraction and the chart
stencil acquire the same single inverse field factor in degree two. -/
theorem printedPreparedBare_unaryQuadratic_normalized_stencil_pairing (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w₀ z : ℝ), |a| < r → ∀ (e : BareEndpoint), 0 < e.degree →
      ∀ (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (q : Probe 1 2),
      let K := (printedPreparedBareRawQuadratic D a e).normalize (1 + (z : ℂ))
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope
      let P : TreeWords := (ShellTree.words a 0 (fun _ => (w₀, 0)) ⟨0, fun _ => e⟩ 0 s).flatMap (prepareWord z)
      let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
      J.lowForm 0 (preparedParentCellProbe D q) = printedPreparedFibreFactor 2 *
        (rescaleEven z 0 * (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
          ∑ γ, torusPairing (preparedParentChargeProbe q γ) (P.symbol 0 γ)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedBare_unaryQuadratic_stencil_pairing_all D
  refine ⟨r, hr, ?_⟩
  intro a w₀ z ha e he s q K t v J P F
  have hJ := normalizedQuadratic_stencil_eq_smul D 1 (printedPreparedBareRawQuadratic D a e)
    (1 + (z : ℂ)) t
  change J = _ at hJ
  rw [hJ, JetKernel.lowForm_smul, H a w₀ ha e he s q]
  have hzero := bareQuadratic_subtraction_pairing a w₀ 0 e he s q
  have hz := bareQuadratic_subtraction_pairing a w₀ z e he s q
  have hres : rescaleEven z 0 = (1 + (z : ℂ))⁻¹ := by simp [rescaleEven, Complex.ofReal_add]
  simp only [rescaleEven, add_zero, inv_one, one_pow, Complex.ofReal_one, one_mul] at hzero
  rw [hres] at hz ⊢
  rw [hzero, hz]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
