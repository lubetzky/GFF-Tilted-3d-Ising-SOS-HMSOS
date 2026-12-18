-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticPairing
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import Mathlib.Tactic

/-! # The shell-one two-leg branch on every receiving packet -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory Filter
open scoped ENNReal Topology

private theorem topPlacement_quadratic_flip (a : ℝ) (τ : ShellTree 0) (c : Fin 4) (p : Momentum) :
    printedPreparedTopPlacementSymbol a τ 0 (fun _ => c) ![-(-p), -p] =
      -printedPreparedTopPlacementSymbol a τ 0 (fun _ => c) ![-p,p] := by
  unfold printedPreparedTopPlacementSymbol
  rw [← tsum_neg]
  refine tsum_congr fun (i : τ.Positions 0) => ?_
  exact wordsQuadratic_symbol_flip (τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 i) c p

private theorem topPrepared_quadratic_flip (a z : ℝ) (τ : ShellTree 0) (c : Fin 4) (p : Momentum) :
    printedPreparedTopPreparedQuadraticSymbol a z τ (fun _ => c) ![-(-p), -p] =
      -printedPreparedTopPreparedQuadraticSymbol a z τ (fun _ => c) ![-p,p] := by
  unfold printedPreparedTopPreparedQuadraticSymbol
  rw [← tsum_neg]
  refine tsum_congr fun (i : τ.Positions 0) => ?_
  exact wordsQuadratic_symbol_flip
    ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 i).flatMap (prepareWord z)) c p

private theorem branchQuadratic_equalCharge_sine_eq_zero
    (D : InfraredShellData) (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (α : Fin 2 → Fin 4)
    (hα : ¬ InfraredBalancedLabels α)
    (hRaw : ∀ q : Probe 1 2,
      letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
      (∑ i : PrintedPreparedBareBranchSector children 0,
        ((printedPreparedTopOutput D a).term (.inr (.inr ⟨k, i.val, children⟩))).lowForm 0
          (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (printedPreparedTopPlacementSymbol a ⟨k + 1, children⟩ 0 γ)) :
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let F := printedPreparedTopPlacementSymbol a τ 0
    let g (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    ∀ p : Momentum,
      (∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
        printedQuadraticSineJet (g c) p) = 0 := by
  intro τ F g p
  let G (k : Momentum) := ∑ c : Fin 4,
    (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) * g c k
  let V (q : Probe 1 2) := ∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)
  have hV (q : Probe 1 2) (hc : q.color = α) : V q = 0 := by
    have h := hRaw q
    change _ = printedPreparedFibreFactor 2 * V q at h
    have hz (i : PrintedPreparedBareBranchSector children 0) :
        ((printedPreparedTopOutput D a).term (.inr (.inr ⟨k, i.val, children⟩))).lowForm 0
          (preparedParentCellProbe D q) = 0 := by
      apply quadratic_lowForm_eq_zero_of_values
      intro m x
      exact JetKernel.support _ 2 _ (fun hh => hα (hc ▸ hh.2.2)) x
    simp only [hz, Finset.sum_const_zero, printedPreparedFibreFactor_two] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have hNative : HasConservingGerm V α (preparedParentChargeDensity α F ∘ conservingMomenta) :=
    preparedParent_charge_hasConservingGerm α F (continuous_printedPreparedTopPlacementSymbol a τ 0)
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
    have hc := (printedPreparedTopPlacementSymbol_quadratic_sineJet a τ c).1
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

private theorem branchQuadratic_subtraction_pairing (a z : ℝ)
    (τ : ShellTree 0) (q : Probe 1 2) :
    let F := printedPreparedTopPlacementSymbol a τ 0
    let P := printedPreparedTopPreparedQuadraticSymbol a z τ
    let g (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    rescaleEven z 0 * (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
      (∑ γ, torusPairing (preparedParentChargeProbe q γ) (P γ)) =
      rescaleEven z 0 * conservingPairing q (fun p =>
        positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) *
          ∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
            printedQuadraticSineJet (g c) (p 0)) := by
  intro F P g
  have hF : ∀ γ, Continuous (F γ) := continuous_printedPreparedTopPlacementSymbol a τ 0
  rw [preparedParent_chargeQuadratic_conservingPairing _ _ hF,
    preparedParent_chargeQuadratic_conservingPairing _ _ (continuous_printedPreparedTopPreparedQuadraticSymbol a z τ)]
  let A := preparedParentChargeDensity q.color F ∘ conservingMomenta
  let B := preparedParentChargeDensity q.color P ∘ conservingMomenta
  let C (p : FreeMomenta 1) :=
    positionCharacter (p 0) (chartCellSite (q.color 1) 0 - chartCellSite (q.color 0) 0) *
      ∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
        printedQuadraticSineJet (g c) (p 0)
  let ζ := rescaleEven z 0
  have hB (p : FreeMomenta 1) : ζ * A p - B p = ζ * C p := by
    dsimp only [A, B, C, Function.comp_apply]
    rw [quadratic_conserving_tuple, preparedParentChargeDensity_quadratic_conserving,
      preparedParentChargeDensity_quadratic_conserving]
    have hP (c : Fin 4) : P (fun _ => c) ![-p 0,p 0] =
        ζ * (g c (p 0) - printedQuadraticSineJet (g c) (p 0)) :=
      printedPreparedTopPlacementSymbol_prepared_quadratic a z τ c (p 0)
    let d (c : Fin 4) := chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)
    have hmul (c : Fin 4) : d c * (ζ * (g c (p 0) - printedQuadraticSineJet (g c) (p 0))) =
        ζ * (d c * g c (p 0) - d c * printedQuadraticSineJet (g c) (p 0)) := by ring
    have hSum : (∑ c : Fin 4, d c * P (fun _ => c) ![-p 0,p 0]) =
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
      χ * (∑ c : Fin 4, d c * P (fun _ => c) ![-p 0,p 0]) =
        ζ * (χ * ∑ c : Fin 4, d c * printedQuadraticSineJet (g c) (p 0))
    rw [hSum]
    ring
  have hAint := integrable_quadraticConservingTest q A (quadratic_charge_density_continuous _ _ hF)
  have hBint := integrable_quadraticConservingTest q B (quadratic_charge_density_continuous _ _ (continuous_printedPreparedTopPreparedQuadraticSymbol a z τ))
  change ζ * conservingPairing q A - conservingPairing q B = ζ * conservingPairing q C
  unfold conservingPairing
  have hmul (p : FreeMomenta 1) :
      ζ * (A p * conservingWeight q p) - B p * conservingWeight q p =
        ζ * (C p * conservingWeight q p) := by
    simpa only [sub_mul, mul_assoc] using congrArg (· * conservingWeight q p) (hB p)
  have hInt := integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hmul)
  rw [integral_sub (hAint.const_mul _) hBint, integral_const_mul, integral_const_mul] at hInt
  linear_combination (((2 * Real.pi : ℝ) : ℂ) ^ (2 * 1))⁻¹ * hInt

private theorem branchQuadratic_sine_sum_eq_zero_of_other_labels
    (D : InfraredShellData) (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (α : Fin 2 → Fin 4)
    (h : ∀ w : Fin 2, α ≠ jetQuadraticLabels w ∧ α ≠ jetQuadraticLabels w ∘ quadraticSwap)
    (hRaw : ∀ q : Probe 1 2,
      letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
      (∑ i : PrintedPreparedBareBranchSector children 0,
        ((printedPreparedTopOutput D a).term (.inr (.inr ⟨k, i.val, children⟩))).lowForm 0
          (preparedParentCellProbe D q)) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (printedPreparedTopPlacementSymbol a ⟨k + 1, children⟩ 0 γ)) :
    let τ : ShellTree 0 := ⟨k + 1, children⟩
    let F := printedPreparedTopPlacementSymbol a τ 0
    ∀ p : Momentum, (∑ c : Fin 4, (chartMajoranaInverseEntry c (α 0) * chartMajoranaInverseEntry c (α 1)) *
        printedQuadraticSineJet (fun k => F (fun _ => c) ![-k,k]) p) = 0 := by
  intro τ F p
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
  · exact branchQuadratic_equalCharge_sine_eq_zero D a k children α hb hRaw p

/-- The two-leg stencil on the aggregate raw branch agrees with the
full printed subtraction on every shell-one packet, including reversed
orders and the suppressed charge sectors. -/
theorem printedPreparedBare_branchQuadratic_stencil_pairing_all (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
      (q : Probe 1 2),
      let K := printedPreparedBareBranchRawQuadratic D a k children
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope
      let τ : ShellTree 0 := ⟨k + 1, children⟩
      let P := printedPreparedTopPreparedQuadraticSymbol a 0 τ
      let F := printedPreparedTopPlacementSymbol a τ 0
      J.lowForm 0 (preparedParentCellProbe D q) = printedPreparedFibreFactor 2 *
        ((∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
          ∑ γ, torusPairing (preparedParentChargeProbe q γ) (P γ)) := by
  obtain ⟨r₀, hr₀, hOrdered⟩ := printedPreparedBare_branchQuadratic_stencil_pairing D
  obtain ⟨r₁, hr₁, hRaw⟩ := printedPreparedTopBranchFibre_hasSum_physical D
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a ha k children q K t v J τ P F
  let branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
  have hord (w : Fin 2) (q' : Probe 1 2) (hq' : q'.color = jetQuadraticLabels w) :=
    hOrdered a (ha.trans_le (min_le_left _ _)) k children w q' hq'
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
          ∑ γ, torusPairing (preparedParentChargeProbe (quadraticSwapProbe q) γ) (P γ)) at hflip
    rw [quadraticSwap_cellProbe, J.lowForm_permute,
      quadraticChargePairing_swap q F (continuous_printedPreparedTopPlacementSymbol a τ 0)
        (topPlacement_quadratic_flip a τ),
      quadraticChargePairing_swap q P (continuous_printedPreparedTopPreparedQuadraticSymbol a 0 τ)
        (topPrepared_quadratic_flip a 0 τ)] at hflip
    have hs : (Equiv.Perm.sign quadraticSwap : ℂ) = -1 := by
      simp [quadraticSwap]
    rw [hs] at hflip
    linear_combination -hflip
  have hz₁ := quadratic_stencil_lowForm_eq_zero D (fun b => (t : ℂ) * v.nu b) v.slope q
    (fun w => ⟨fun hw => h ⟨w, hw⟩, fun hw => hs ⟨w, hw⟩⟩)
  change J.lowForm 0 (preparedParentCellProbe D q) = 0 at hz₁
  rw [hz₁]
  apply (mul_eq_zero_of_right _ ?_).symm
  have hSub := branchQuadratic_subtraction_pairing a 0 τ q
  simp only [rescaleEven, add_zero, inv_one, one_pow, Complex.ofReal_one, one_mul] at hSub
  change (∑ γ, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
      (∑ γ, torusPairing (preparedParentChargeProbe q γ) (P γ)) = _ at hSub
  rw [hSub]
  unfold conservingPairing
  have hz₂ (p : FreeMomenta 1) :
      (∑ c : Fin 4, (chartMajoranaInverseEntry c (q.color 0) * chartMajoranaInverseEntry c (q.color 1)) *
        printedQuadraticSineJet (fun k => F (fun _ => c) ![-k,k]) (p 0)) = 0 := by
    apply branchQuadratic_sine_sum_eq_zero_of_other_labels D a k children q.color
      (fun w => ⟨fun hw => h ⟨w, hw⟩, fun hw => hs ⟨w, hw⟩⟩)
    intro q'
    change (∑ i : PrintedPreparedBareBranchSector children 0,
      ((printedPreparedTopOutput D a).term (.inr (.inr ⟨k, i.val, children⟩))).lowForm 0
        (preparedParentCellProbe D q')) = _
    have h₀ := (printedPreparedTopBranchFibre_hasSum_sector D a k children 0 q').unique
      (hRaw a (ha.trans_le (min_le_right _ _)) k children 0 q')
    refine h₀.trans (congrArg (printedPreparedFibreFactor 2 * ·) (Finset.sum_congr rfl fun γ _ => ?_))
    let qγ := preparedParentChargeProbe q' γ
    have hγ : qγ.color = γ := rfl
    have hpair := printedPreparedTopPlacementSymbol_pairing a τ 0 qγ
    rw [hγ] at hpair
    exact hpair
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

end TiltedIsing.Impl.Reference.GMT17Printed
