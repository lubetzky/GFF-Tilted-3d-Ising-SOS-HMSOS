-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFiniteHistory
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridClassComparison
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Fixed-shell readouts from signed finite retained coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The normalized coefficient of the actual retained class inherits
the chart winding error at every active field word. The Fourier factors
use the same grid, labels and exterior-order sign as the class
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeBBFGrid_retainedProbe_sub_le_of_periodized
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s)
    (U : FiniteVolumeJetChart Γ) (f : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ)
    (hf : Function.Injective f) (A : Finset (Fin d))
    (hfA : ∀ i, grid.symm (infraredLabelFlavor (f i).1, (f i).2) ∈ A)
    (Z : Algebra d) :
    let phase := finiteVolumeBBFGridRowPhase Γ τ
    ∀ hphase : ∀ a γ, ‖phase a γ‖ = 1,
    let T := K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => hphase (a i.succ).1 γ) κ ρ s hκ hρ hs hK
    let α := Prod.fst ∘ f
    let q i := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (f i).1, (f i).2)
    let P := finiteVolumeActiveModeProjection A
    let pol := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let e := finiteVolumeBBFGridBasisEquiv Γ grid
    let read := (monomialBasis d).coord (Finset.univ.image (e ∘ f))
    let b := Pi.basisFun ℂ (Fin (2 * d))
    let coeff (a : Fin 4 × AddChar Q[Γ] ℂ) :=
      if a.1.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ else 1
    let N := (Fintype.card Q[Γ] : ℂ) * (∏ i, coeff (f i)) *
      read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f))
    InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p α q i) →
    (Quotient.mk _ (finiteVolumeConnectedInteraction Z) : FiniteVolumeModeClass P) =
      Quotient.mk _ (pol U) →
    ‖read (finiteVolumeConnectedInteraction Z) / N - K.symbol (n + 1) α q‖ ≤
      ((max 1 (Real.pi / s)) ^ (2 * (n + 2)) /
        (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)) * ‖U - T‖ := by
  classical
  intro phase hphase T α q P pol e read b coeff N hrec hclass
  let S := Finset.univ.image (e ∘ f)
  have hS : ∀ i ∈ S, P (b i) = b i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    have hmode := hfA j
    change P (b (e (f j))) = b (e (f j))
    by_cases hc : (f j).1.val % 2 = 0
    · have he : b (e (f j)) = blackVector (grid.symm (infraredLabelFlavor (f j).1, (f j).2)) := by
        simp [b, e, finiteVolumeBBFGridBasisEquiv, hc, Pi.basisFun_apply, blackVector]
      rw [he]
      simp [P, hmode]
    · have he : b (e (f j)) = whiteVector (grid.symm (infraredLabelFlavor (f j).1, (f j).2)) := by
        simp [b, e, finiteVolumeBBFGridBasisEquiv, hc, Pi.basisFun_apply, whiteVector]
      rw [he]
      simp [P, hmode]
  have hread : read (finiteVolumeConnectedInteraction Z) = read (pol U) := by
    change (monomialBasis d).coord S (finiteVolumeConnectedInteraction Z) = _
    rw [← finiteVolumeActiveModeProjection_preserves_coord A S hS (finiteVolumeConnectedInteraction Z),
      ← finiteVolumeActiveModeProjection_preserves_coord A S hS (pol U), Quotient.exact hclass]
  have hdeg : n < 2 * d := by
    have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
    simp only [Fintype.card_fin] at hcard
    omega
  rw [hread]
  exact finiteVolumeBBFGridChartPolynomial_normalizedCoord_sub_le_of_periodized
    K Γ τ hτ grid κ ρ s hκ hρ hs hK U f hf hdeg hrec hphase
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    (fun π m => finiteVolumeBBFGridWordMultiplier_norm_le Γ τ (f ∘ π) m hs)

/-- Two signed quadratic tests and one ordered quartic test identify the
sampled member's readouts at a fixed shell, including shell two. The
quadratic tests use the same retained interaction at zero and at the
probe displacement. An error of winding size still tends to zero after
division by the spacing. The premise compares finite coefficients with
the sampled symbol, in the same field units (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.localReadouts_tendsto_of_windingProbes
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal)
    (j : ℕ) (u : ℕ → ℝ) (q : ℕ → Fin 4 → ℝ × ℝ)
    (finiteZero finiteTwo finiteFour : ℕ → ℂ)
    (hu : Tendsto u atTop (𝓝[≠] 0)) (hq : Tendsto q atTop (𝓝 0))
    {b c M : ℝ} (hb : 0 < b) (hc : 0 < c) (hM : 0 ≤ M)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ) + 1) ≤ |u N|) :
    let K := coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction j
    let f t := K.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    let g := K.symbol 3 id
    let error (N : ℕ) :=
      M * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * infraredScale D.shell j))
    DifferentiableAt ℝ f 0 → ContinuousAt g 0 →
    (∀ᶠ N : ℕ in atTop, ‖finiteZero N - f 0‖ ≤ error N ∧
      ‖finiteTwo N - f (u N)‖ ≤ error N ∧ ‖finiteFour N - g (q N)‖ ≤ error N) →
    Tendsto (fun N => (finiteTwo N - finiteZero N) / (u N : ℂ)) atTop
      (𝓝 ((O.flow.action.action j).localPart.slope 0 0)) ∧
    Tendsto finiteFour atTop (𝓝 ((O.flow.action.action j).localPart.quartic)) := by
  intro K f g error hf hg hwind
  rw [O.localReadout_eq_of_causal hO j]
  change Tendsto (fun N => (finiteTwo N - finiteZero N) / (u N : ℂ)) atTop
    (𝓝 (deriv f 0)) ∧ Tendsto finiteFour atTop (𝓝 (g 0))
  let size (N : ℕ) : ℝ := (N : ℝ) + 1
  let s := infraredScale D.shell j
  let decay (N : ℕ) := Real.exp (-c * Real.sqrt (size N * s))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hN : Tendsto size atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hdecay : Tendsto (fun N => size N * decay N) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2
      (c * Real.sqrt s) (by positivity)).comp (Real.tendsto_sqrt_atTop.comp hN)
    apply h.congr
    intro N
    dsimp only [Function.comp_apply, decay]
    rw [Real.rpow_two, Real.sq_sqrt (by dsimp [size]; positivity),
      Real.sqrt_mul (by dsimp [size]; positivity)]
    congr 2
    ring
  let quadratic (N : ℕ) := (finiteTwo N - finiteZero N) / (u N : ℂ)
  let compare (N : ℕ) := (f (u N) - f 0) / (u N : ℂ)
  have hcompare : Tendsto compare atTop (𝓝 (deriv f 0)) := by
    apply (hf.hasDerivAt.tendsto_slope.comp hu).congr
    intro N
    simp [compare, slope, div_eq_mul_inv, mul_comm]
  have hdiffQ : Tendsto (fun N => ‖quadratic N - compare N‖) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hdecay.const_mul (2 * M / b))
    filter_upwards [hwind, hspace] with N hbound hspacing
    have hsize : 0 < size N := by dsimp [size]; positivity
    change ‖quadratic N - compare N‖ ≤ (2 * M / b) * (size N * decay N)
    dsimp only [quadratic, compare]
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      show (finiteTwo N - finiteZero N) - (f (u N) - f 0) =
        (finiteTwo N - f (u N)) - (finiteZero N - f 0) by abel]
    calc
      _ ≤ (‖finiteTwo N - f (u N)‖ + ‖finiteZero N - f 0‖) / |u N| :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (abs_nonneg _)
      _ ≤ (error N + error N) / (b / size N) :=
        (div_le_div_of_nonneg_left (by positivity) (div_pos hb hsize) hspacing).trans
          (div_le_div_of_nonneg_right (add_le_add hbound.2.1 hbound.1) (div_pos hb hsize).le)
      _ = _ := by change (M * decay N + M * decay N) / (b / size N) = _
                  rw [div_div_eq_mul_div]
                  ring
  have hdiffF : Tendsto (fun N => ‖finiteFour N - g (q N)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hdecay.const_mul M)
    filter_upwards [hwind] with N hbound
    have hsize : 1 ≤ size N := by
      dsimp only [size]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact hbound.2.2.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.exp_pos _).le hsize) hM)
  constructor
  · have he := tendsto_zero_iff_norm_tendsto_zero.mpr hdiffQ
    simpa only [sub_add_cancel, zero_add] using he.add hcompare
  · have he := tendsto_zero_iff_norm_tendsto_zero.mpr hdiffF
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add (hg.tendsto.comp hq)

/-- Undo the outgoing field normalization on the two finite rows using
the sampled member's ratio. The same signed tests then give the real
plus kinetic quotient and the real ordered quartic before rescaling. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.unrescaledReadouts_tendsto_of_normalized
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal)
    (j : ℕ) (two four : ℕ → ℂ) (hζ : O.prescribedHistory.normalization j ≠ 0)
    (h₂ : Tendsto two atTop (𝓝 ((O.flow.action.action (j + 1)).localPart.slope 0 0)))
    (h₄ : Tendsto four atTop (𝓝 ((O.flow.action.action (j + 1)).localPart.quartic))) :
    let W := sourceRGGaussianStep D O.normalizedShells j
      (sourceRGSampledSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j)
    let ζ := O.prescribedHistory.normalization j
    let l := W.localReadout (infraredScale (criticalHalfCutoff D).shell (j + 1))
    let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
    Tendsto (fun N => ((ζ * two N) / L).re) atTop (𝓝 ((l.slope 0 0 / L).re)) ∧
    Tendsto (fun N => (ζ ^ 2 * four N).re) atTop (𝓝 l.quartic.re) := by
  intro W ζ l L
  rw [O.localReadout_eq_of_causal hO (j + 1), coefficientRgSampledIntegratedKernel_succ] at h₂ h₄
  let s := infraredScale D.shell (j + 1)
  let a := W.localReadout s
  have hnorm := W.localReadout_normalize ζ s
  have hkin := congrArg (fun x : JetFlowLocalVector => x.2.1 0 0) hnorm
  have hqua := congrArg (fun x : JetFlowLocalVector => x.2.2) hnorm
  change ((W.normalize ζ).localReadout s).slope 0 0 = ζ⁻¹ * a.slope 0 0 at hkin
  change ((W.normalize ζ).localReadout s).quartic = ζ⁻¹ ^ 2 * a.quartic at hqua
  change Tendsto two atTop (𝓝 (((W.normalize ζ).localReadout s).slope 0 0)) at h₂
  change Tendsto four atTop (𝓝 (((W.normalize ζ).localReadout s).quartic)) at h₄
  rw [hkin] at h₂
  rw [hqua] at h₄
  have ht := ((h₂.const_mul ζ).div_const L)
  have hq := h₄.const_mul (ζ ^ 2)
  have hnonzero : ζ ≠ 0 := hζ
  rw [← mul_assoc, mul_inv_cancel₀ hnonzero, one_mul] at ht
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hnonzero, one_pow, one_mul] at hq
  exact ⟨(Complex.continuous_re.tendsto _).comp ht, (Complex.continuous_re.tendsto _).comp hq⟩

end TiltedIsing.Impl.RG
