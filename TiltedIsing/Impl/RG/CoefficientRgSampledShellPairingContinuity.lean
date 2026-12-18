-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Joint continuity of Fourier pairing rows on a sampled shell -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped InnerProductSpace Topology

/-- A moving annular multiplier remains continuous across the region in
which its denominator is zero. The shell vanishes on a neighborhood
of every such point, by the closed annulus and the on-annulus
denominator bound. -/
theorem coefficientRgSampledShellMultiplier_continuous_of_annularSupport
    {X : Type*} [TopologicalSpace X]
    (D : X → AdaptedInfraredCutoffData) (k : ℕ)
    (f : X × (ℝ × ℝ) → ℂ) (a b : X × (ℝ × ℝ) → ℂ)
    (ha : Continuous a) (hb : Continuous b)
    (hS : Continuous fun t => infraredScale (D t).shell k)
    (hA : Continuous fun z : X × (ℝ × ℝ) => (D z.1).A z.2)
    (hId : ∀ z, f z = a z / b z)
    (hSupport : ∀ t, Function.support (fun q => f (t, q)) ⊆ adaptedInfraredMomentumAnnulus (D t) k)
    (hne : ∀ t q, q ∈ adaptedInfraredMomentumAnnulus (D t) k → b (t, q) ≠ 0) :
    Continuous f := by
  let annulus := {z : X × (ℝ × ℝ) | z.2 ∈ adaptedInfraredMomentumAnnulus (D z.1) k}
  have hNorm : Continuous fun z : X × (ℝ × ℝ) => momentumNorm ((D z.1).A z.2) := by
    have h : Continuous (fun q : ℝ × ℝ => momentumNorm q) := by
      unfold momentumNorm
      fun_prop
    exact h.comp hA
  have hClosed : IsClosed annulus := by
    exact (isClosed_le ((hS.comp continuous_fst).div_const 2) hNorm).inter
      (isClosed_le hNorm ((hS.comp continuous_fst).const_mul 2))
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ annulus
  · exact (continuousAt_congr (Filter.Eventually.of_forall hId)).mpr
      (ha.continuousAt.div hb.continuousAt (hne z.1 z.2 hz))
  · have hEvent : ∀ᶠ p in 𝓝 z, p ∉ annulus := hClosed.isOpen_compl.mem_nhds hz
    have hZero : f =ᶠ[𝓝 z] fun _ => 0 := hEvent.mono fun p hp => by
      by_contra hf
      exact hp (hSupport p.1 hf)
    exact hZero.continuousAt

/-- The running multiplier is jointly continuous for the ordinary
sampled shell. The lower bound on the kinetic factor and the curvature
reserve are on the closed annulus, including its two boundary circles. -/
theorem coefficientRgSampledOrdinaryMultiplier_continuous_of_curvatureReserve
    {X : Type*} [TopologicalSpace X]
    (D : X → AdaptedInfraredCutoffData) (k : ℕ)
    (a : X × (ℝ × ℝ) → ℂ) (Z c : X → ℂ)
    (ha : Continuous a) (hZ : Continuous Z) (hc : Continuous c) (hZ₀ : ∀ t, Z t ≠ 0)
    (hS : Continuous fun t => infraredScale (D t).shell k)
    (hA : Continuous fun z : X × (ℝ × ℝ) => (D z.1).A z.2)
    (hCut : Continuous fun z : X × (ℝ × ℝ) => adaptedInfraredShellCutoff (D z.1) k z.2)
    (hL : ∀ w, Continuous fun z : X × (ℝ × ℝ) => linearDispersion (D z.1).shell w z.2)
    (hD : ∀ w, Continuous fun z : X × (ℝ × ℝ) => localDispersion (D z.1).shell w z.2)
    (hKin : ∀ t q, q ∈ adaptedInfraredMomentumAnnulus (D t) k → ‖a (t, q) - 1‖ ≤ 1 / 4)
    (hE : ∀ t w q, q ∈ adaptedInfraredMomentumAnnulus (D t) k →
      ‖(localDispersion (D t).shell w q - linearDispersion (D t).shell w q) / Z t‖ ≤
        infraredScale (D t).shell k / 8)
    (w : Fin 2) :
    Continuous fun z : X × (ℝ × ℝ) =>
      jetWickAdaptedRunningMultiplier (D z.1) k w (fun q => a (z.1, q)) (Z z.1) (c z.1) false z.2 := by
  let f (z : X × (ℝ × ℝ)) :=
    jetWickAdaptedRunningMultiplier (D z.1) k w (fun q => a (z.1, q)) (Z z.1) (c z.1) false z.2
  let n (z : X × (ℝ × ℝ)) := c z.1 * (adaptedInfraredShellCutoff (D z.1) k z.2 : ℂ)
  let b (z : X × (ℝ × ℝ)) := a z * linearDispersion (D z.1).shell w z.2 +
    (localDispersion (D z.1).shell w z.2 - linearDispersion (D z.1).shell w z.2) / Z z.1
  refine coefficientRgSampledShellMultiplier_continuous_of_annularSupport D k f n b ?_ ?_ hS hA ?_ ?_ ?_
  · exact (hc.comp continuous_fst).mul (Complex.continuous_ofReal.comp hCut)
  · exact (ha.mul (hL w)).add (((hD w).sub (hL w)).div (hZ.comp continuous_fst) (fun z => hZ₀ z.1))
  · intro z
    simp only [f, n, b, jetWickAdaptedRunningMultiplier, Bool.false_eq_true, if_false,
      div_eq_mul_inv, mul_assoc]
  · intro t
    exact jetWickAdaptedRunningMultiplier_support (D t) k w (fun q => a (t, q)) (Z t) (c t) false
  · intro t q hq hZero
    let s := infraredScale (D t).shell k
    have hs : 0 < s := div_pos (D t).shell.dStar.property (by positivity)
    have hqL : s / 2 ≤ ‖linearDispersion (D t).shell w q‖ := by
      rw [adaptedLinearDispersion_norm]
      exact hq.1
    have ha₀ : 3 / 4 ≤ ‖a (t, q)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (a (t, q))
      rw [norm_one, norm_sub_rev] at h
      linarith [hKin t q hq]
    have hLower : (3 / 4) * (s / 2) ≤ ‖a (t, q) * linearDispersion (D t).shell w q‖ := by
      rw [norm_mul]
      exact mul_le_mul ha₀ hqL (by positivity) (norm_nonneg _)
    change a (t, q) * linearDispersion (D t).shell w q +
      (localDispersion (D t).shell w q - linearDispersion (D t).shell w q) / Z t = 0 at hZero
    rw [eq_neg_of_add_eq_zero_left hZero, norm_neg] at hLower
    linarith [hE t w q hq]

/-- Joint multiplier continuity with a common compact support passes
to every signed derivative pairing row of the actual shell. The same
Fourier integral and field labels appear in the canonical integration
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgSampledShellPairing_continuous_of_compactSupport
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (D : X → AdaptedInfraredCutoffData) (g : X → Fin 2 → (ℝ × ℝ) → ℂ)
    (hG : ∀ w, Continuous fun z : X × (ℝ × ℝ) => g z.1 w z.2)
    (R : ℝ) (hSupport : ∀ t w (q : ℂ), q ∉ Metric.closedBall 0 R → g t w (q.re, q.im) = 0)
    (l m : JetLeg × (ℤ × ℤ)) :
    Continuous fun t => (sourceRGShellPairing (D t) (g t)).value l m := by
  unfold sourceRGShellPairing
  change Continuous fun t => jetKernelOneStepShellPairing
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (g t w))) l m
  unfold jetKernelOneStepShellPairing
  split_ifs
  · let w := infraredLabelFlavor l.1.1
    let x := l.2 - m.2
    let f (t : X) (q : ℂ) := jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
      (jetLegMultiplier (jetBlackLabel w) l.1.2 (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel w) m.1.2 (q.re, q.im) *
        jetShellInverseDensity 1 (g t w) q)
    have hh : Continuous (fun q : ℂ => (q.re, q.im)) :=
      Complex.continuous_re.prodMk Complex.continuous_im
    have hPhase : Continuous fun q : ℂ => jetShellPhase (jetBlackLabel w) q (jetShellSite x) := by
      unfold jetShellPhase
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_id.inner continuous_const).const_mul _)))
    have hLeg (a : Fin 4) (n : JetMultiIndex) :
        Continuous fun q : ℂ => jetLegMultiplier a n (q.re, q.im) := by
      unfold jetLegMultiplier
      apply continuous_finsetProd
      intro i _
      have h : Continuous fun q : ℂ => jetMomentumCoordinate (q.re, q.im) i := by
        fin_cases i
        · exact Complex.continuous_re
        · exact Complex.continuous_im
      exact (continuous_const.mul (Complex.continuous_ofReal.comp (h.const_mul _))).pow _
    have hDensity : Continuous fun z : X × ℂ => jetShellInverseDensity 1 (g z.1 w) z.2 := by
      unfold jetShellInverseDensity
      exact (hG w |>.comp (continuous_fst.prodMk (hh.comp continuous_snd))).const_mul _
    have hf : Continuous (Function.uncurry f) := by
      exact ((hPhase.comp continuous_snd).mul
        (((hLeg _ _).comp continuous_snd).mul ((hLeg _ _).comp continuous_snd) |>.mul hDensity)).congr
        (fun z => rfl)
    have hInt := continuous_parametric_integral_of_continuous (μ := volume) (f := f)
      hf (isCompact_closedBall (0 : ℂ) R)
    refine hInt.congr fun t => ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by
      simp [f, jetShellInverseDensity, hSupport t w q hq])
  · exact continuous_const

end TiltedIsing.Impl.RG
