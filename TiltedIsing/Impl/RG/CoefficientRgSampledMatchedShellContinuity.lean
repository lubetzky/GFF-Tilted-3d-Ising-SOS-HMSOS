-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Continuity of the moving sampled shell multipliers -/

public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-- The physical causal shell varies continuously with the chart and the two
history scalars at its integration step. Nonvanishing is only required on
the closed annulus containing the support, including its faces. This is
the outer-chart multiplier of the forward sampled recursion (Lemma 5.20 [`lem:running-curvature`]). -/
theorem coefficientRgSampledCausalShell_continuous_of_chart
    {X : Type*} [TopologicalSpace X] (D : X → AdaptedInfraredCutoffData)
    (z Z : X → ℕ → ℝ) (j : ℕ) (w : Fin 2)
    (hz₀ : ∀ x, z x 0 = 0) (hZ₀ : ∀ x, Z x 0 = 1)
    (hz : Continuous fun x => z x j) (hZ : Continuous fun x => Z x (j - 1))
    (hZne : ∀ x, Z x (j - 1) ≠ 0)
    (hScale : Continuous fun x => (D x).shell.dStar.val)
    (hA : Continuous fun p : X × (ℝ × ℝ) => (D p.1).A p.2)
    (hχ : Continuous fun p : X × (ℝ × ℝ) => (D p.1).shell.chi p.2)
    (hL : Continuous fun p : X × (ℝ × ℝ) => linearDispersion (D p.1).shell w p.2)
    (hD : Continuous fun p : X × (ℝ × ℝ) => localDispersion (D p.1).shell w p.2)
    (hden : ∀ x q, q ∈ adaptedInfraredMomentumAnnulus (D x) j →
      (1 + (z x j : ℂ) * (adaptedInfraredCutoff (D x) j q : ℂ)) *
        linearDispersion (D x).shell w q +
        (localDispersion (D x).shell w q - linearDispersion (D x).shell w q) /
          (Z x (j - 1) : ℂ) ≠ 0) :
    Continuous fun p : X × (ℝ × ℝ) => criticalCausalShells (criticalHalfCutoff (D p.1))
      (criticalMatchingShell (criticalHalfCutoff (D p.1)) (adaptedInfraredCutoff (D p.1) 0) false)
      (z p.1) (Z p.1) false j w p.2 := by
  let P := X × (ℝ × ℝ)
  let s (k : ℕ) (p : P) := infraredScale (D p.1).shell k
  have hs (k : ℕ) : Continuous (s k) := (hScale.comp continuous_fst).div_const _
  have hsne (k : ℕ) (p : P) : s k p ≠ 0 :=
    (div_pos (D p.1).shell.dStar.property (by positivity)).ne'
  have hCut (k : ℕ) : Continuous fun p : P => adaptedInfraredCutoff (D p.1) k p.2 := by
    have hArg : Continuous fun p : P => (s k p)⁻¹ • p.2 :=
      ((hs k).inv₀ (hsne k)).smul continuous_snd
    exact hχ.comp (continuous_fst.prodMk (hA.comp (continuous_fst.prodMk hArg)))
  let num (p : P) := (adaptedInfraredShellCutoff (D p.1) j p.2 : ℂ)
  let qz (p : P) := (z p.1 j : ℂ)
  let qZ (p : P) := (Z p.1 (j - 1) : ℂ)
  let den (p : P) := (1 + qz p * (adaptedInfraredCutoff (D p.1) j p.2 : ℂ)) *
    linearDispersion (D p.1).shell w p.2 +
    (localDispersion (D p.1).shell w p.2 - linearDispersion (D p.1).shell w p.2) / qZ p
  have hnum : Continuous num := Complex.continuous_ofReal.comp ((hCut j).sub (hCut (j + 1)))
  have hqz : Continuous qz := Complex.continuous_ofReal.comp (hz.comp continuous_fst)
  have hqZ : Continuous qZ := Complex.continuous_ofReal.comp (hZ.comp continuous_fst)
  have hDen : Continuous den :=
    ((continuous_const.add (hqz.mul (Complex.continuous_ofReal.comp (hCut j)))).mul hL).add
      ((hD.sub hL).div hqZ (fun p => Complex.ofReal_ne_zero.mpr (hZne p.1)))
  let U : Set P := {p | p.2 ∈ adaptedInfraredMomentumAnnulus (D p.1) j}
  have hNorm : Continuous fun p : P => momentumNorm ((D p.1).A p.2) :=
    (by fun_prop [momentumNorm] : Continuous momentumNorm).comp hA
  have hU : IsClosed U :=
    (isClosed_le ((hs j).div_const 2) hNorm).inter
      (isClosed_le hNorm (continuous_const.mul (hs j)))
  let m (p : P) := jetWickAdaptedRunningMultiplier (D p.1) j w
    (fun q => 1 + qz p * (adaptedInfraredCutoff (D p.1) j q : ℂ)) (qZ p) (1 + qz p) false p.2
  have hm : Continuous m := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ U
    · change ContinuousAt (fun v => (1 + qz v) * (num v / den v)) p
      exact (continuous_const.add hqz).continuousAt.mul
        (hnum.continuousAt.div hDen.continuousAt (hden p.1 p.2 hp))
    · have hzero : (fun _ : P => (0 : ℂ)) =ᶠ[𝓝 p] m := by
        filter_upwards [hU.isOpen_compl.mem_nhds hp] with v hv
        by_contra h
        exact hv (jetWickAdaptedRunningMultiplier_support (D v.1) j w _ _ _ false
          (Ne.symm h))
      exact continuousAt_const.congr hzero
  apply hm.congr
  intro p
  rw [criticalCausalShells_eq_outer (D p.1) (z p.1) (Z p.1) (hz₀ p.1) (hZ₀ p.1) false j]

/-- On one fixed shell, continuous physical multipliers yield continuous
sampled Fourier jets at each lattice displacement. The exact integral
can be taken on one compact ball from the inverse-chart and scale bounds
(the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem coefficientRgSampledShellJets_continuous_of_multiplier
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (D : X → AdaptedInfraredCutoffData) (j : ℕ)
    (g : X → Fin 2 → (ℝ × ℝ) → ℂ) (w : Fin 2)
    (hg : Continuous fun p : X × (ℝ × ℝ) => g p.1 w p.2)
    (hSupport : ∀ x, Function.support (g x w) ⊆ adaptedInfraredMomentumAnnulus (D x) j)
    {I s : ℝ} (hI : 0 ≤ I) (hInv : ∀ x, ‖jetAdaptedMomentumInverse (D x)‖ ≤ I)
    (hScale : ∀ x, infraredScale (D x).shell j ≤ s)
    (m m' : JetMultiIndex) (a : ℤ × ℤ) :
    Continuous fun x => jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g x v)) m m' w a := by
  let k := Metric.closedBall (0 : ℂ) (I * (2 * s))
  let f (x : X) (q : ℂ) := jetShellPhase (jetBlackLabel w) q (jetShellSite a) *
    (jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
      jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * jetShellInverseDensity 1 (g x w) q)
  have hq : Continuous fun q : ℂ => (q.re, q.im) := Complex.continuous_re.prodMk Complex.continuous_im
  have hphase : Continuous fun q : ℂ => jetShellPhase (jetBlackLabel w) q (jetShellSite a) := by
    unfold jetShellPhase
    fun_prop
  have hblack := (jetLegMultiplier_contDiff (jetBlackLabel w) m).continuous.comp hq
  have hwhite := (jetLegMultiplier_contDiff (jetWhiteLabel w) m').continuous.comp hq
  have hdensity : Continuous fun p : X × ℂ => jetShellInverseDensity 1 (g p.1 w) p.2 :=
    continuous_const.mul (hg.comp (continuous_fst.prodMk (hq.comp continuous_snd)))
  have hf : Continuous (Function.uncurry f) :=
    (hphase.comp continuous_snd).mul
      (((hblack.mul hwhite).comp continuous_snd).mul hdensity)
  have hzero (x : X) (q : ℂ) (h : q ∉ k) : f x q = 0 := by
    have hz : g x w (q.re, q.im) = 0 := by
      by_contra hval
      apply h
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (jetShell_adaptedAnnulus_le_lowRadius (D x) (h := j) le_rfl q (hSupport x hval)).trans
      have hs₀ : 0 ≤ infraredScale (D x).shell j :=
        (div_pos (D x).shell.dStar.property (by positivity)).le
      exact mul_le_mul (hInv x) (mul_le_mul_of_nonneg_left (hScale x) (by norm_num))
        (mul_nonneg (by norm_num) hs₀) hI
    simp [f, jetShellInverseDensity, hz]
  have hIntegral : Continuous fun x => ∫ q in k, f x q :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := f) (s := k) hf
      (isCompact_closedBall _ _)
  exact hIntegral.congr (fun x => setIntegral_eq_integral_of_forall_compl_eq_zero (hzero x))

end TiltedIsing.Impl.RG
