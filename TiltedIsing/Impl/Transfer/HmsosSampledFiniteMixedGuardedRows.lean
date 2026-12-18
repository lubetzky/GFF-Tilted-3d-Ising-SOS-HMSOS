-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedStopOuterSize
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarReserve
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCarry
import Mathlib.Tactic

/-! # The exact guarded row bundle at the sampled member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The fixed-mark estimate at the spatial reserve also controls the
receiving quotient weight before projection. Keep the full planar
degree weight in both bounds. -/
theorem hmsosSampledFiniteMixed_fixedMarkGrowth_of_spatialReserve
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ κPlanar ρ R B : ℝ} (hκ : κ ≤ κPlanar) (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E) :
    let F := sourceRGFixedMarkWordRow D shells H V₀ kernel j κPlanar ρ e
    let f := sourceRGFixedMarkWordRow D shells H V₀ kernel j κ ρ e
    Summable F ∧ (∑' z, F z) * R ^ m ≤ B →
    Summable f ∧ (∑' z, f z) * R ^ m ≤ B := by
  intro F f ⟨hS, hB⟩
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hn (z : SourceRGFixedMarkWord) : 0 ≤ f z := by
    dsimp only [f, sourceRGFixedMarkWordRow, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
    positivity
  have hle (z : SourceRGFixedMarkWord) : f z ≤ F z := by
    dsimp only [f, F, sourceRGFixedMarkWordRow, sourceRGFixedMarkWordWeight, sourceRGFixedMarkOutgoingWeight]
    gcongr
  have hf := hS.of_nonneg_of_le hn hle
  exact ⟨hf, (mul_le_mul_of_nonneg_right (hf.tsum_le_tsum hle hS) (pow_nonneg hR _)).trans hB⟩

set_option backward.isDefEq.respectTransparency false in
/-- Fix the planar reference and comparison weights to the actual
periodized running field of the matched member. The outgoing planar
reserve follows from the all-scale fixed-mark producer. The remaining
row estimates are on this reference, the same sampled history and
the signed connected orders (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixedRowsAt_of_fixedMarkGrowth_and_orderComparison
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {κ κPlanar ρ ηDegree growth B R dmax : ℝ}
    (hκ : 0 ≤ κ) (hκPlanar : κ ≤ κPlanar) (hρ : 0 < ρ) (hηDegree : 0 < ηDegree) (hηDegree' : ηDegree ≤ 4 / 5)
    (hg : 0 ≤ growth) (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (hB : 0 ≤ B) (hR : 0 < R) (hdmax : D.shell.dStar.val ≤ dmax)
    (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hpack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R / 2)
    (hAnalytic : ∀ j (E : Finset CoefficientRgEdge) n a x, ∃ p,
      HasFPowerSeriesOnBall (𝕜 := ℂ) (fun z : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference D shells H V₀
          (coefficientRgFirstStepSourceField kernel D.shell.p) j z n a x) p 0 (radius E))
    (hGrowth : ∀ j {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
      let f := sourceRGFixedMarkWordRow D shells H V₀ kernel j κPlanar ρ e
      Summable f ∧ (∑' z, f z) * R ^ m ≤ growth ^ j * B)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d)
    (κChart : ℝ) (U : ℕ → FiniteVolumeJetChart Γ)
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (N : ℝ) (hN : 1 ≤ N) (hd : N ≤ d)
    (J : ℕ) (hs₁ : infraredScale D.shell J ≤ 1)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (rClosed : ℝ) (hClosed : ‖A‖ ≤ rClosed) (hrClosed : rClosed < radius E)
    (b c B₀ B₁ L η : ℝ)
    (order : ℕ → ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ) (vacuum : ℕ → ℝ) :
    let s := infraredScale D.shell
    let ρmix := ηDegree * ρ
    let P j (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j A Γ
        (hmsosSampledFiniteMixed_liftPhase τ) (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    let W j := hmsosSampledFiniteMixed_spatialWeight Γ κ ρmix (s j) (d := d)
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κChart ρmix s U K₀
    let row j := hmsosSampledShell_gridOrderRow Γ τ grid site G j κChart ρmix (s j) (U j)
    let finite j r (q : HmsosSampledShellAbsoluteWord Γ d) :=
      (G.fieldScale j) ^ (2 * (q.1.val + 1)) * (row j (K j) r q - row j 0 r q)
    let marked j := ∑ q, W j q * ‖K j q - P j q‖
    let Rsize := N * D.shell.dStar.val
    (∀ j < J, vacuum j ≤ B₀ * Real.exp (-c * Real.sqrt (dyadicScale j * Rsize))) →
    marked 0 ≤ B₁ * dyadicSourceTerm (3 / 4) c Rsize 0 →
    (∀ j < J, marked j ≤ η →
      (∀ q, Summable (fun r => ‖order j r q‖)) ∧
      Summable (fun r => ∑ q, W (j + 1) q * ‖finite j r q - order j r q‖) ∧
      P (j + 1) = hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' r, order j r q) ∧
      (∑' r, ∑ q, W (j + 1) q * ‖finite j r q - order j r q‖) ≤
        Real.exp (b * Real.log 2) * marked j + L * dyadicWeight (3 / 4) (j + 1) * vacuum j +
          B₁ * dyadicSourceTerm (3 / 4) c Rsize (j + 1)) →
    HmsosSampledFiniteMixedRowsAt Γ τ grid site G κChart ρmix s U K₀ D.shell N J
      b c B₀ B₁ L η (2 * (dmax * B)) := by
  intro s ρmix P W K row finite marked Rsize hvac hseed hstep
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hρmix : 0 < ρmix := mul_pos hηDegree hρ
  have hGrowthLow (j : ℕ) {m : ℕ} (hm : m ≠ 0)
      (E : Finset CoefficientRgEdge) (e : Fin m → E) :
      let f := sourceRGFixedMarkWordRow D shells H V₀ kernel j κ ρ e
      Summable f ∧ (∑' z, f z) * R ^ m ≤ growth ^ j * B :=
    hmsosSampledFiniteMixed_fixedMarkGrowth_of_spatialReserve D shells H V₀ kernel j
      hκPlanar hρ.le hR.le e (hGrowth j hm E e)
  have hplanar := (hmsosSampledFiniteMixed_planarReserves_of_fixedMarkGrowth D shells H V₀
    kernel hρ.le hκ hηDegree.le hηDegree' hg hg' hB hR hdmax radius hr hpack hAnalytic hGrowthLow
    Γ τ hτ J d N hN hd hs₁ E A rClosed hClosed hrClosed).1
  refine ⟨P, order, W, vacuum, ?_, ?_, ?_, hplanar, hvac, hseed, hstep⟩
  · intro j _ q
    exact hmsosSampledFiniteMixed_spatialWeight_pos Γ hρmix (hs j) q
  · intro j _ k q σ
    exact hmsosSampledFiniteMixed_spatialWeight_perm Γ κ ρmix (s j) k q σ
  · intro q
    apply hmsosSampledFiniteMixed_terminalWeight_le Γ hκ hρmix.le (hs (J + 1)).le _ q
    dsimp only [s]
    rw [infraredScale_succ]
    exact half_le_self (hs J).le

end TiltedIsing.Impl.Transfer

end
