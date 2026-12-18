-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellRunningChild
public import TiltedIsing.Impl.RG.Elementary
import Mathlib.Tactic

/-! # All-scale incoming child mass in the sampled comparison units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped ENNReal

private theorem sampledChild_scale_mul_growth_le
    (D : InfraredShellData) (j : ℕ) {g : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ (2 : ℝ) ^ (1 / 4 : ℝ)) :
    infraredScale D j * g ^ j ≤ D.dStar.val * dyadicWeight (3 / 4) j := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hg' _) ?_).trans_eq ?_
  · exact (div_pos D.dStar.property (by positivity : 0 < (2 : ℝ) ^ j)).le
  · have hp : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ j = (2 : ℝ) ^ ((1 / 4 : ℝ) * j) := by
      rw [← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [infraredScale, hp, dyadicWeight_eq_rpow, div_mul_eq_mul_div, mul_div_assoc,
      ← Real.rpow_sub_natCast (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2
    ring

/-- All degrees of the mixed running child share one normally
convergent series on the chosen support disc. The inverse-length
fixed-tuple mass may grow as (g^j) for (g le 2^{1/4});
the shell factor converts this to the three-quarter reserve needed
before the winding summation (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_runningDegreeReserve_of_fixedMarkGrowth
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    {g B R : ℝ} (hg : 0 ≤ g) (hg' : g ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (hB : 0 ≤ B) (hR : 0 < R)
    (r : Finset CoefficientRgEdge → ℝ) (hr : ∀ E, 0 < r E)
    (hpack : ∀ E, (E.card : ℝ) * r E ≤ R / 2) :
    let X := Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)
    let s := infraredScale D.shell
    let F (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (z : X) :=
      sourceRGSourceFieldDifference D shells H V₀
        (coefficientRgFirstStepSourceField kernel D.shell.p) j A z.1.val
          (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    let K (j : ℕ) (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (z : X) :=
      hmsosSampledShell_runningChild D shells H V₀ kernel j z.1.val ρ A z.2
    let W (j : ℕ) (z : X) := jetPositionWeight κ (s j) (fun i => (z.2 i).2)
    let w (j : ℕ) (z : X) {m : ℕ} (e : Fin m → CoefficientRgEdge) :=
      let α := fun i => (z.2 i).1
      let x := fun i => (z.2 i).2
      let src := fun i => selectedPatchFourierCoord (e i).1
      (ρ ^ z.1.val * (s j) ^ ((z.1.val : ℝ) / 2 - 1) *
        ((s j) ^ jetWordOrder α *
          Real.exp (κ * Real.sqrt (s j *
            Metric.diam (Set.range (fun k => rgIntegerDisplacement (x k)) ∪
              Set.range (fun k => rgIntegerDisplacement (src k)))))) /
        (z.1.val.factorial : ℝ)) * ‖coefficientRgSourceTupleReadout (fun E A => F j E A z) e‖
    (∀ j E z, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => F j E A z) p 0
      (ENNReal.ofReal (r E))) →
    (∀ j m, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      Summable (fun z => w j z e) ∧ (∑' z, w j z e) * R ^ m ≤ g ^ j * B) →
    ∀ j E, ∃ p : X → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      (∀ z, HasFPowerSeriesOnBall (fun A => K j E A z) (p z) 0 (ENNReal.ofReal (r E))) ∧
      (Summable fun zm : X × ℕ => W j zm.1 * ‖p zm.1 zm.2‖ * (r E) ^ zm.2) ∧
      (∑' zm : X × ℕ, W j zm.1 * ‖p zm.1 zm.2‖ * (r E) ^ zm.2) ≤
        2 * (D.shell.dStar.val * B) * dyadicWeight (3 / 4) j := by
  intro X s F K W w hAnalytic hMass j E
  have hRate : ((E.card : ℝ) * R⁻¹) * r E ≤ 1 / 2 := by
    calc
      _ = ((E.card : ℝ) * r E) / R := by ring
      _ ≤ (R / 2) / R := div_le_div_of_nonneg_right (hpack E) hR.le
      _ = _ := by field_simp
  obtain ⟨p, hp, hs, hbound⟩ :=
    hmsosSampledShell_runningDegreeSeries_of_dimensionalMass
      D shells H V₀ kernel j hρ (E := E) (inv_nonneg.mpr hR.le)
      (mul_nonneg (pow_nonneg hg _) hB) (hr E) hκ hRate (hAnalytic j E)
      (fun m hm e => by
        obtain ⟨hsum, hle⟩ := hMass j m hm (Subtype.val ∘ e)
        refine ⟨hsum, ?_⟩
        rw [inv_pow, ← div_eq_mul_inv]
        exact (le_div_iff₀ (pow_pos hR _)).mpr hle)
  refine ⟨p, hp, hs, hbound.trans ?_⟩
  calc
    _ = (2 * B) * (s j * g ^ j) := by ring
    _ ≤ (2 * B) * (D.shell.dStar.val * dyadicWeight (3 / 4) j) :=
      mul_le_mul_of_nonneg_left (sampledChild_scale_mul_growth_le D.shell j hg hg') (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer

end
