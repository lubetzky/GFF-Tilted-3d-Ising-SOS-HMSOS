-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordPolarization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRowSum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVScalarTaylor
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSeriesSum
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # Labelled derivatives of normally bounded physical order sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach NNReal Topology

/-- Pointwise absolute mass on one source ball suffices to pass every
labelled derivative through the signed order series. -/
theorem sourceTaylorReadout_allWord_hasSum_of_discMass
    {I : Type*} {E : Finset CoefficientRgEdge}
    (row : I → CoefficientRgFiniteSource E → ℂ) (total : CoefficientRgFiniteSource E → ℂ)
    (hRows : ∀ i X, AnalyticAt ℂ (row i) X) (hTotal : AnalyticAt ℂ total 0)
    {R : ℝ≥0} (hR : 0 < R) (B : ℝ)
    (hMass : ∀ X, ‖X‖ ≤ (R : ℝ) → Summable (fun i => ‖row i X‖) ∧ (∑' i, ‖row i X‖) ≤ B)
    (hEq : total =ᶠ[𝓝 0] fun X => ∑' i, row i X) (m : ℕ) (w : Fin m → E) :
    HasSum (fun i => coefficientRgSourceTaylorReadout (row i) w)
      (coefficientRgSourceTaylorReadout total w) := by
  let S : ℝ≥0 := R / ((m : ℝ≥0)+1)
  let S' : ℝ≥0 := S/2
  have hS : 0 < S := div_pos hR (by positivity)
  have hS' : 0 < S' := half_pos hS
  have hSS' : S' < S := half_lt_self hS
  let diag (g : CoefficientRgFiniteSource E → ℂ) (u : CoefficientRgFiniteSource E) :=
    iteratedDeriv m (fun t : ℂ => g (t • u)) 0
  have hLine (u : CoefficientRgFiniteSource E) (hu : ‖u‖ ≤ (m : ℝ) + 1) :
      HasSum (fun i => diag (row i) u) (diag total u) := by
    let f i (t : ℂ) := row i (t • u)
    have hDiff (i : I) : Differentiable ℂ (f i) := fun t =>
      (hRows i (t • u)).differentiableAt.comp t (differentiable_id.smul_const u t)
    have hCircle (t : ℂ) (ht : t ∈ Metric.sphere (0 : ℂ) S) :
        Summable (fun i => ‖f i t‖) ∧ (∑' i, ‖f i t‖) ≤ B := by
      have ht' : ‖t‖ = (R : ℝ)/((m : ℝ)+1) := by simpa [S, Metric.mem_sphere, dist_zero_right] using ht
      apply hMass (t • u)
      rw [norm_smul, ht']
      exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    obtain ⟨hm,hP⟩ := scalarTaylorMass_summable_of_circleMass f hS' hSS' hDiff B hCircle
    have hp (i : I) : HasFPowerSeriesOnBall (f i) (cauchyPowerSeries (f i) 0 S) 0
        (ENNReal.ofReal (S' : ℝ)) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hP i
    have hDiffSum := hmsosSampledShell_iteratedFDeriv_tsum_of_taylorMass
      f (show 0 < (S' : ℝ) from hS') _ hp hm (fun _ : Fin m => (1 : ℂ))
    simp_rw [← iteratedDeriv_eq_iteratedFDeriv] at hDiffSum
    have hContinuous : Continuous (fun t : ℂ => t • u) := continuous_id.smul continuous_const
    have hTendsto : Tendsto (fun t : ℂ => t • u) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (hContinuous.continuousAt (x := (0 : ℂ))).tendsto
    have hLineEq : (fun t : ℂ => total (t • u)) =ᶠ[𝓝 0] fun t => ∑' i, f i t :=
      hEq.comp_tendsto hTendsto
    unfold diag
    rw [(hLineEq.iteratedDeriv m).eq_of_nhds, hDiffSum.2]
    exact hDiffSum.1.of_norm.hasSum
  let F := (Finset.univ : Finset (Fin m)).powerset
  let u (S : Finset (Fin m)) : CoefficientRgFiniteSource E := ∑ j ∈ Finset.univ \ S, Pi.single (w j) 1
  have hBound (S : Finset (Fin m)) : ‖u S‖ ≤ (m : ℝ)+1 := by
    calc
      _ ≤ ∑ j ∈ Finset.univ \ S, ‖(Pi.single (w j) 1 : CoefficientRgFiniteSource E)‖ :=
        norm_sum_le _ _
      _ = ((Finset.univ \ S).card : ℝ) := by simp [Pi.norm_single,nsmul_eq_mul]
      _ ≤ _ := by
        have hc : (Finset.univ \ S).card ≤ m := by
          simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ \ S)
        have hcr : (((Finset.univ \ S).card : ℕ) : ℝ) ≤ m := by exact_mod_cast hc
        exact hcr.trans (le_add_of_nonneg_right zero_le_one)
  have h := hasSum_sum (s := F) (fun S _ => (hLine (u S) (hBound S)).mul_left ((-1 : ℂ)^S.card))
  have h' := h.mul_left (((m.factorial : ℂ)⁻¹)^2)
  rw [allWord_sourceTaylor_polarization total hTotal m w]
  exact h'.congr_fun (fun i => allWord_sourceTaylor_polarization (row i) (hRows i 0) m w)

end TiltedIsing.Impl.RG.Packet3

