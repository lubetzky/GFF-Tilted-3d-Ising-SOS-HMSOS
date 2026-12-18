-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCommonGram
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights
public import TiltedIsing.Impl.RG.ReferencePlanarResidualScale
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # Finite-size residual estimate with the continuum tree reserve -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Residual part of the one-shell BBF comparison. The two
residuals use the same deletion history and a single continuum lift of
all occurrences. A residual entry outside the close chart charges the
reserve from the incoming block diameters and actual tree line lengths.
The degree reserve absorbs the number of choices of the changed entry. The winding charge can use
a smaller spatial scale than the Gram bound of the shell. -/
theorem referencePlanar_finiteShell_residualDifference_winding_of_weightScale
    (cstar cmax : ℝ) (hcstar : 0 < cstar) (hcmax : 0 < cmax) :
    ∃ C K c : ℝ, 0 < C ∧ 0 < K ∧ 0 < c ∧ c ≤ cmax ∧
      ∀ (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (σ : ℝ),
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σ → σ ≤ (2 : ℝ)^h →
      ∀ {r q n degree : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (z : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool),
      let S := H.1.val
      let m := q - S.toList.length
      let bx := fun i : Fin q => z (Fin.castAdd n (Fin.castAdd q i))
      let wy := fun i : Fin q => z (Fin.castAdd n (Fin.natAdd q i))
      let T := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ bx wy
      let P : Matrix (Fin q) (Fin q) ℂ := fun i k => if χ i = ψ k then
        -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
          (-(bx i - wy k)) else 0
      let J (D : Matrix (Fin q) (Fin q) ℂ) :=
        ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex D t H.2.val).det
      let s := (2 : ℝ)^h
      let len := (∑ v, √(σ * Metric.diam (Set.range (fun k => z ((a.words v).get k))))) +
        ∑ k : Fin S.toList.length, √(σ * dist
          (bx (jetKernelOneStepHistoryBlackEmbedding H.2.val k))
          (wy (jetKernelOneStepHistoryWhiteEmbedding H.2.val k)))
      m ≤ degree →
      (4 / 5 : ℝ)^degree * ‖J P - J T‖ ≤
        (C*s)^m * (K * Real.exp (-c * √(σ * (L/4))) * Real.exp (c * len)) := by
  obtain ⟨C, hC, hgram⟩ := referencePlanar_torus_common_unit_gram
  obtain ⟨A, c₀, hA, hc₀, hclose⟩ := referenceTorus_finiteShell_sub_planar_bound cstar hcstar
  let c := min c₀ cmax
  have hc : 0 < c := lt_min hc₀ hcmax
  refine ⟨C, max (250 * (A/C)) 2, c, hC, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    hc, min_le_right _ _, ?_⟩
  intro L hL M h σ hL1 hh hstop hσ hσs r q n degree a H z χ ψ S m bx wy T P J s len hdegree
  obtain ⟨UT, VT, UP, VP, hUT, hVT, hUP, hVP, hT, hP⟩ := hgram L hL hL1 M h q χ ψ bx wy
  let DT : Matrix (Fin q) (Fin q) ℂ := fun i k => ⟪UT i, VT k⟫_ℂ
  let DP : Matrix (Fin q) (Fin q) ℂ := fun i k => ⟪UP i, VP k⟫_ℂ
  let β := C * s
  let R := √(σ * (L/4))
  have hs : 0 < s := by unfold s; positivity
  have hβ : 0 < β := mul_pos hC hs
  have hDT : (β : ℂ) • DT = T := Matrix.ext fun i k => (hT i k).symm
  have hDP : (β : ℂ) • DP = P := Matrix.ext fun i k => (hP i k).symm
  have hlen : 0 ≤ len := add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hR : R ≤ √(s * L) := Real.sqrt_le_sqrt (calc
    σ * (L/4) ≤ σ * L := mul_le_mul_of_nonneg_left (by linarith [hL.le]) hσ.le
    _ ≤ s * L := mul_le_mul_of_nonneg_right hσs hL.le)
  have herr (hshort : len < R) (i k : Fin m) :
      ‖DP (contractionResidualBlack H.2.val i) (contractionResidualWhite H.2.val k) -
        DT (contractionResidualBlack H.2.val i) (contractionResidualWhite H.2.val k)‖ ≤
          (A/C) * Real.exp (-c * R) := by
    let u := contractionResidualBlack H.2.val i
    let v := contractionResidualWhite H.2.val k
    have hd : ‖bx u - wy v‖ ≤ L/4 := by
      by_contra! hfar
      have hcharge := jetBBF_metric_winding_charge a H 0 z σ (L/4) hσ.le
        (Fin.castAdd n (Fin.castAdd q u)) (Fin.castAdd n (Fin.natAdd q v))
        (by rw [dist_eq_norm]; exact hfar.le)
      exact (not_le_of_gt hshort) hcharge
    have hraw : ‖P u v - T u v‖ ≤ A*s*Real.exp (-c * √(s*L)) := by
      dsimp only [P, T]
      rw [referenceUV_torusOccurrenceCovariance_eq_band]
      simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply, referenceUV_spatialBand,
        Finset.sum_range_one, Nat.cast_zero, add_zero]
      rw [show h - 1 + 1 = h by omega]
      split_ifs
      · rw [neg_sub_neg]
        refine (hclose L hL M h (χ u) (bx u - wy v) hh hstop hd).trans ?_
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c₀ cmax))
            (Real.sqrt_nonneg _))) (by positivity)
      · simpa using (by positivity : 0 ≤ A*s*Real.exp (-c * √(s*L)))
    rw [← hDP, ← hDT, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.le] at hraw
    apply (mul_le_mul_iff_of_pos_left hβ).mp
    calc
      _ ≤ A*s*Real.exp (-c * √(s*L)) := hraw
      _ ≤ A*s*Real.exp (-c * R) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hR (neg_nonpos.mpr hc.le))) (by positivity)
      _ = β * ((A/C) * Real.exp (-c * R)) := by
        unfold β
        field_simp
  have hw := wickResidualIntegral_lift_defect_le S a.blackVertex a.whiteVertex H.1.property
    H.2.val hdegree UT VT UP VP hUT hVT hUP hVP (A/C) c R len (by positivity) hc.le hlen herr
  change (4 / 5 : ℝ)^degree * ‖J DP - J DT‖ ≤ _ at hw
  have hJ (D : Matrix (Fin q) (Fin q) ℂ) : J ((β : ℂ) • D) = (β : ℂ)^m * J D :=
    referencePlanar_residualIntegral_smul S a.blackVertex a.whiteVertex H.2.val _ D
  rw [← hDP, ← hDT, hJ, hJ, ← mul_sub, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hβ.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw (pow_nonneg hβ.le _)

end TiltedIsing.Impl.RG
