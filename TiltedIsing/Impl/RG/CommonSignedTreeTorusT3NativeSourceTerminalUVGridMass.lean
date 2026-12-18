-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothMultiplier
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothJets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalRow
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalFourier
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Weighted shell-zero receiving rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51
open scoped ContDiff

/-- The smooth terminal receiver has a uniform absolute grid row budget once
its scale-one numerator and inverse divisor have a common Gevrey bound. -/
theorem physicalT3_terminalUVSmooth_gridRow_of_rescaledJets
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData) (P : ι → PhysicalDispersionSetup)
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, infraredScale (O i).shell 0 ≤ 1)
    (hseam : ∀ i, Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi)
    (hJet : ∀ i w q, ‖physicalT3NativeUVJetCorrection (O i) (P i) w q‖ ≤ 1 / 2) :
    let m (i : ι) (w : Fin 2) (q : ℝ × ℝ) :=
      (adaptedInfraredCutoff (O i) 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection (O i) (P i) w q)
    (∀ i w q (a b : ℕ), ‖shellMultiPartial
      (fun u => m i w (infraredScale (O i).shell 0 • u)) (a,b) q‖ ≤
        A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2) →
    ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ i w T y,
      let s := infraredScale (O i).shell 0
      let g := m i w
      ∀ a' : ℝ, 0 ≤ a' → a' ≤ a * Real.sqrt s →
        firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a'
          (torusFirstStepMovingPeriodicRow T y (fun k => g (physicalTorusChartDifference k ((O i).shell.p w)))) ≤ L := by
  intro m hjets
  have hreg (i : ι) (w : Fin 2) :
      ContDiff ℝ ∞ (m i w) ∧ ∀ q ∈ Function.support (m i w),
        momentumNorm ((O i).A q) ≤ 2 * infraredScale (O i).shell 0 := by
    refine ⟨(physicalT3_terminalUVSmoothMultiplier_contDiff_and_compactSupport_of_reserve
      (O i) (P i) w (hJet i w)).1, ?_⟩
    intro q hq
    by_contra! h
    have hz : adaptedInfraredCutoff (O i) 0 q = 0 := by
      unfold adaptedInfraredCutoff
      apply (O i).shell.chi_zero
      rw [map_smul]
      have hs : 0 < infraredScale (O i).shell 0 := div_pos (O i).shell.dStar.property (by positivity)
      have hnorm : momentumNorm ((infraredScale (O i).shell 0)⁻¹ • (O i).A q) =
          (infraredScale (O i).shell 0)⁻¹ * momentumNorm ((O i).A q) :=
        momentumNorm_scale ((O i).A q) _ (inv_pos.mpr hs)
      rw [hnorm, ← div_eq_inv_mul]
      exact (le_div_iff₀ hs).2 h.le
    exact hq (by simp [m, hz])
  obtain ⟨C₀,c₀,hC₀,hc₀,hdec₀⟩ := shellRescaled_momentumPower_uniform_fourier_decay
    (2*I) A B (by positivity) hA hB 0 0
  let C := ((2*Real.pi)^2)⁻¹*C₀
  let c := c₀ / Real.sqrt (2*Real.pi*Real.sqrt 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hdec (i : ι) (w : Fin 2) (x : ℝ × ℝ) :
      let s := infraredScale (O i).shell 0
      ‖shellMultiPartial (shellInverseFourierInterpolation (m i w)) (0,0) x‖ ≤
        C*s^2*Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    intro s
    have hs : 0 < s := div_pos (O i).shell.dStar.property (by positivity)
    obtain ⟨hg,hsup⟩ := hreg i w
    obtain ⟨_,hr⟩ := localCorrection_support_radius (O i) I hI (hinv i) hsup
    have hr' : Function.support (fun q => m i w (s • q)) ⊆
        Metric.closedBall (0 : ℝ × ℝ) (2*I) := by
      intro q hq
      apply hr
      exact Function.mem_support.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')
        (Function.mem_support.mp hq))
    have hf := hdec₀ _ (hg.comp (contDiff_id.const_smul s)) hr' (hjets i w)
    simp only [infraredMomentumPower, pow_zero, mul_one, one_mul] at hf
    change ‖shellInverseFourierInterpolation (m i w) x‖ ≤ _
    rw [shellInverseFourierInterpolation_rescale _ _ hs,
      shellInverseFourierInterpolation_const_mul]
    rw [← mul_assoc, ← pow_two]
    exact infrared_scaledInverse_bound hC₀ hc₀ hf s hs 2 x
  obtain ⟨K,hK,hmass⟩ := infraredWeightedL1_le_of_decay c 1 hc one_pos
  refine ⟨K*C,c/2,by positivity,by positivity,?_⟩
  intro i w T y s g a' ha' ha
  have hs : 0 < s := div_pos (O i).shell.dStar.property (by positivity)
  let p := (O i).shell.p w
  let f (x : HexCoord) := Complex.exp (Complex.I * (momentumPairing p (x.1,x.2) : ℂ)) *
    shellInverseFourierInterpolation g (x.1,x.2)
  have hf (x : HexCoord) :
      ‖f x‖ = ‖shellInverseFourierInterpolation g (x.1,x.2)‖ := by
    simp only [f, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hd (x : HexCoord) : ‖f x‖ ≤ C*s^2 *
      Real.exp (-c * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
    rw [hf]
    simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      Nat.add_zero, pow_one] using hdec i w (x.1,x.2)
  obtain ⟨hfs, hfm⟩ := hmass s (C*s^2) hs (hscale i) (by positivity) f hd
  have hweight (x : HexCoord) : firstIntegrationSpatialWeight a' x ≤ Real.exp
      ((c/2) * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
    rw [firstIntegrationSpatialWeight, Real.sqrt_mul hs.le]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)).trans_eq
      (mul_assoc _ _ _))
  have hb (x : HexCoord) : firstIntegrationSpatialWeight a' x * ‖f x‖ ≤
      Real.exp ((c/2) * Real.sqrt (s * momentumNorm (x.1,x.2))) * ‖f x‖ :=
    mul_le_mul_of_nonneg_right (hweight x) (norm_nonneg _)
  have hsum := hfs.of_nonneg_of_le (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hb
  have habs : Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation g (x.1,x.2)‖) := by
    simp_rw [← hf]
    exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha' (Real.sqrt_nonneg _)))
  obtain ⟨hball, _⟩ := localCorrection_support_radius (O i) I hI (hinv i) (hreg i w).2
  let R := Real.sqrt 2 * (s * (2*I))
  have hz (q : ℝ × ℝ) (hq : R < momentumNorm q) : g q = 0 := by
    by_contra! hn
    have hq' := hball (Function.mem_support.mpr hn)
    rw [Metric.mem_closedBall, dist_zero_right] at hq'
    exact hq.not_ge ((momentumNorm_le_sqrt_two_mul_productNorm q).trans
      (mul_le_mul_of_nonneg_left hq' (Real.sqrt_nonneg _)))
  have hfourier k (_ : |k.1| ≤ Real.pi ∧ |k.2| ≤ Real.pi) :
      (∑' x : HexCoord, f x * Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))) =
        g (physicalTorusChartDifference k p) :=
    physicalTorusUVLocalCorrection_latticeFourier_of_decay g (hreg i w).1.continuous
      (hseam i) hz habs p k
  unfold torusFirstStepMovingPeriodicRow
  refine (torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier (T := T)
    f _ hfourier ha' hsum y).trans ?_
  exact (hsum.tsum_le_tsum hb hfs).trans (hfm.trans_eq (by field_simp [hs.ne']))

/-- Uniform weighted mass of the smooth shell-zero receiver on every
twisted grid under the common outer chart reserves. -/
theorem physicalT3_terminalUVSmooth_gridRow_of_scaledHigherDerivatives
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData) (P : ι → PhysicalDispersionSetup)
    (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (hprofile : ∀ i, (O i).shell.chi = χ)
    (hχsup : ∀ q, 2 ≤ momentumNorm q → χ q = 0)
    {I M E Q : ℝ} (hI : 0 < I) (hM : 0 < M) (hE : 0 < E) (hQ : 0 < Q)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hmap : ∀ i, ‖(O i).A.toContinuousLinearMap‖ ≤ M)
    (hP : ∀ i, (P i).s0 = (O i).shell.dStar)
    (hy : ∀ i, physicalChartParameterNorm (P i).y ≤ (O i).shell.dStar.val)
    (hsmall : ∀ i, (O i).shell.dStar.val ≤ 1 ∧
      (4*E) * (2*I)^2 * (O i).shell.dStar.val ≤ 1/8 ∧
      (1+4*I) * (O i).shell.dStar.val ≤ 1/16)
    (hD : ∀ i n q, ‖iteratedFDeriv ℝ (n+2) (O i).shell.D q‖ ≤
      E * (Q / (O i).shell.dStar.val)^n * (Nat.factorial (n+2) : ℝ)^2)
    (hseam : ∀ i, Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi)
    (hJet : ∀ i w q, ‖physicalT3NativeUVJetCorrection (O i) (P i) w q‖ ≤ 1/2) :
    ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ i w T y a', 0 ≤ a' → a' ≤ a * Real.sqrt (infraredScale (O i).shell 0) →
      firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a'
        (torusFirstStepMovingPeriodicRow T y (fun k =>
          let q := physicalTorusChartDifference k ((O i).shell.p w)
          (adaptedInfraredCutoff (O i) 0 q : ℂ) /
            (1 + physicalT3NativeUVJetCorrection (O i) (P i) w q))) ≤ L := by
  obtain ⟨A,B,hA,hB,hjets⟩ :=
    physicalT3_terminalUVSmoothMultiplier_uniformJets_of_scaledHigherDerivatives O P χ hχ hprofile
      hχsup hI hM hE hQ hinv hmap hP hy hsmall hD hJet
  exact physicalT3_terminalUVSmooth_gridRow_of_rescaledJets O P I A B hI hA hB hinv
    (fun i => by simpa only [infraredScale, pow_zero, div_one] using (hsmall i).1)
    hseam hJet hjets

end TiltedIsing.Impl.RG.Packet3
