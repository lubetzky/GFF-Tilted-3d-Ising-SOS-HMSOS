-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredKinetic
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import all TiltedIsing.Impl.Reference.ContinuumShellJets
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import all TiltedIsing.Impl.Reference.SelectedCenteredLine
import TiltedIsing.Impl.RG.DressedDispersionSourceGevrey
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic

/-! # Weighted mass of the kinetic term in the centered shell

The localized kinetic symbol is linear in the kinetic ratio. Its
inverse Fourier kernel has amplitude of order `t³` and weighted Haar
mass of order `t`, where `t` is the receiving momentum radius.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private noncomputable def unitKineticLinear (w : ℤˣ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
    ((w : ℤ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

private noncomputable def unitKineticSymbol (Q : GMT20Parameters) (w : ℤˣ)
    (q : ℝ × ℝ) : ℂ :=
  (Q.irCutoff 2 0 q : ℂ) * unitKineticLinear w q

private theorem unitKineticSymbol_gevrey (Q : GMT20Parameters) (w : ℤˣ) :
    IsGevreyTwo (unitKineticSymbol Q w) := by
  let D := unitKineticLinear w
  let K := ‖D‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hχ := isGevreyTwo_ofReal (Q.irCutoff_gevrey 2 (by norm_num) 0)
  refine isGevreyTwo_mul_of_supported_affine hχ D.contDiff K 2 hK (by norm_num) ?_ ?_ ?_ ?_
  · intro q
    exact (D.le_opNorm q).trans (by
      dsimp [K]
      nlinarith only [momentumProductNorm_le q, norm_nonneg D, norm_nonneg q,
        momentumNorm_nonneg q, mul_nonneg (norm_nonneg D)
          (sub_nonneg.mpr (momentumProductNorm_le q))])
  · intro q
    rw [norm_iteratedFDeriv_one, D.fderiv]
    dsimp [K]
    linarith
  · intro n hn q
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 + 1 := ⟨n - 2, by omega⟩
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_fderiv (n := k+1)]
    change ‖iteratedFDeriv ℝ (k+1) (fderiv ℝ (⇑D)) q‖ = 0
    rw [show fderiv ℝ (⇑D) = fun _ => D by funext y; exact D.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
  · intro q hq
    rw [irCutoff, irProfile, Q.chi.eq_zero]
    · simp
    · change 2 < planeNorm q at hq
      simpa using hq.le

private theorem unitKineticSymbol_support (Q : GMT20Parameters) (w : ℤˣ) :
    Function.support (unitKineticSymbol Q w) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
  intro q hq
  have h : planeNorm q < 2 := by
    by_contra! h
    have he : Q.irCutoff 2 0 q = 0 := by
      unfold irCutoff irProfile
      exact Q.chi.eq_zero _ (by simpa using h)
    exact hq (by simp [unitKineticSymbol, he])
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le ((abs_fst_le_planeNorm q).trans h.le) ((abs_snd_le_planeNorm q).trans h.le)

private theorem kineticSymbol_rescale (P Q : GMT20Parameters) (hχ : P.chi = Q.chi)
    {c : ℝ} (hc : 0 < c) (j : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) :
    let t := c / (2 : ℝ)^j
    nativeCenteredKineticSymbol P c j z w (t • q) =
      ((t : ℂ) * z * P.sqrtDisc) * unitKineticSymbol Q w q := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have hcut : P.irCutoff (2*c) j (t • q) = Q.irCutoff 2 0 q := by
    unfold irCutoff irProfile
    rw [hχ, planeNorm_smul, abs_of_pos ht]
    congr 1
    dsimp [t]
    field_simp [hc.ne']
  rw [nativeCenteredKineticSymbol, hcut]
  simp only [unitKineticSymbol, unitKineticLinear, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul,
    Prod.smul_fst, Prod.smul_snd, Complex.ofReal_mul]
  rw [show (ContinuousLinearMap.fst ℝ ℝ ℝ) q = q.1 from rfl,
    show (ContinuousLinearMap.snd ℝ ℝ ℝ) q = q.2 from rfl]
  ring

private theorem kineticSymbol_support (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) (hq : 2*c ≤ planeNorm q) :
    nativeCenteredKineticSymbol P c j z w q = 0 := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h := le_mul_of_one_le_left (planeNorm_nonneg q) hp
  have he : P.irCutoff (2*c) j q = 0 := by
    unfold irCutoff irProfile
    apply P.chi.eq_zero
    rw [le_div_iff₀ (by positivity)]
    linarith
  simp [nativeCenteredKineticSymbol, he]

private theorem kineticSymbol_smooth (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    (j : ℕ) (z : ℂ) (w : ℤˣ) :
    ContDiff ℝ ∞ (nativeCenteredKineticSymbol P c j z w) := by
  let t := c / (2 : ℝ)^j
  have ht : 0 < t := by unfold t; positivity
  have he (q : ℝ × ℝ) : nativeCenteredKineticSymbol P c j z w q =
      ((t : ℂ) * z * P.sqrtDisc) * unitKineticSymbol P w (t⁻¹ • q) := by
    have h := kineticSymbol_rescale P P rfl hc j z w (t⁻¹ • q)
    change nativeCenteredKineticSymbol P c j z w (t • (t⁻¹ • q)) = _ at h
    rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at h
  rw [show nativeCenteredKineticSymbol P c j z w = fun q =>
    ((t : ℂ) * z * P.sqrtDisc) * unitKineticSymbol P w (t⁻¹ • q) from funext he]
  exact contDiff_const.mul ((unitKineticSymbol_gevrey P w).1.comp
    ((contDiff_const (c := t⁻¹)).smul contDiff_id))

private theorem kineticSymbol_decay_chirality (Q : GMT20Parameters) (w : ℤˣ) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi → ∀ {c : ℝ}, 0 < c →
      ∀ (j : ℕ) (z : ℂ) (y : ℝ × ℝ),
        let t := c / (2 : ℝ)^j
        ‖shellInverseFourierInterpolation (nativeCenteredKineticSymbol P c j z w) y‖ ≤
          A * ‖z‖ * P.sqrtDisc * t^3 * Real.exp (-a * √(t * ‖y‖)) := by
  let m := unitKineticSymbol Q w
  obtain ⟨B, R, hB, hR, hm, hj⟩ := coordinateJets_of_gevrey (unitKineticSymbol_gevrey Q w)
  obtain ⟨C, d, hC, hd, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _) B R hB hR
  have hdec' := hdec m hm (unitKineticSymbol_support Q w)
    (fun n q => by simpa [m, infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate] using hj q n 0)
    (fun n q => by simpa [m, infraredDirectionalJet_eq_partialY, shellMultiPartial, shellPartialXIterate] using hj q 0 n)
  let A := ((2 * Real.pi)^2)⁻¹ * C
  let a := d / √(2 * Real.pi * √2)
  refine ⟨A, a, by dsimp [A]; positivity, by dsimp [a]; positivity, ?_⟩
  intro P hχ c hc j z y t
  have ht : 0 < t := by unfold t; positivity
  have he : (fun q => (t : ℂ) * nativeCenteredKineticSymbol P c j z w (t • q)) =
      fun q => ((t : ℂ)^2 * z * P.sqrtDisc) * m q := by
    funext q
    rw [kineticSymbol_rescale P Q hχ hc j z w q]
    change (t : ℂ) * (((t : ℂ) * z * ↑P.sqrtDisc) * m q) = _
    ring
  rw [shellInverseFourierInterpolation_rescale _ t ht, he,
    shellInverseFourierInterpolation_const_mul]
  have h := infrared_scaledInverse_bound hC hd hdec' t ht 3 y
  rw [show (t : ℂ) * ((t : ℂ)^2 * z * P.sqrtDisc *
      shellInverseFourierInterpolation m (t • y)) =
      (z * P.sqrtDisc) * ((t : ℂ)^3 * shellInverseFourierInterpolation m (t • y)) by ring,
    norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.sqrtDisc_pos]
  calc
    _ = A * ‖z‖ * P.sqrtDisc * t^3 * Real.exp (-a * √(t * momentumNorm y)) := by
      dsimp [A, a]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity [P.sqrtDisc_pos])
      exact mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le y) ht.le))
        (neg_nonpos.mpr (by dsimp [a]; positivity))

/-- The kinetic subtraction in the selected connected series has its
quadratic engineering power in a single spatial weight. The torus
kernel is sampled with room for the smooth cutoff, and has the signed
planar limit at fixed depth. The estimate is uniform over charts with
the same cutoff profile. -/
theorem nativeCenteredKinetic_weightedMass_and_limit (Q : GMT20Parameters) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi → ∀ {c : ℝ}, 0 < c →
      ∀ (j : ℕ) (z : ℂ) (w : ℤˣ),
        let t := c / (2 : ℝ)^j
        let m := nativeCenteredKineticSymbol P c j z w
        (∀ (L : ℝ), 0 < L →
          (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
            ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • y) 0) *
              ‖torusProbeKernel (2*c) L m y‖ₑ) ≤ ENNReal.ofReal (C * ‖z‖ * P.sqrtDisc * t)) ∧
        ∀ {y : ℝ → ℝ × ℝ} {y₀ : ℝ × ℝ}, Tendsto y atTop (𝓝 y₀) →
          Tendsto (fun L => torusProbeKernel (2*c) L m (y L)) atTop
            (𝓝 (shellInverseFourierInterpolation m y₀)) := by
  obtain ⟨A, a, hA, ha, h₁⟩ := kineticSymbol_decay_chirality Q 1
  obtain ⟨B, b, hB, hb, h₂⟩ := kineticSymbol_decay_chirality Q (-1)
  let d := min a b
  have hd : 0 < d := lt_min ha hb
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hd
  refine ⟨max A B * I, d / 4, by positivity [hA.trans_le (le_max_left A B)], by positivity, ?_⟩
  intro P hχ c hc j z w t m
  have ht : 0 < t := by unfold t; positivity
  have hsmooth : ContDiff ℝ ∞ m := kineticSymbol_smooth P hc j z w
  have hsupp := kineticSymbol_support P hc j z w
  constructor
  · intro L hL
    refine (torusProbeKernel_weightedMass_le_planar (show 0 < 2*c by positivity) hL m
      hsmooth hsupp (by positivity)).trans ?_
    have h := hmass ht (A := max A B * ‖z‖ * P.sqrtDisc * t^3) (by positivity [P.sqrtDisc_pos])
      (show 0 ≤ d / 4 by positivity) le_rfl ht.le le_rfl (fun x => ‖shellInverseFourierInterpolation m x‖ₑ)
      (fun x => by
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have hDisc := P.sqrtDisc_pos.le
        have compare {E e : ℝ} (hE : 0 ≤ E) (hEm : E ≤ max A B) (he : d ≤ e) :
            E * ‖z‖ * P.sqrtDisc * t^3 * Real.exp (-e * √(t * ‖x‖)) ≤
              max A B * ‖z‖ * P.sqrtDisc * t^3 * Real.exp (-d * √(t * ‖x‖)) := by
          gcongr
        rcases Int.units_eq_one_or w with rfl | rfl
        · exact (h₁ P hχ hc j z x).trans (compare hA.le (le_max_left _ _) (min_le_left _ _))
        · exact (h₂ P hχ hc j z x).trans (compare hB.le (le_max_right _ _) (min_le_right _ _)))
    refine h.trans_eq ?_
    congr 1
    field_simp
  · intro y y₀ hy
    exact tendsto_torusProbeKernel_atTop (2*c) (by positivity) m hsmooth hsupp hy

end TiltedIsing.Impl.Reference.Packet7R1
