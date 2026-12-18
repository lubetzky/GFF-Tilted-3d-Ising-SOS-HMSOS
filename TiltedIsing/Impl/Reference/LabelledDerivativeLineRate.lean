-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLineJets
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContraction
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialInterpolation
import TiltedIsing.Impl.Reference.ContinuumShellMass
import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellRows
import Mathlib.Tactic

/-! # Finite-period errors with derivatives on the absorbed shell line -/

public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual differentiated absorbed line has a signed image defect
on a common cell. Its engineering factor is the same as for the planar
line, and the error is inverse-square in the rescaled volume. -/
theorem absorbedTorusShellCoordinate_sub_planar_le (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (a b : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ) (L : ℝ), 0 < L →
      ∀ x : ℝ × ℝ, |x.1| ≤ L/2 → |x.2| ≤ L/2 →
        let r := ((2 : ℝ)^j)⁻¹
        ‖absorbedTorusShellCoordinate P c L j z w a b x -
          shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w))
            (a,b) x‖ ≤
          K * r^(1+(a+b)) * (32/(r*L)^2 * (1+16/(r*L)^2)) := by
  obtain ⟨A,d,hA,hd,hdec⟩ := absorbedPlanarShell_coordinateDecay P hc a b
  let K := A * (16 : ℕ).factorial * d⁻¹^16 * Real.exp d
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro j z hz w L hL x hx₁ hx₂ r
  have hr : 0 < r := by dsimp [r]; positivity
  let m (p : ℝ × ℝ) := infraredMomentumPower a b p * P.shellMultiplier c j z w p
  let G := shellInverseFourierInterpolation m
  let H (y : ℝ × ℝ) := G (r⁻¹ • y)
  have hDiff := P.contDiff_shellMultiplier c hc j (hz.trans_lt (by norm_num)) w
  have hCompact := P.hasCompactSupport_shellMultiplier c hc j z w
  have hm : ContDiff ℝ ∞ m := (infraredMomentumPower_contDiff a b).mul hDiff
  have hG : shellMultiPartial
      (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a,b) = G :=
    shellInverseFourierInterpolation_multiPartial hDiff hCompact a b
  have hdecH (y : ℝ × ℝ) : ‖H y‖ ≤ A * r^(1+(a+b)) * Real.exp (-d * √‖y‖) := by
    have h := hdec j z hz w (r⁻¹ • y)
    rw [hG] at h
    change ‖H y‖ ≤ A * r^(1+(a+b)) * Real.exp (-d * √(r * ‖r⁻¹ • y‖)) at h
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul] at h
    exact h
  have hprod (y : ℝ × ℝ) : ‖H y‖ ≤ K * r^(1+(a+b)) *
      (latticeWeight y.1 * latticeWeight y.2) := by
    rw [latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h := planar_moment_le_of_decay (G := H) (by positivity) hd hdecH y
    refine le_trans ?_ (h.trans_eq ?_)
    · gcongr <;> norm_num
    · dsimp [K]
      ring
  have hs₁ : |(r • x).1| ≤ r*L/2 := by
    simpa only [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hr, mul_div_assoc]
      using mul_le_mul_of_nonneg_left hx₁ hr.le
  have hs₂ : |(r • x).2| ≤ r*L/2 := by
    simpa only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hr, mul_div_assoc]
      using mul_le_mul_of_nonneg_left hx₂ hr.le
  have himage := norm_imageSeries_sub_le (show 0 ≤ K * r^(1+(a+b)) by
    dsimp [K]; positivity) hprod (mul_pos hr hL) (r • x) hs₁ hs₂
  have hcenter : H (r • x) = G x := by
    rw [show H (r • x) = G (r⁻¹ • (r • x)) from rfl,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have himageArg (n : ℤ × ℤ) :
      H (r • x - (r*L*(n.1 : ℝ), r*L*(n.2 : ℝ))) =
        G (x - (L*(n.1 : ℝ),L*(n.2 : ℝ))) := by
    have hn : (r*L*(n.1 : ℝ), r*L*(n.2 : ℝ)) = r • (L*(n.1 : ℝ),L*(n.2 : ℝ)) := by
      ext <;> simp [mul_assoc]
    rw [hn, ← smul_sub]
    unfold H
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [hG, absorbedTorusShellCoordinate]
  change ‖(((L^2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c L, m (adaptedMode L n) *
      Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ)) - G x‖ ≤ _
  rw [irModeSum_eq_image hc m hm (fun q hq => by
    simp [m, P.shellMultiplier_eq_zero_of_le c hc j z w hq]) hL x]
  simp_rw [hcenter, himageArg] at himage
  exact himage

/-- The signed native contraction entry has the corresponding planar
limit with its field normalization and the orientation sign on the
first occurrence. The estimate covers every fixed pair of derivative
lists used by the ordered subset expansion. -/
theorem nativeOrdinaryOccurrenceJet_contract_sub_planar_le
    (D : AdaptedInfraredCutoffData) (d e : List (Fin 2)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let A := d.count 0+e.count 0
    let B := d.count 1+e.count 1
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let p : ℂ := (-(P.sqrtDisc : ℂ) / (s : ℂ)) *
      (((s : ℂ)⁻¹)^(d.length+e.length) * (-1 : ℂ)^d.length)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : ℂ) (j : ℕ), ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 0 < L → ∀ (χ ψ : Bool) (u v : ℝ × ℝ),
        let x := s⁻¹ • (v-u)
        |x.1| ≤ L/2 → |x.2| ≤ L/2 →
        let r := ((2 : ℝ)^j)⁻¹
        ‖(∑ i, nativeOrdinaryOccurrenceJet c L (s*L) a (χ,true) (d.map E) u (phiIdx i false) *
          nativeReceivingCovariance D g L j i *
          nativeOrdinaryOccurrenceJet c L (s*L) a (ψ,false) (e.map E) v (phiIdx i true)) -
          (if χ = ψ then p * shellMultiPartial (shellInverseFourierInterpolation
            (P.shellMultiplier c j (nativeStepRatio D g j) (if χ then 1 else -1))) (A,B) x
          else 0)‖ ≤ K * r^(1+(A+B)) * (32/(r*L)^2 * (1+16/(r*L)^2)) := by
  intro P c s E A B a p
  have hc : 0 < c :=
    div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  obtain ⟨K,hK,H⟩ := absorbedTorusShellCoordinate_sub_planar_le P hc A B
  refine ⟨‖p‖ * K, by positivity, ?_⟩
  intro g j hz L hL χ ψ u v x hx₁ hx₂ r
  rw [nativeOrdinaryOccurrenceJet_contract_units D g hL j χ ψ u v d e]
  by_cases h : χ = ψ
  · subst ψ
    simp only [eq_self, ite_true]
    change ‖p * absorbedTorusShellCoordinate P c L j (nativeStepRatio D g j)
        (if χ then 1 else -1) A B x -
      p * shellMultiPartial (shellInverseFourierInterpolation
        (P.shellMultiplier c j (nativeStepRatio D g j) (if χ then 1 else -1))) (A,B) x‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left
      (H j _ hz (if χ then 1 else -1) L hL x hx₁ hx₂) (norm_nonneg _)).trans_eq (by ring)
  · simp only [h, ite_false, sub_self, norm_zero]
    positivity

end TiltedIsing.Impl.Reference.Packet7R1
