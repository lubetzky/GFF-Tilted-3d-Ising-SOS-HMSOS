-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
public import TiltedIsing.Impl.RG.TruncatedExpectationHistories
import all TiltedIsing.Impl.Reference.NativeUVInputC3ShellResidualGram
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredLine
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
import Mathlib.Tactic

/-! # Gram bound of the centered covariance on the restored incoming blocks -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The exact centered covariance on the C.3 restored ordinary probes
has one common Gram cost at the receiving radius. After deleting the
tree slots, the interpolation determinant costs one such factor per
remaining contraction (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredRestoredResidualIntegral_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ : ℝ, 0 < Γ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
      let G := packet7C3SelectedChart P i
      let Q := packet7C3Parameters G
      let c := packet7InitialRadius G
      let t := c/2
      let T := t*L
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let r := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio G g j‖ ≤ 1/2 →
      ‖adaptedMode L (0,0)‖ ≤ c*r →
      ‖τ‖ * (‖x.1‖ + ‖x.2‖) ≤ 1 →
      ∀ {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
        (χ ψ : Fin m → Bool) (u v : Fin m → ℝ × ℝ)
        (S : Finset (ForestPair V)) (B D : Fin m → V)
        (H : ContractionHistory m S.toList.length),
      let C := Matrix.of fun h k => ∑ n,
        packet7C3RetainedPositionProbe c L T a (χ h,true) (u h) (phiIdx n false) *
          (nativeReceivingCovariance G g L j n *
            (1 + τ * nativeCenteredCovarianceDirection G g w L j x n)) *
          packet7C3RetainedPositionProbe c L T a (ψ k,false) (v k) (phiIdx n true)
      ‖∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S B D C p H).det‖ ≤ (Γ*r)^(m-S.toList.length) := by
  let Γ := 2 * (192/Real.pi^2 + 9216/(Real.pi^2*s.val))
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity [Real.pi_pos, s.property]
  refine ⟨Γ, hΓ, ?_⟩
  intro i g w L hL j x τ G Q c t T a r hz hp hτ V _ _ m χ ψ u v S B D H C
  have hc : 0 < c := packet7Radius_pos G
  have ht : 0 < t := by dsimp [t]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hΔ := Q.sqrtDisc_pos
  let z := nativeStepRatio G g j
  let k (ch : Bool) : ℤˣ := if ch then 1 else -1
  let F (ch : Bool) := Q.shellMultiplier c j z (k ch)
  let M (ch : Bool) (p : ℝ × ℝ) := F ch p ^ 2 *
    (sourceBilinearPhase p p x -
      sourceBilinearPhase (adaptedMode L (0,0)) (adaptedMode L (0,0)) x)
  let f (ch : Bool) (p : ℝ × ℝ) := F ch p + τ * (if k ch = w then M ch p else 0)
  let h (ch : Bool) (p : ℝ × ℝ) := (Q.sqrtDisc / t : ℝ) * (f ch p)
  let K (ch : Bool) (y : ℝ × ℝ) := torusProbeKernel c L (h ch) ((-t⁻¹) • y)
  have hKcov (p q : Fin m) :
      C p q = if χ p = ψ q then -K (χ p) (u p-v q) else 0 := by
    have hC : C p q = if χ p = ψ q then -(Q.sqrtDisc : ℂ) / (t : ℂ) *
        torusProbeKernel c L (f (χ p)) (t⁻¹ • (v q-u p)) else 0 :=
      nativeCenteredRetainedProbe_contract G g w hL j x τ (χ p) (ψ q) (u p) (v q)
    rw [hC]
    by_cases hc' : χ p = ψ q
    · simp only [hc', ite_true]
      have hy : (-t⁻¹) • (u p-v q) = t⁻¹ • (v q-u p) := by
        rw [neg_smul, ← smul_neg, neg_sub]
      have hscale (ch : Bool) (y : ℝ × ℝ) :
          torusProbeKernel c L (h ch) y =
            ((Q.sqrtDisc / t : ℝ) : ℂ) * torusProbeKernel c L (f ch) y := by
        simp only [torusProbeKernel, h, mul_assoc, ← Finset.mul_sum]
        ac_rfl
      dsimp only [K]
      have hcast : ((Q.sqrtDisc / t : ℝ) : ℂ) = (Q.sqrtDisc : ℂ) / (t : ℂ) :=
        Complex.ofReal_div _ _
      rw [hy, hscale, hcast]
      ring
    · simp only [hc', if_false]
  have hmass (ch : Bool) : (L ^ 2)⁻¹ * ∑ n ∈ irModes c L, ‖h ch (adaptedMode L n)‖ ≤ Γ*r := by
    let σ := (L ^ 2)⁻¹
    let X := ‖x.1‖ + ‖x.2‖
    let R := 192/(Real.pi^2*Q.sqrtDisc)
    let E := 9216/(Real.pi^2*Q.sqrtDisc^2)
    have hO : σ * (∑ n ∈ irModes c L, ‖F ch (adaptedMode L n)‖) ≤ R*(c*r) := by
      refine (Q.sum_norm_shellMultiplier_le_scale c hc hL j hz (k ch)).trans_eq ?_
      dsimp only [R, r]
      ring
    have hM : σ * ∑ n ∈ irModes c L, ‖M ch (adaptedMode L n)‖ ≤ E*(c*r*X) :=
      sum_norm_absorbedTorusShell_centeredMark_le Q hc hL j hz (k ch) (adaptedMode L (0,0)) x hp
    have hF : σ * ∑ n ∈ irModes c L, ‖f ch (adaptedMode L n)‖ ≤ (R+E)*(c*r) := by
      calc
        _ ≤ σ * ∑ n ∈ irModes c L, (‖F ch (adaptedMode L n)‖ + ‖τ‖ * ‖M ch (adaptedMode L n)‖) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
          refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
          rw [norm_mul]
          split_ifs <;> simp only [norm_zero, mul_zero, le_refl] <;> positivity
        _ = σ * (∑ n ∈ irModes c L, ‖F ch (adaptedMode L n)‖) +
            ‖τ‖ * (σ * ∑ n ∈ irModes c L, ‖M ch (adaptedMode L n)‖) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        _ ≤ R*(c*r) + ‖τ‖ * (E*(c*r*X)) := add_le_add hO
          (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
        _ = R*(c*r) + (E*(c*r)) * (‖τ‖ * X) := by ring
        _ ≤ _ := by
          have he : 0 ≤ E*(c*r) := by dsimp [E]; positivity [Real.pi_pos]
          linarith [mul_le_mul_of_nonneg_left hτ he]
    have hfactor : Q.sqrtDisc/t * ((R+E)*(c*r)) =
        2*(192/Real.pi^2 + 9216/(Real.pi^2*Q.sqrtDisc))*r := by
      dsimp only [R, E, t]
      field_simp [Real.pi_ne_zero, hΔ.ne', hc.ne']
    have hd := packet7C3SelectedChart_sqrtDisc_ge P i
    change s.val ≤ Q.sqrtDisc at hd
    have hE := div_le_div_of_nonneg_left (show 0 ≤ (9216 : ℝ) by norm_num)
      (mul_pos (sq_pos_of_pos Real.pi_pos) s.property)
      (mul_le_mul_of_nonneg_left hd (sq_nonneg Real.pi))
    calc
      _ = Q.sqrtDisc/t * (σ * ∑ n ∈ irModes c L, ‖f ch (adaptedMode L n)‖) := by
        simp only [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hΔ.le ht.le),
          ← Finset.mul_sum, σ]
        ring
      _ ≤ Q.sqrtDisc/t * ((R+E)*(c*r)) := mul_le_mul_of_nonneg_left hF (by positivity)
      _ = _ := hfactor
      _ ≤ Γ*r := by dsimp only [Γ]; gcongr
  choose A Fv hAB hA hB using fun ch =>
    infraredDiscreteGram_representation (irModes c L)
      (adaptedMode L) (L^2)⁻¹ (by positivity) (h ch)
  have hGram (ch : Bool) (x y : ℝ × ℝ) :
      K ch (x-y) = ⟪A ch ((-t⁻¹) • x), Fv ch ((-t⁻¹) • y)⟫_ℂ := by
    simp only [K, smul_sub, torusProbeKernel]
    exact hAB ch _ _
  have hDet := residualIntegral_le_of_signedChiralGram K (Γ*r) (mul_nonneg hΓ.le hr.le)
    (fun ch y => A ch ((-t⁻¹) • y)) (fun ch y => Fv ch ((-t⁻¹) • y)) hGram
    (fun ch y => (hA ch _).trans_le (hmass ch))
    (fun ch y => (hB ch _).trans_le (hmass ch)) χ ψ u v S B D H
  have hC : C = Matrix.of (fun p q => if χ p = ψ q then -K (χ p) (u p-v q) else 0) :=
    Matrix.ext hKcov
  rwa [hC]

end TiltedIsing.Impl.Reference.Packet7R1
