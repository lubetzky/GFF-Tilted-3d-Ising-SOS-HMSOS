-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredResponse
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import TiltedIsing.Impl.Reference.SelectedCenteredLine
import TiltedIsing.Impl.Reference.ContinuumSourceSelfContraction
import Mathlib.Tactic

/-! # Restored position contraction of the centered shell pencil -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem retainedProbe_contract_of_multiplier
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (m : ℤˣ → ℝ × ℝ → ℂ) (χ ψ : Bool) (x y : ℝ × ℝ) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    (∑ i, packet7C3RetainedPositionProbe c L T a (χ,true) x (phiIdx i false) *
      (((L : ℂ)^2 / (s : ℂ)) *
        m ((irEquiv c L).symm i).2 (adaptedMode T ((irEquiv c L).symm i).1.val)) *
      packet7C3RetainedPositionProbe c L T a (ψ,false) y (phiIdx i true)) =
      if χ = ψ then -(P.sqrtDisc : ℂ) *
        torusProbeKernel 2 T (m (if χ then 1 else -1)) (y-x) else 0 := by
  classical
  intro c T a
  let u (χ : Bool) : ℤˣ := if χ then 1 else -1
  have hunit (k : ℤˣ) (b : Bool) : decide (k = 1) = b ↔ k = u b := by
    cases b <;> rcases Int.units_eq_one_or k with h | h <;> simp [u,h]
  have hβ (i : Fin (irDim c L)) :
      packet7C3RetainedPositionProbe c L T a (χ,true) x (phiIdx i false) =
        if ((irEquiv c L).symm i).2 = u χ then
          (-a⁻¹) * ((T : ℂ)^2)⁻¹ *
            Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val x)
        else 0 := by
    simpa only [hunit, Prod.snd, Prod.fst, Bool.not_true, ite_true] using
      wardRetainedPositionProbe_apply c L T a (χ,true) x i
  have hψ (i : Fin (irDim c L)) :
      packet7C3RetainedPositionProbe c L T a (ψ,false) y (phiIdx i true) =
        if ((irEquiv c L).symm i).2 = u ψ then
          a⁻¹ * ((T : ℂ)^2)⁻¹ *
            Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val (-y))
        else 0 := by
    simpa only [hunit, Prod.snd, Prod.fst, Bool.not_false, Bool.false_eq_true, ite_false] using
      wardRetainedPositionProbe_apply c L T a (ψ,false) y i
  simp_rw [hβ, hψ]
  rw [← (irEquiv c L).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, Finset.sum_ite_irrel]
  by_cases h : χ = ψ
  · subst ψ
    rw [if_pos rfl, Finset.sum_eq_single (u χ)]
    · rw [torusProbeKernel, ← mul_assoc, Finset.mul_sum]
      change _ = ∑ n ∈ irModes 2 T, _
      rw [← nativeUVC3_irModes_dilate s L hs hL, ← Finset.sum_coe_sort (irModes c L)]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [if_pos rfl]
      have ha : a⁻¹ ^ 2 = (s : ℂ)^3 * (P.sqrtDisc : ℂ) := by
        dsimp only [a]
        rw [inv_inv, ← Complex.ofReal_pow,
          Real.sq_sqrt (by have := P.sqrtDisc_pos; positivity), Complex.ofReal_mul, Complex.ofReal_pow]
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hs hL).ne'
      rw [show (if χ then (1 : ℤˣ) else -1) = u χ from rfl]
      conv_rhs => rw [← wardTransportedProbe_phase_mul]
      push_cast
      calc
        _ = -(a⁻¹ ^ 2) * (((T : ℂ)^2)⁻¹)^2 * ((L : ℂ)^2 / (s : ℂ)) *
            (m (u χ) (adaptedMode T n.val) *
              (Complex.exp (referenceDensityTorusRawFourierPhase T n.val x) *
               Complex.exp (referenceDensityTorusRawFourierPhase T n.val (-y)))) := by ring
        _ = _ := by
          rw [ha]
          simp only [T, Complex.ofReal_mul]
          field_simp [hs',hL',hT']
    · intro k _ hk
      simp [hk]
    · intro hk
      exact (hk (Finset.mem_univ _)).elim
  · rw [if_neg h]
    have hu : u χ ≠ u ψ := by
      cases χ <;> cases ψ <;> simp_all [u]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = u χ
    · have hk' : k ≠ u ψ := fun he => hu (hk.symm.trans he)
      simp [hk']
    · simp [hk]

private theorem torusProbeKernel_dilate (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    torusProbeKernel 2 (s*L) (fun q => (s : ℂ) * m (s • q)) x =
      (s : ℂ)⁻¹ * torusProbeKernel (2*s) L m (s⁻¹ • x) := by
  unfold torusProbeKernel
  rw [← nativeUVC3_irModes_dilate s L hs hL]
  have hphase (n : ℤ × ℤ) : momentumPairing (adaptedMode (s*L) n) x =
      momentumPairing (adaptedMode L n) (s⁻¹ • x) := by
    rw [nativeUVC3_adaptedMode_dilate s L hs hL]
    simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  simp_rw [← nativeUVC3_adaptedMode_dilate s L hs hL, hphase, mul_assoc]
  rw [← Finset.mul_sum]
  simp only [← mul_assoc, mul_pow, mul_inv_rev, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp [hs']

/-- Contract the actual centered covariance pencil on the C.3 restart
probes. The shell and mark are sampled after the same length dilation
as the incoming coefficient. In the original length units, the
field and area factors give `-sqrtDisc / s` times the position line (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredRetainedProbe_contract
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (χ ψ : Bool) (u v : ℝ × ℝ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let z := nativeStepRatio G g j
    let m (k : ℤˣ) (p : ℝ × ℝ) :=
      let F := P.shellMultiplier c j z k p
      let p₀ := adaptedMode L (0,0)
      let δ := sourceBilinearPhase p p x - sourceBilinearPhase p₀ p₀ x
      F + τ * (if k = w then F^2 * δ else 0)
    (∑ i, packet7C3RetainedPositionProbe c L T a (χ,true) u (phiIdx i false) *
      (nativeReceivingCovariance G g L j i *
        (1 + τ * nativeCenteredCovarianceDirection G g w L j x i)) *
      packet7C3RetainedPositionProbe c L T a (ψ,false) v (phiIdx i true)) =
      if χ = ψ then -(P.sqrtDisc : ℂ) / (s : ℂ) *
        torusProbeKernel c L (m (if χ then 1 else -1)) (s⁻¹ • (v-u)) else 0 := by
  intro P c s T a z m
  have hc : 0 < c := packet7Radius_pos G
  have hs : 0 < s := by dsimp [s]; positivity
  have hTwo : 2*s = c := by dsimp [s]; ring
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hCov (i : Fin (irDim c L)) :
      nativeReceivingCovariance G g L j i *
        (1 + τ * nativeCenteredCovarianceDirection G g w L j x i) =
        ((L : ℂ)^2 / (s : ℂ)) *
          ((s : ℂ) * m ((irEquiv c L).symm i).2 (s • adaptedMode T ((irEquiv c L).symm i).1.val)) := by
    obtain ⟨k, rfl⟩ := (irEquiv c L).surjective i
    have hk := nativeCenteredCovariancePencil_eq_multiplier G g w k.2 L j x τ _ k.1.property
    simp only [Equiv.symm_apply_apply]
    rw [hk]
    dsimp only [m, T, P, c, z]
    rw [← nativeUVC3_adaptedMode_dilate s L hs hL]
    field_simp [hs']
  simp_rw [hCov]
  have H := retainedProbe_contract_of_multiplier P s L hs hL
    (fun k q => (s : ℂ) * m k (s • q)) χ ψ u v
  dsimp only at H
  rw [torusProbeKernel_dilate s L hs hL, hTwo] at H
  simpa only [div_eq_mul_inv, mul_assoc] using H

/-- The exact restored contraction of the centered native pencil has
a signed limit at fixed depth and positions. The subtraction continues
to use the finite probe phase until it tends to the zero-momentum phase. -/
theorem tendsto_nativeCenteredRetainedProbe_contract
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio G g j‖ < 1)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (χ ψ : Bool) (u v : ℝ × ℝ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let s := c/2
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let k : ℤˣ := if χ then 1 else -1
    let F := P.shellMultiplier c j (nativeStepRatio G g j) k
    let y := s⁻¹ • (v-u)
    let A := shellInverseFourierInterpolation F y
    let B := shellInverseFourierInterpolation
      (fun p => F p ^ 2 * (sourceBilinearPhase p p x - sourceBilinearPhase 0 0 x)) y
    Tendsto (fun L : ℝ => ∑ i, packet7C3RetainedPositionProbe c L (s*L) a (χ,true) u (phiIdx i false) *
      (nativeReceivingCovariance G g L j i *
        (1 + τ * nativeCenteredCovarianceDirection G g w L j x i)) *
      packet7C3RetainedPositionProbe c L (s*L) a (ψ,false) v (phiIdx i true))
      atTop (𝓝 (if χ = ψ then -(P.sqrtDisc : ℂ) / (s : ℂ) *
        (A + (if k = w then τ else 0) * B) else 0)) := by
  intro P c s a k F y A B
  have hc : 0 < c := packet7Radius_pos G
  let M (L : ℝ) (p : ℝ × ℝ) := F p ^ 2 *
    (sourceBilinearPhase p p x - sourceBilinearPhase (adaptedMode L (0,0)) (adaptedMode L (0,0)) x)
  have hA : Tendsto (fun L : ℝ => torusProbeKernel c L F y) atTop (𝓝 A) :=
    tendsto_positionPropagator_absorbedPlanarShell P hc hz j k y
  have hB : Tendsto (fun L : ℝ => torusProbeKernel c L (M L) y) atTop (𝓝 B) :=
    tendsto_absorbedTorusShell_centeredMark P hc j hz k y x
  let b : ℂ := if k = w then τ else 0
  have hmark (L : ℝ) (p : ℝ × ℝ) :
      τ * (if k = w then M L p else 0) = b * M L p := by
    by_cases hk : k = w <;> simp [b, hk]
  have hlin (L : ℝ) : torusProbeKernel c L (fun p => F p + τ *
        (if k = w then M L p else 0)) y =
      torusProbeKernel c L F y + b * torusProbeKernel c L (M L) y := by
    simp_rw [hmark]
    unfold torusProbeKernel
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  by_cases h : χ = ψ
  · rw [if_pos h]
    refine ((hA.add (hB.const_mul b)).const_mul
      (-(P.sqrtDisc : ℂ) / (s : ℂ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have H := nativeCenteredRetainedProbe_contract G g w hL j x τ χ ψ u v
    dsimp only at H
    rw [if_pos h] at H
    change _ = -(P.sqrtDisc : ℂ) / (s : ℂ) * torusProbeKernel c L
      (fun p => F p + τ * (if k = w then M L p else 0)) y at H
    rw [hlin] at H
    exact H.symm
  · rw [if_neg h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have H := nativeCenteredRetainedProbe_contract G g w hL j x τ χ ψ u v
    dsimp only at H
    rw [if_neg h] at H
    exact H.symm

end TiltedIsing.Impl.Reference.Packet7R1
