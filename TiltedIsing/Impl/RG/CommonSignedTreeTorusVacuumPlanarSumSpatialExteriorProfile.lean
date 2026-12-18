-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExteriorLimit
public import TiltedIsing.Impl.RG.FirstStepFamilyData
public import TiltedIsing.Impl.RG.FirstParametersProfile
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import Mathlib.Tactic

/-! # The actual exterior convolution in a moving Fermi chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory Lozenge
open scoped Topology

/-- The exterior row has an absolutely convergent Fourier
series on the physical square, with its original multiplier. -/
theorem vacuumPlanarSpatial_externalFourier_of_profile
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k) :
    Summable (fun x => ‖K.externalKernel z x‖) ∧
    ∀ k, |k.1| ≤ Real.pi ∧ |k.2| ≤ Real.pi →
      (∑' y : ℤ × ℤ, K.externalKernel z y *
        Complex.exp (-Complex.I * (momentumPairing k (rgIntegerDisplacement y) : ℂ))) =
          K.externalMultiplier z k := by
  let ζ := firstParametersProfile
  let d := 2 * C.scale
  let F := firstIntegrationExternalCutoffSymbol K.weights ζ.toFun d
  have hd : 0 < d := mul_pos (by norm_num) C.scale_pos
  have h₀ : ∀ y, K.externalKernel z y = shellInverseFourierInterpolation F (rgIntegerDisplacement y) := by
    intro y
    rw [K.external_fourier, funext hprofile]
    have h := firstStepFamily_periodicExternal_fourier K.weights ζ.support hd hsmall 0 y
    simpa only [Fin.val_zero, pow_zero, one_mul, firstIntegrationExternalKernel, F, rgIntegerDisplacement] using h.symm
  have hsum : Summable fun x => ‖K.externalKernel z x‖ := by
    apply (K.external_summable z).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    apply le_mul_of_one_le_left (norm_nonneg _)
    unfold firstIntegrationSpatialWeight
    exact Real.one_le_exp (mul_nonneg C.externalExponent_pos.le (Real.sqrt_nonneg _))
  refine ⟨hsum, fun k hk => ?_⟩
  have hcompact : HasCompactSupport ζ.toFun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ζ.support
  have hc : Continuous F := by
    have hp := (firstIntegrationExternalChart_regular K.weights ζ.gevrey.1 hcompact d hd
      (liquidRootPlus K.weights) 0).1
    have hm := (firstIntegrationExternalChart_regular K.weights ζ.gevrey.1 hcompact d hd
      (liquidRootMinus K.weights) 0).1
    have hF : F = firstIntegrationExternalChartSymbol K.weights ζ.toFun d (liquidRootPlus K.weights) 0 +
        firstIntegrationExternalChartSymbol K.weights ζ.toFun d (liquidRootMinus K.weights) 0 := by
      ext q
      simp only [Pi.add_apply, firstIntegrationExternalChartSymbol, Fin.val_zero, pow_zero, one_mul, F,
        firstIntegrationExternalCutoffSymbol]
    rw [hF]
    exact hp.add hm
  have hz := firstStepFamily_external_zero_boundary K.weights ζ.support hd hsmall
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart F x = 0 := by
    obtain ⟨i, hi⟩ := hx
    apply hz
    rw [Prod.norm_def]
    fin_cases i
    · change 1 / 2 ≤ |x 0| at hi
      apply le_max_of_le_left
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc
        Real.pi = 2 * Real.pi * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
    · change 1 / 2 ≤ |x 1| at hi
      apply le_max_of_le_right
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc
        Real.pi = 2 * Real.pi * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hK : k ∈ momentumSquare :=
    ⟨abs_le.mp hk.1, abs_le.mp hk.2⟩
  have hsumF : Summable (fun z : ℤ × ℤ => shellInverseFourierInterpolation F (z.1,z.2)) := by
    change Summable (fun z : ℤ × ℤ => shellInverseFourierInterpolation F (rgIntegerDisplacement z))
    rw [← funext h₀]
    exact hsum.of_norm
  simp_rw [h₀]
  exact (infraredSymbol_lattice_fourier F hc hseam hsumF k hk).trans
      ((hprofile k).trans (firstStepFamily_centered_eq_on_square F hz k hK)).symm

/-- The exact smoothed pullback at the two labelled endpoints in a
moving chart. The phase is attached at the slow positions before
exhaustion. The relative Fourier multiplier of the two exterior legs
is evaluated at the translated physical momentum. -/
theorem vacuumPlanarSpatial_movingExterior_tendsto_of_plateau
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (z : ι)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale D.weights)
    (hprofile : ∀ k, D.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (p : ℝ × ℝ) (B : ℝ × ℝ → ℂ) (hB : Integrable B (volume.prod volume))
    (hband : ∀ q, B q ≠ 0 → |(p+q).1| ≤ Real.pi ∧ |(p+q).2| ≤ Real.pi)
    (hplateau : ∀ q, B q ≠ 0 → D.externalMultiplier z (p+q) = 1)
    (K : (V : Finset (ℤ × ℤ)) → V → V → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hK : ∀ V x y, ‖K V x y‖ ≤ M) :
    let e (t : ℤ × ℤ) := Complex.exp (Complex.I * (momentumPairing p (rgIntegerDisplacement t) : ℂ))
    let v (x : ℤ × ℤ) := shellInverseFourierInterpolation B (rgIntegerDisplacement x)
    (∀ x, ‖v x‖ ≤ M) →
    (∀ x y, Tendsto
      (fun V : Finset (ℤ × ℤ) => if hx : x ∈ V then if hy : y ∈ V then
        K V ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0) atTop (𝓝 (v (x-y)))) →
    ∀ x y, Tendsto (fun V : Finset (ℤ × ℤ) =>
      ∑ b : V, ∑ w : V, D.externalKernel z (x-b.val) * e b.val *
        K V b w * (D.externalKernel z (w.val-y) * e (-w.val))) atTop (𝓝 (e (x-y) * v (x-y))) := by
  intro e v hV hlim x y
  let a (t : ℤ × ℤ) := D.externalKernel z t * e (-t)
  obtain ⟨hs, hF⟩ := vacuumPlanarSpatial_externalFourier_of_profile D z hsmall hprofile
  have hn (t : ℤ × ℤ) : ‖e t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have ha : Summable (fun t => ‖a t‖) := by simpa only [a, norm_mul, hn, mul_one] using hs
  have hFourier (q : ℝ × ℝ) (hq : B q ≠ 0) :
      (∑' t, a t * Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement t) : ℂ))) =
        D.externalMultiplier z (p+q) := by
    rw [← hF _ (hband q hq)]
    apply tsum_congr
    intro t
    rw [show a t = D.externalKernel z t * e (-t) from rfl, mul_assoc]
    congr 1
    unfold e
    rw [← Complex.exp_add]
    congr 1
    simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
      Prod.snd_neg, Int.cast_neg]
    push_cast
    ring
  have hsmeared := vacuumPlanarSpatial_smoothedCutoff_tendsto_of_fourierPlateau a
    (fun q => D.externalMultiplier z (p+q)) B ha hB hFourier hplateau K M hM hK hV hlim x y
  refine (tendsto_const_nhds.mul hsmeared).congr' (Eventually.of_forall fun V => ?_)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro w _
  have hphase : e (x-y) * e (-(x-b.val)) * e (-(w.val-y)) = e b.val * e (-w.val) := by
    have hmul (s t : ℤ × ℤ) : e s * e t = e (s+t) := by
      unfold e
      rw [← Complex.exp_add]
      congr 1
      simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_add, Prod.snd_add, Int.cast_add]
      push_cast
      ring
    rw [hmul, hmul, hmul]
    congr 1
    abel
  calc
    _ = (e (x-y) * e (-(x-b.val)) * e (-(w.val-y))) *
        (D.externalKernel z (x-b.val) * K V b w * D.externalKernel z (w.val-y)) := by
      dsimp only [a]
      ring
    _ = _ := by rw [hphase]; ring

/-- At sufficiently small outer scale, the actual zero-displacement
exterior coefficient has norm strictly below one. Compressing to
one site therefore changes the unary retained pair: its contact
multiplier is the square of this coefficient. -/
theorem vacuumPlanarSpatial_externalKernel_center_small
    (w : LiquidHoneycombWeights) :
    ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ {ι : Type} {C : FirstStepFamilyConstants}
        (D : FirstStepFamilyData ι C) (z : ι),
      D.weights = w → 2 * C.scale ≤ d₀ →
      2 * C.scale < firstIntegrationBoundaryScale w →
      (∀ k, D.externalMultiplier z k =
        firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) →
      ‖D.externalKernel z 0‖ < 1 := by
  obtain ⟨B,c,hB,hc,hMass⟩ := firstIntegrationExternalKernel_bounds w firstParametersProfile.gevrey
    firstParametersProfile.support
  let d₀ := min 1 ((2*B)⁻¹)
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  refine ⟨d₀,hd₀,?_⟩
  intro ι C D z _ hscale hsmall hprofile
  let d := 2 * C.scale
  have hd : 0 < d := mul_pos (by norm_num) C.scale_pos
  have hd1 : d ≤ 1 := hscale.trans (min_le_left _ _)
  have hd2 : d ≤ (2*B)⁻¹ := hscale.trans (min_le_right _ _)
  have hrow := (hMass d hd hd1 0 0 (by positivity)).1 0
  have he : D.externalKernel z 0 = firstIntegrationExternalKernel w firstParametersProfile.toFun d 0 0 := by
    rw [D.external_fourier, funext hprofile]
    symm
    simpa only [Fin.val_zero, pow_zero, one_mul, d] using
      firstStepFamily_periodicExternal_fourier w firstParametersProfile.support hd hsmall 0 0
  rw [he]
  have hB2 : 0 < 2 * B := by positivity
  have haux : 2*B*d ≤ 1 := by
    have h : d ≤ 1 / (2 * B) := by rw [one_div]; exact hd2
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hB2).mp h)
  have hdSq : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  have hcenter : ‖firstIntegrationExternalKernel w firstParametersProfile.toFun d 0 0‖ ≤ B * d^2 := by
    simpa [momentumNorm] using hrow
  exact hcenter.trans_lt (by nlinarith [mul_le_mul_of_nonneg_left hdSq hB.le])

end TiltedIsing.Impl.RG.Packet3

