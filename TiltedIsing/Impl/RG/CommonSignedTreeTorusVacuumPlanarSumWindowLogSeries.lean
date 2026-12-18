-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowNonvanishing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBasedReadout
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # Mixed readout of normally convergent scalar connected orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann
open scoped Topology FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarWindowLogRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- Two differentiation steps can use separate summable majorants on
the same open source neighbourhood. The mark directions may coincide. -/
theorem vacuumPlanar_directionalTwo_tsum_of_localBounds
    {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (U : Set X) (hU : IsOpen U) (hc : IsPreconnected U) {x : X} (hx : x ∈ U)
    (a b : X) (c : I → X → ℂ) (M N : I → ℝ)
    (hM : Summable M) (hN : Summable N) (hs : Summable (fun i => c i x))
    (hd : ∀ i y, y ∈ U → DifferentiableAt ℂ (c i) y)
    (he : ∀ i y, y ∈ U → DifferentiableAt ℂ (fun z => fderiv ℂ (c i) z b) y)
    (hb : ∀ i y, y ∈ U → ‖fderiv ℂ (c i) y‖ ≤ M i)
    (hab : ∀ i y, y ∈ U → ‖fderiv ℂ (fun z => fderiv ℂ (c i) z b) y‖ ≤ N i) :
    sourceDirectionalDerivative [a,b] (fun y => ∑' i, c i y) x =
      ∑' i, sourceDirectionalDerivative [a,b] (c i) x := by
  let F (i : I) (y : X) := fderiv ℂ (c i) y
  let D (i : I) (y : X) := F i y b
  let eval (v : X) := ContinuousLinearMap.apply ℂ ℂ v
  have hF (y : X) (hy : y ∈ U) : Summable (fun i => F i y) :=
    Summable.of_norm_bounded hM (fun i => hb i y hy)
  have hg : (fun y => fderiv ℂ (fun z => ∑' i, c i z) y b) =ᶠ[𝓝 x]
      fun y => ∑' i, D i y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := hasFDerivAt_tsum_of_isPreconnected hM hU hc
      (fun i z hz => (hd i z hz).hasFDerivAt) hb hx hs hy
    rw [h.fderiv]
    exact (eval b).map_tsum (hF y hy)
  have hD : Summable (fun i => D i x) := (hF x hx).mapL (eval b)
  have h := hasFDerivAt_tsum_of_isPreconnected hN hU hc
    (fun i z hz => (he i z hz).hasFDerivAt) hab hx hD hx
  have hFD : Summable (fun i => fderiv ℂ (D i) x) :=
    Summable.of_norm_bounded hN (fun i => hab i x hx)
  simp only [sourceDirectionalDerivative]
  rw [hg.fderiv_eq, h.fderiv]
  exact (eval a).map_tsum hFD

/-- The based scalar logarithm selects the continuous sum of connected
orders near the basepoint. Both values are centred at that point. -/
theorem vacuumPlanar_basedLog_eq_centeredSeries_of_continuous
    {X : Type*} [TopologicalSpace X] {x : X} (f L : X → ℂ)
    (hL : ContinuousAt L x) (hExp : f =ᶠ[𝓝 x] fun y => Complex.exp (L y)) :
    (fun y => Complex.log (f y / f x)) =ᶠ[𝓝 x] fun y => L y - L x := by
  have him : ContinuousAt (fun y => (L y - L x).im) x :=
    Complex.continuous_im.continuousAt.comp (hL.sub continuousAt_const)
  have hI : ∀ᶠ y in 𝓝 x, (L y - L x).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    him.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  have hx := hExp.eq_of_nhds
  filter_upwards [hExp, hI] with y hy hiy
  rw [hy, hx, ← Complex.exp_sub, Complex.log_exp hiy.1 hiy.2.le]

/-- The connected scalar series of the same window insertion yields
the based-log readout, provided its first and second derivative
series have summable bounds on a common neighbourhood. -/
theorem vacuumPlanarWindow_basedLog_twoReadout_eq_orders_of_localBounds
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (Y : X → Algebra n)
    (U : Set X) (hU : IsOpen U) (hc : IsPreconnected U) {x : X} (hx : x ∈ U)
    (a b : X) (M N : ℕ → ℝ) (hM : Summable M) (hN : Summable N) :
    let f := gaussianCovarianceFunctional C
    let c (k : ℕ) (y : X) :=
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries f (Y y)) (k+1)
    (∀ y ∈ U, Summable (fun k => ‖c k y‖)) →
    (∀ k y, y ∈ U → DifferentiableAt ℂ (c k) y) →
    (∀ k y, y ∈ U → DifferentiableAt ℂ (fun z => fderiv ℂ (c k) z b) y) →
    (∀ k y, y ∈ U → ‖fderiv ℂ (c k) y‖ ≤ M k) →
    (∀ k y, y ∈ U → ‖fderiv ℂ (fun z => fderiv ℂ (c k) z b) y‖ ≤ N k) →
    let Z (y : X) := f (NormedSpace.exp (Y y))
    (2 : ℂ)⁻¹ * sourceDirectionalDerivative [a,b] (fun y => Complex.log (Z y / Z x)) x =
      ∑' k, (2 : ℂ)⁻¹ * sourceDirectionalDerivative [a,b] (c k) x := by
  intro f c hsum hd he hb hab Z
  let L (y : X) := ∑' k, c k y
  have hL := hasFDerivAt_tsum_of_isPreconnected hM hU hc
    (fun k y hy => (hd k y hy).hasFDerivAt) hb hx (hsum x hx).of_norm hx
  have hExp : Z =ᶠ[𝓝 x] fun y => Complex.exp (L y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    let d := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries f (Y y))
    have hzero : d 0 = 0 := by simp [d, firstSourceOrdinaryLogCoefficient]
    have hfinite : (∑' k, ENNReal.ofReal ‖c k y‖) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsum y hy)]
      exact ENNReal.ofReal_ne_top
    have hm := vacuumPlanarWindow_moment_eq_exp_of_logOrderMass C (Y y) hfinite
    change Z y = Complex.exp (∑' k, d k) at hm
    have hdSum : Summable d := (summable_nat_add_iff 1).mp (hsum y hy).of_norm
    rw [hdSum.tsum_eq_zero_add, hzero, zero_add] at hm
    exact hm
  have hC := vacuumPlanar_basedLog_eq_centeredSeries_of_continuous Z L hL.continuousAt hExp
  have h1 : (fun y => fderiv ℂ (fun z => Complex.log (Z z / Z x)) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℂ L y b := by
    filter_upwards [hC.fderiv (𝕜 := ℂ), hU.mem_nhds hx] with y hy hyU
    have hLy := hasFDerivAt_tsum_of_isPreconnected hM hU hc
      (fun k z hz => (hd k z hz).hasFDerivAt) hb hx (hsum x hx).of_norm hyU
    rw [hy, (hLy.sub_const (L x)).fderiv, hLy.fderiv]
  have hRead := vacuumPlanar_directionalTwo_tsum_of_localBounds U hU hc hx
    a b c M N hM hN (hsum x hx).of_norm hd he hb hab
  simp only [sourceDirectionalDerivative] at hRead ⊢
  rw [h1.fderiv_eq, hRead, tsum_mul_left]

end TiltedIsing.Impl.RG.Packet3

