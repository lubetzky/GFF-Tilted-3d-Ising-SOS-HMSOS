-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLocalizedPeriodicExit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalShellCutoff
import TiltedIsing.Impl.RG.SourceTransportComparison

/-! # The physical UV cutoff for the Taylor-localized Route B receiver -/

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ
local notation "Pl" => ReferenceSamplingPlane

/-- Coupling the three edge-colour profiles preserves their Fourier band. -/
theorem routeB_coupled_fourierSupported_of_sourceBand
    {ρ : ℝ} (c : Fin 3 → Bool → ℂ) (a : Profiles 2)
    (ha : ∀ i, Packet9SourceBandTest ρ (a i)) :
    Packet9FourierSupportedIn ρ (coupled c a) := by
  intro i ω k hk
  let q : Pl := (2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![k.1,k.2] : Pl)
  have hnorm : ‖q‖ = GMT20Parameters.planeNorm k / (2 * Real.pi) := by
    rw [show ‖q‖ = |(2 * Real.pi)⁻¹| * ‖(WithLp.toLp 2 ![k.1,k.2] : Pl)‖ by
      simp only [q, norm_smul, Real.norm_eq_abs]]
    rw [abs_of_pos (by positivity), EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [GMT20Parameters.planeNorm, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_comm]
  have hq : q ∉ packet9BandBall ρ := by
    rw [packet9BandBall, Metric.mem_ball, dist_zero_right, hnorm]
    exact not_lt_of_ge (div_le_div_of_nonneg_right hk (by positivity))
  change 𝓕 (⇑(coupled c a i ω) : Pl → ℂ) q = 0
  rw [← SchwartzMap.fourier_coe]
  have h : 𝓕 (coupled c a i ω) = ∑ col, c col ω • 𝓕 (a i col) := by
    simp only [coupled, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum, map_smul]
  rw [h]
  simp only [sum_apply]
  refine Finset.sum_eq_zero fun col _ => ?_
  have hz : 𝓕 (⇑(a i col) : Pl → ℂ) q = 0 := by
    by_contra hn
    exact hq ((ha i col).2 (subset_tsupport _ (Function.mem_support.mpr hn)))
  rw [smul_apply, SchwartzMap.fourier_coe, hz, smul_zero]

/-- The fixed-period scalar cutoff limit in the localized periodic exit
follows from the physical UV ball and the signed native ratio prefix. -/
theorem routeB_localizedPeriodicScalarExit_of_physicalBall_and_signedRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : State)
    (c : Fin 3 → Bool → ℂ) (a : Profiles 2) {ρ : ℝ}
    (ha : ∀ i, Packet9SourceBandTest ρ (a i))
    (U : Window → SelectedPlaneWords) (period : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (price : SelectedP180ScalarOccurrence → ℝ≥0∞) (hp : (∑' o, price o) ≠ ⊤)
    {R : ℝ≥0} (hg : ‖(g : ℂ)‖₊ < R)
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p R)
    (hRatio : ∀ k ≤ j, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/2) :
    let s := packet7InitialRadius D / 2
    let scale : ℂ := (s : ℂ)^2
    let J := coupled c a
    let P := packet7C3Parameters D
    let B (k : ℝ × ℝ) := (2 * Real.pi)⁻¹ • packet8Coords.symm k
    let φ (col : Colour) (p : ℝ × ℝ) :=
      𝓕 (a 0 (col 0) : Pl → ℂ) (B (P.chart p)) *
        𝓕 (a 1 (col 1) : Pl → ℂ) (B (-(P.chart p)))
    let T (L : ℝ) (col : Colour) (x : Pos 0 2) :=
      packet8PeriodicShellTest s L (φ col) (x (.inr 0) - x (.inr 1))
    let G (col : Colour) (x : Pos 0 2) :=
      ∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
    let NRow (L : ℝ) (hL : 0 < L) (N : ℕ) (o : SelectedP180ScalarOccurrence) :=
      selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o
    let PRow (o : SelectedP180ScalarOccurrence) :=
      selectedP180PlaneOccurrenceTerm D g j (receiverWords D g c j (V j)) o.1 (.inr 1) o.2
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      (∀ o, (NRow L hL N o).variation univ ≤ price o) ∧
      gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j) =
        scale * ∑' o, ∫ᵛ x, T L o.1 x ∂[Bmul; NRow L hL N o]) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ o,
      Tendsto (fun N => VectorMeasure.etvDist (NRow L hL N o) (period L o)) atTop (𝓝 0)) →
    (∀ᶠ L : ℝ in atTop, ∀ o, (period L o).variation univ ≤ price o) →
    (∀ o, (PRow o).variation univ ≤ price o ∧
      Tendsto (fun L => VectorMeasure.etvDist (period L o) (PRow o)) atTop (𝓝 0)) →
    (∀ E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => PRow ⟨col,o⟩ E)
        (V j 0 2 Fin.elim0 col E)) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ k ≤ j, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) ∧
      (∀ k ≤ j, Tendsto (fun N => zAt (⟨D,L,hL,N⟩ : Window) g k) atTop
        (𝓝 (nativeStepRatio D (g : ℂ) k)))) →
    Tendsto (packet9ShellScalarAt D g J j) atTop
      (𝓝 (scale * ∑ col : Colour, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col])) ∧
    packet9PlaneShell D g J j =
      scale * ∑ col : Colour, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col] := by
  intro s scale J P B φ T G NRow PRow F hCut hCutVar hPeriod hPlane hStep hPrefix
  refine routeB_localizedPeriodicScalarExit_of_windowReadout_and_variation
    D g j V c a ha U period price hp hCut hCutVar hPeriod hPlane hStep ?_
  have hs : 0 < s := packet7InitialRadius_half_pos D
  filter_upwards [hPrefix, eventually_ge_atTop s⁻¹] with L hLprefix hlarge
  intro hL
  have hSide : 1 ≤ s * L := by
    simpa only [mul_inv_cancel₀ hs.ne'] using mul_le_mul_of_nonneg_left hlarge hs.le
  exact packet9ShellReadout_tendsto_of_physicalBall_and_nativePrefix D g L hL j
    (fun {_} => hBall) hSide hg (routeB_coupled_fourierSupported_of_sourceBand c a ha)
    hRatio (hLprefix hL).1 (hLprefix hL).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
