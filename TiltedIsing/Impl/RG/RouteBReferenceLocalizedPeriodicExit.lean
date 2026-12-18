-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLocalizedScalarExit
public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicTest
import TiltedIsing.Impl.RG.RouteBReferencePairSpectrum

/-! # The periodic scalar test on the Taylor-localized Route B receiver -/

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ
local notation "Pl" => ReferenceSamplingPlane

/-- The periodic test gives the UV-first scalar exit for the Taylor-localized
receiving words used by the restored Route B full readout. -/
theorem routeB_localizedPeriodicScalarExit_of_windowReadout_and_variation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : State)
    (c : Fin 3 → Bool → ℂ) (a : Profiles 2) {ρ : ℝ}
    (ha : ∀ i, Packet9SourceBandTest ρ (a i))
    (U : Window → SelectedPlaneWords) (period : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (price : SelectedP180ScalarOccurrence → ℝ≥0∞) (hp : (∑' o, price o) ≠ ⊤) :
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
      Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
        (𝓝 (packet9ShellScalarAt D g J j L))) →
    Tendsto (packet9ShellScalarAt D g J j) atTop
      (𝓝 (scale * ∑ col : Colour, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col])) ∧
    packet9PlaneShell D g J j =
      scale * ∑ col : Colour, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col] := by
  intro s scale J P B φ T G NRow PRow F hCut hCutVar hPeriod hPlane hStep hUV
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := P.chart
      invFun := P.chartInv
      left_inv := P.chartInv_chart
      right_inv := P.chart_chartInv
      continuous_toFun := by unfold GMT20Parameters.chart; fun_prop
      continuous_invFun := by unfold GMT20Parameters.chartInv; fun_prop }
  have hNZ : ((2 * Real.pi : ℝ)⁻¹) ≠ 0 := by positivity
  let b : (ℝ × ℝ) ≃ₜ Pl := packet8Coords.symm.toHomeomorph.trans
    (Homeomorph.smulOfNeZero _ hNZ)
  have hφ (col : Colour) : Continuous (φ col) := by
    change Continuous (fun p => 𝓕 (a 0 (col 0) : Pl → ℂ) (b (e p)) *
      𝓕 (a 1 (col 1) : Pl → ℂ) (b (-(e p))))
    simp only [← SchwartzMap.fourier_coe]
    exact ((𝓕 (a 0 (col 0))).continuous.comp (b.continuous.comp e.continuous)).mul
      ((𝓕 (a 1 (col 1))).continuous.comp (b.continuous.comp e.continuous.neg))
  have hc (col : Colour) : HasCompactSupport (φ col) :=
    ((ha 0 (col 0)).1.comp_homeomorph (e.trans b)).mul_right
  have htest (col : Colour) := packet8PeriodicShellTest_tendsto s (φ col) (hφ col) (hc col)
  choose C hC hbound using fun col => (htest col).2.2
  let A := ∑ col, C col
  have hA : 0 ≤ A := Finset.sum_nonneg fun col _ => hC col
  have hT : ∀ᶠ L : ℝ in atTop, ∀ col, Measurable (T L col) ∧ ∀ x, ‖T L col x‖ ≤ A := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_all.mpr hbound] with L hL hB
    intro col
    refine ⟨(htest col).1 L hL |>.measurable.comp ?_, fun x => (hB col _).trans ?_⟩
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
    · exact Finset.single_le_sum (fun col _ => hC col) (Finset.mem_univ col)
  have hG (col : Colour) (x : Pos 0 2) : Tendsto (fun L => T L col x) atTop (𝓝 (G col x)) := by
    have h := routeB_pairKernel_eq_compactFourier D (a 0 (col 0)) (a 1 (col 1)) x
    change G col x = _ at h
    rw [h]
    exact (htest col).2.1 (x (.inr 0) - x (.inr 1))
  exact routeB_localizedScalarExit_of_windowReadout_and_variation
    D g j V c a U period T hA price hp hT hG hCut hCutVar hPeriod hPlane hStep hUV

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
