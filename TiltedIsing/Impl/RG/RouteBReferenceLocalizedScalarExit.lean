-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLocalizedReadout
public import TiltedIsing.Impl.RG.RouteBReferenceScalarWindowLimit
import all TiltedIsing.Impl.RG.RouteBReferencePlaneExit
import TiltedIsing.Impl.RG.MarkedBudgetFullReadout

/-! # UV-first signed exit on the Taylor-localized receiving words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The finite-window scalar readout gives the UV-first exit on the
Taylor-localized receiving words of the supplied state, with the same
variation bound at both cutoffs and the scalar contact included. -/
theorem routeB_localizedScalarExit_of_windowReadout_and_variation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V : State)
    (c : Fin 3 → Bool → ℂ) (a : Profiles 2)
    (U : Window → SelectedPlaneWords) (period : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (T : ℝ → Colour → Pos 0 2 → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (price : SelectedP180ScalarOccurrence → ℝ≥0∞) (hp : (∑' o, price o) ≠ ⊤) :
    let J := coupled c a
    let G (col : Colour) (x : Pos 0 2) :=
      ∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
    let scale : ℂ := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    let R := receiverWords D g c j (V j)
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let NRow (L : ℝ) (hL : 0 < L) (N : ℕ) (o : SelectedP180ScalarOccurrence) :=
      selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o
    let PRow (o : SelectedP180ScalarOccurrence) :=
      selectedP180PlaneOccurrenceTerm D g j R o.1 (.inr 1) o.2
    (∀ᶠ L : ℝ in atTop, ∀ col, Measurable (T L col) ∧ ∀ x, ‖T L col x‖ ≤ C) →
    (∀ col x, Tendsto (fun L => T L col x) atTop (𝓝 (G col x))) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      (∀ o, (NRow L hL N o).variation univ ≤ price o) ∧
      gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j) =
        scale * ∑' o, ∫ᵛ x, T L o.1 x ∂[Bmul; NRow L hL N o]) →
    (∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) o,
      Tendsto (fun N => VectorMeasure.etvDist (NRow L hL N o) (period L o)) atTop (𝓝 0)) →
    (∀ᶠ L : ℝ in atTop, ∀ o, (period L o).variation univ ≤ price o) →
    (∀ o, (PRow o).variation univ ≤ price o ∧
      Tendsto (fun L => VectorMeasure.etvDist (period L o) (PRow o)) atTop (𝓝 0)) →
    (∀ E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => PRow ⟨col,o⟩ E)
        (V j 0 2 Fin.elim0 col E)) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j))
        atTop (𝓝 (packet9ShellScalarAt D g J j L))) →
    Tendsto (packet9ShellScalarAt D g J j) atTop
      (𝓝 (scale * ∑ col : Colour, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col])) ∧
    packet9PlaneShell D g J j =
      scale * ∑ col : Colour, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col] := by
  intro J G scale R F NRow PRow hT hTest hCut hUVVar hPeriod hPlane hStep hUV
  have hG (col : Colour) : Measurable (G col) := by
    exact (pairKernel_bdd (a 0 (col 0)) (a 1 (col 1))).1.measurable.comp
      (measurable_displacement D)
  have hBound (col : Colour) (x : Pos 0 2) : ‖G col x‖ ≤ C :=
    le_of_tendsto (hTest col x).norm (hT.mono fun _ h => (h col).2 x)
  have hMass : (∑' o, (PRow o).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top hp (ENNReal.tsum_le_tsum fun o => (hPlane o).1)
  have hColour (col : Colour) : (∑' o : SelectedP180ShapeHistory,
      (PRow ⟨col,o⟩).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top hMass (ENNReal.tsum_comp_le_tsum_of_injective
      (@sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col)
      (fun o => (PRow o).variation univ))
  letI : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  have hSum := selectedP180OccurrenceColourReadoutSum
    (fun o col _ => ∫ᵛ x, G col x ∂[Bmul; PRow ⟨col,o⟩])
    (fun col _ => ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col])
    0 (fun col => routeB_hasSum_integral_of_setwise _ _ (hColour col)
      (fun E hE => hStep E hE col) _ (hG col) (hBound col))
  have hLim := (routeBScalarUVFirst_tendsto_of_windowReadout_and_variation D g j J U R
    period T G hC hT hTest price hp hCut hUVVar hPeriod hPlane).2
  change Tendsto _ atTop (𝓝 (scale * ∑' o : SelectedP180ScalarOccurrence,
    ∫ᵛ x, G o.1 x ∂[Bmul; PRow o])) at hLim
  rw [hSum.tsum_eq] at hLim
  exact routeBPlaneShell_eq_of_fixedPeriod_and_uvFirst D g j J _ hUV hLim

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
