-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit

/-! # Selected finite-window rows at the ratio of the window -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock

/-- The placed torus shell at a specified incoming ratio. Its translation,
pinning and image signs are those of the selected torus geometry. -/
noncomputable def selectedTorusGeometryAtRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] : NativePositionShellGeometry :=
  { nativePositionShellGeometryT D 0 j L with
    covariance := fun χ ψ u v d e =>
      let P := packet7C3Parameters D
      let c := packet7InitialRadius D
      let s := c / 2
      let T := s * L
      let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
      let E : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
      Matrix.of fun i k => ∑ l,
        nativeOrdinaryOccurrenceJet c L T a (χ i, true) ((d i).map E) (u i) (phiIdx l false) *
          P.shellCovariance c L j z l *
          nativeOrdinaryOccurrenceJet c L T a (ψ k, false) ((e k).map E) (v k) (phiIdx l true) }

/-- Specializing the ratio reproduces the selected torus geometry used by
the native history limit, including its placement of both sources. -/
theorem selectedTorusGeometryAtRatio_native
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] :
    selectedTorusGeometryAtRatio D (nativeStepRatio D g j) j L =
      nativePositionShellGeometryT D g j L := rfl

/-- One selected scalar occurrence on the finite window. The Wick
matrix uses the ratio selected by that window's auxiliary-period history. -/
noncomputable def selectedP180FiniteWindowOccurrenceTerm (w : Window) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (o : SelectedP180ScalarOccurrence) :
    VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ :=
  letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let d := o.2.1
  nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L)
    (selectedPlaneOccurrenceFamily d) d.pick o.2.2 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots (.inr 1)
    (fun i => selectedPlaneVertexInput d U o.1 i) (selectedPlaneOccurrenceFactor d)

/-- At a window where the incoming ratio agrees with the generated native
ratio, each finite-window occurrence is the corresponding selected torus row. -/
theorem selectedP180FiniteWindowOccurrenceTerm_eq_of_ratio (w : Window) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (o : SelectedP180ScalarOccurrence)
    (h : zAt w g j = nativeStepRatio w.D g j) :
    letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    selectedP180FiniteWindowOccurrenceTerm w g j U o =
      selectedP180LatticeOccurrenceTerm w.D g j w.L U o.1 (.inr 1) o.2 := by
  dsimp only [selectedP180FiniteWindowOccurrenceTerm, selectedP180LatticeOccurrenceTerm]
  rw [h, selectedTorusGeometryAtRatio_native]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
