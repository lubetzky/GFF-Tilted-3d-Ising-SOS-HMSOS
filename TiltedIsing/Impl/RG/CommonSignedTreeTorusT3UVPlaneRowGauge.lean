-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffMassNotKept
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalGauge
import Mathlib.Tactic

/-! # The black/white unit of the window emission is a gauge of the original fast rows

The window emission `uvUnaryPlaneWindowEmit site sites u emit` scales every black emitted vector by
`u` and every white one by `u⁻¹`. By `physicalT3PlaneFastHistoryWeight_gauge_of_wave`, the weight of
every fast history does not depend on `u ≠ 0`, because the external slots of a balanced history carry
as many black as white slots. Hence every original row `uvPlaneOriginalRow` is independent of the
unit, and the radius `2 * (t * max ‖u‖ ‖u⁻¹‖)` of the child caps may be taken at `u = 1`, i.e. `2 * t`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The unit of the window emission is the black/white gauge `u`, `u⁻¹` of the unit-one emission. -/
theorem uvUnaryPlaneWindowEmit_gauge_wave {n d : ℕ} (site : Fin n → Pt) (sites : ℕ ≃ HexCoord)
    {u : ℂ} (kernel : Pt → ℂ) (loc : HexVertex → Fin n) (x : HexVertex) :
    uvUnaryPlaneWindowEmit (d := d) site sites u kernel
        (if x.2 then whiteVector (loc x) else blackVector (loc x)) =
      vertexGaugeFactor u x • uvUnaryPlaneWindowEmit (d := d) site sites 1 kernel
        (if x.2 then whiteVector (loc x) else blackVector (loc x)) := by
  have h := firstStepGaussianLinearGeneratorMap_gauge_wave (u := u)
    (fun (i : Fin n) (j : Fin d) =>
      kernel (site i - torusFirstStepModeCoordinates (firstTreeWindowSite sites d j)))
    (fun (i : Fin n) (j : Fin d) =>
      kernel (torusFirstStepModeCoordinates (firstTreeWindowSite sites d j) - site i)) loc x
  simpa only [uvUnaryPlaneWindowEmit, one_mul, inv_one] using h

/-- The weight of an original fast address does not depend on the unit of the window emission. -/
theorem uvPlaneFastRawAddress_weight_unit_gauge [LinearOrder FieldOccurrence] {n d : ℕ}
    {p : Fin 2 → ℝ × ℝ} {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n) (site : Fin n → Pt)
    (sites ws : ℕ ≃ HexCoord) {u : ℂ} (hu : u ≠ 0) (kernel : Pt → ℂ)
    (amp : TorusFirstTreesPlanarInput → ℂ) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt)
    (h : UVPlaneFastRawAddress A O d) :
    h.weight C loc (uvUnaryPlaneWindowEmit (d := d) site sites u kernel) amp ws J w m α x =
      h.weight C loc (uvUnaryPlaneWindowEmit (d := d) site sites 1 kernel) amp ws J w m α x := by
  rcases h with v | ⟨k, I, P, h⟩
  · rfl
  · simp only [UVPlaneFastRawAddress.weight]
    rw [physicalT3PlaneFastHistoryWeight_gauge_of_wave C loc
      (uvUnaryPlaneWindowEmit (d := d) site sites 1 kernel)
      (uvUnaryPlaneWindowEmit (d := d) site sites u kernel) hu
      (uvUnaryPlaneWindowEmit_gauge_wave site sites kernel loc) amp (Subtype.val ∘ P) I h]

/-- **The original row does not depend on the unit `u ≠ 0` of the window emission.** -/
theorem uvPlaneOriginalRow_unit_gauge
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) {u : ℂ} (hu : u ≠ 0)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (p : Fin 2 → ℝ × ℝ) (y : PhysicalChartParameter) (s : ℝ) (V : Finset Pt)
    (j : UVPlaneFastRawAddress A O b) (m : ℕ) (a : Fin m → JetLeg) (x : Fin m → Pt) :
    uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m a x =
      uvPlaneOriginalRow D β ξ weights fast emit site loc sites 1 A O p y s V j m a x := by
  unfold uvPlaneOriginalRow
  by_cases hx : ∀ i, x i ∈ V
  · rw [ite_eq_left hx, ite_eq_left hx]
    exact uvPlaneFastRawAddress_weight_unit_gauge (fun i j => fast (site i - site j)) loc site sites
      (uvPlaneSupportSites sites) hu emit (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P [])
      (JetKernel.localize p s (coefficientRgCompensatingJet y)) [] m a x j
  · rw [ite_eq_right hx, ite_eq_right hx]

end TiltedIsing.Impl.RG.Packet3
