-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneProbeUnits
public import TiltedIsing.Impl.Reference.W4MarkedMarginal

/-! # The signed symbol of one retained marked coefficient -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem outputTerm_units_of_degree_two
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (i : Fin 2)
    {f : ℕ} (hf : f = 2) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (trim : NativePositionTrim f 1 dirs) (hdiv : nativeDivisor D g j ≠ 0) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 *
      (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    routeBPlaneOutgoingProbe D g w j amp β dirs U =
      nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP β 1 U
        (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g j →
    (packet7C3SeedPhysicalFactor D 2 : ℂ) * planeOutputTerm D β (U.map (fermionRestrict f 1))
        dirs (fun k => (![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) (Fin.cast hf k)) 0 =
      -(nativeDivisor D g j * routeBPlaneOutgoingProbe D g w j amp β dirs U) := by
  subst f
  intro w amp hRead
  exact routeB_planeOutputTerm_diagonal_units_of_contactRead D g j i β dirs U trim hdiv hRead

/-- The canonically weighted plane term of a marked retained subset is
the native outgoing probe in oriented lattice units. This applies to the
proper unary subset and to each positive order with its own factorial. -/
theorem routeB_planeTerm_factorial_eq_signedOutgoingProbe_of_contactRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (i : Fin 2)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) (hdiv : nativeDivisor D g (j+1) ≠ 0)
    {r : ℕ} {f src : Fin (r+1) → ℕ} (col : ∀ v, Fin (f v) → Bool × Bool)
    (K : NativePositionRetainedSubset f col) (root : Fin (r+1))
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (keepSource : Fin 1 → Σ v, Fin (src v))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (inputScale c : Fin (r+1) → ℂ) (orderFactor : ℂ)
    (hc : ∏ v, c v = orderFactor * ∏ v, inputScale v ^ (f v / 2))
    (hmass : PlaneHistoryMass D g j K root dirs U 1)
    (trim : NativePositionTrim K.degree 1 (K.directions dirs)) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 *
      (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let O := K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
    let probe := routeBPlaneOutgoingProbe D g w (j+1) amp K.colors (K.directions dirs) O
    IsFiniteMeasure O.variation →
    (probe = nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP K.colors 1 O
      (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g (j+1)) →
    ((r.factorial : ℂ)⁻¹) * planeTerm D g j (m := 0) (fun d => (packet7C3SeedPhysicalFactor D d : ℂ))
        col (fun v => c v • (U v).map (fermionRestrict (f v) (src v))) dirs
        ![jetBlackLabel i, jetWhiteLabel i] 0 root 1 K =
      -(nativeDivisor D g (j+1) * probe) := by
  intro w amp O probe hFinite hRead
  rw [planeTerm_factorial_eq_markedCoefficient_symbol D g j hz K root dirs keepSource
    U inputScale c orderFactor hc hmass]
  by_cases hf : K.degree = 2
  · rw [dite_eq_left hf]
    exact outputTerm_units_of_degree_two D g (j+1) i hf K.colors (K.directions dirs) O trim hdiv hRead
  · simp only [Nat.zero_add, dite_eq_right hf]
    simp [probe, routeBPlaneOutgoingProbe, hf]

end TiltedIsing.Impl.Reference.Packet7R1
