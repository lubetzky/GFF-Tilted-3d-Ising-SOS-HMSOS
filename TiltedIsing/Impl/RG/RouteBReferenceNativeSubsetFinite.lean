-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusSubsetMass
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit

/-! # Finite variation of each actual native probe allocation -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Finite incoming variation gives finite variation in every native
retained subset at a positive period. The probe needs no spatial price
for this finiteness assertion. -/
theorem routeB_nativeRetainedSubset_finite_at_positive_periods
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    {L : ℝ} (hL : 0 < L)
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i l, (dirs i l).length ≤ 2) (hEven : ∀ i, Even (f i))
    (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    let D := packet7C3SelectedChart P i
    haveI : Fact (0 < (packet7InitialRadius D / 2) * L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    IsFiniteMeasure ((K.coefficient (nativePositionShellGeometryT D g j L) root dirs
      keep U inputScale orderFactor).variation) := by
  intro D hz
  let T := (packet7InitialRadius D / 2)*L
  let R := ((2 : ℝ)^j)⁻¹
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
  obtain ⟨B, κ₀, _, hκ₀, hBound⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  exact ((hBound i g j hz hL 0 le_rfl hκ₀.le K root dirs hDirs hEven keep
    inputScale orderFactor).1 U).1

end TiltedIsing.Impl.Reference.Packet7R1
