-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCovarianceTraced
public import TiltedIsing.Impl.RG.NativePlacement
public import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # Uniform cold constants for the traced covariance member -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.RG

/-- A compact family of liquid weights has a common positive lower bound for
all three edge weights. -/
theorem coefficientRgCompactLiquidWeightSet_edgeWeight_lower
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ m : ℝ, 0 < m ∧ ∀ w ∈ W.weights, ∀ i,
      m ≤ coefficientRgLiquidEdgeWeight w i := by
  classical
  let X := coefficientRgLiquidWeightCoordinates '' W.weights
  have hcoord (i : Fin 3) : ∃ m : ℝ, 0 < m ∧
      ∀ w ∈ W.weights, m ≤ coefficientRgLiquidWeightCoordinates w i := by
    by_cases hW : W.weights.Nonempty
    · have hX : X.Nonempty := by
        rcases hW with ⟨w, hw⟩
        exact ⟨coefficientRgLiquidWeightCoordinates w, ⟨w, hw, rfl⟩⟩
      obtain ⟨x, hx, hmin⟩ := W.coordinates_compact.exists_isMinOn hX
        (continuous_apply i).continuousOn
      have hxpos : 0 < x i := by
        rcases hx with ⟨w, hw, rfl⟩
        fin_cases i <;> simp [coefficientRgLiquidWeightCoordinates]
          <;> positivity [w.a_pos, w.b_pos, w.c_pos]
      refine ⟨x i, hxpos, ?_⟩
      intro w hw
      exact hmin ⟨w, hw, rfl⟩
    · exact ⟨1, by norm_num, fun w hw => (hW ⟨w, hw⟩).elim⟩
  choose μ hμ hμle using hcoord
  let m := min (min (μ 0) (μ 1)) (μ 2)
  refine ⟨m, ?_, ?_⟩
  · dsimp [m]
    exact lt_min (lt_min (hμ 0) (hμ 1)) (hμ 2)
  · intro w hw i
    fin_cases i
    · have h := hμle 2 w hw
      change min (min (μ 0) (μ 1)) (μ 2) ≤ w.c
      exact (min_le_right (min (μ 0) (μ 1)) (μ 2)).trans
        (by simpa [coefficientRgLiquidWeightCoordinates] using h)
    · have h := hμle 1 w hw
      calc
        min (min (μ 0) (μ 1)) (μ 2) ≤ min (μ 0) (μ 1) := min_le_left _ _
        _ ≤ μ 1 := min_le_right _ _
        _ ≤ coefficientRgLiquidEdgeWeight w 1 := by
          simpa [coefficientRgLiquidWeightCoordinates, coefficientRgLiquidEdgeWeight] using h
    · have h := hμle 0 w hw
      calc
        min (min (μ 0) (μ 1)) (μ 2) ≤ min (μ 0) (μ 1) := min_le_left _ _
        _ ≤ μ 0 := min_le_left _ _
        _ ≤ coefficientRgLiquidEdgeWeight w 2 := by
          simpa [coefficientRgLiquidWeightCoordinates, coefficientRgLiquidEdgeWeight] using h

/-- The uniform edge-weight lower field on the traced law. Its constant is
chosen from the compact weight family before the temperature. -/
theorem packet8_traced_edgeWeight_lower
    (F : Family) (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputs F) (β₀ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_provenance F hF P β₀ hβ hb hx
      ∀ i, m ≤ coefficientRgLiquidEdgeWeight
        ((P.pressureChart β A.stopped hb x y hx).data.weights A.point.val A.point.property) i := by
  obtain ⟨m, hm, hweight⟩ := coefficientRgCompactLiquidWeightSet_edgeWeight_lower P.weights
  refine ⟨m, hm, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_provenance F hF P β₀ hβ hb hx
  exact hweight _ ((P.pressureChart β A.stopped hb x y hx).weights_mem
    A.point.val A.point.property)

/-- Cold smallness follows from uniform decay of the selected scale and a
uniform lower bound on the traced native discriminant. These are named inputs
because the stopped producer interface does not currently encode
either uniformity. -/
theorem packet8_traced_cold_small_of_uniformScale_and_discriminant
    (F : Family) (hF : Admissible F)
    (P : Packet10SectorLawStoppedProducerInputs F)
    (m C B q δ : ℝ) (hm : 0 < m) (hC : 0 < C)
    (hq : 0 < q) (hδ : 0 < δ)
    (hscale : ∀ β, P.threshold ≤ β → ∀ ξ : F.K,
      P.nativeScale β ξ ≤ B * Real.exp (-q * Real.rpow β (2 / 5)))
    (hdisc : ∀ (β₀ β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_provenance F hF P β₀ hβ hb hx
      δ ≤ 4 * Real.pi *
        (packet7C3Parameters A.trajectory.native).discriminant) :
    ∃ β₀ : ℝ, ∀ (β : ℝ)
      (hβ : max (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold β₀ ≤ β)
      (hb : β ∈ (F.D.slice β).betaRange) (x y : ℝ) (hx : (x, y) ∈ F.K),
      let A := packet10_sectorLawSelection_traced_provenance F hF P β₀ hβ hb hx
      C * P.nativeScale β ⟨(x, y), hx⟩ < min m
        (4 * Real.pi * (packet7C3Parameters A.trajectory.native).discriminant) := by
  have hε : 0 < min m δ := lt_min hm hδ
  have hplaced := packet8_placement_eventually C B q (min m δ) hε hq
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp hplaced
  refine ⟨β₀, ?_⟩
  intro β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_provenance F hF P β₀ hβ hb hx
  have hP : P.threshold ≤ β := by
    have hsel : P.threshold ≤
        (packet10_sectorLawSelection_of_stoppedProducers F hF P).threshold := by
      unfold packet10_sectorLawSelection_of_stoppedProducers
      unfold packet10_sectorLawSelection_of_scopedProducers
      exact le_max_left _ _
    exact hsel.trans ((le_max_left _ _).trans hβ)
  have hrate := hβ₀ β ((le_max_right _ _).trans hβ)
  have hmass := hscale β hP ⟨(x, y), hx⟩
  have hsmall : C * P.nativeScale β ⟨(x, y), hx⟩ < min m δ := by
    calc
      C * P.nativeScale β ⟨(x, y), hx⟩ ≤
          C * (B * Real.exp (-q * Real.rpow β (2 / 5))) :=
        mul_le_mul_of_nonneg_left hmass hC.le
      _ < min m δ := hrate
  exact lt_of_lt_of_le hsmall (min_le_min_left m (hdisc β₀ β hβ hb x y hx))

end TiltedIsing.Impl.RG.Weak51
