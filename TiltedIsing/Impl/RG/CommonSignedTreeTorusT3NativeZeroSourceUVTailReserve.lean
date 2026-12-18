-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVLengthSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusSupportLine
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLiftReserve
import Mathlib.Tactic

/-! # Spending the source-free UV length and size reserves -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

/-- The shortest length of a selected UV line can be read on the
quotient representatives or on any lifts of its two endpoints. The
mode-coordinate change reflects both representatives in the same way. -/
theorem physicalT3_nativeUV_shortestModeLength_eq_of_positions
    (T : RGTorusShape) (x y x₀ y₀ : HexCoord)
    (hx : (x : HexCoord ⧸ rgPeriodLattice T.basis) = x₀)
    (hy : (y : HexCoord ⧸ rgPeriodLattice T.basis) = y₀) :
    let M := torusFirstStepModeCoordinates
    let d := x - y
    let d₀ := M x₀ - M y₀
    let Γ := torusFirstStepModePeriodLattice T
    momentumNorm (rgIntegerDisplacement (d₀ + (vacuumTreeShortestShift Γ d₀).val)) =
      momentumNorm (rgIntegerDisplacement (d + (vacuumTreeShortestShift (rgPeriodLattice T.basis) d).val)) := by
  intro M d d₀ Γ
  let z : rgPeriodLattice T.basis :=
    ⟨(x-x₀)-(y-y₀), sub_mem (QuotientAddGroup.eq_iff_sub_mem.mp hx)
      (QuotientAddGroup.eq_iff_sub_mem.mp hy)⟩
  have he : M d = d₀ + (torusFirstStep_periodModeEquiv T z).val := by
    change M (x-y) = (M x₀ - M y₀) + M ((x-x₀)-(y-y₀))
    simp only [map_sub]
    abel
  rw [← vacuumTreeShortestShift_modeLength_eq T d, he]
  exact (vacuumTreeShortestShift_length_add_period Γ d₀ (torusFirstStep_periodModeEquiv T z)).symm

/-- A long source-free UV history pays its cutoff length from its own
weighted selected lines and the size reserves of its ordinary endpoints.
The inequality holds for the signed row on this history, with its
determinant intact. Use shortest displacements on the torus and actual
displacements on the plane. -/
theorem physicalT3_nativeUVLongRow_le_of_sizeAndLineReserves
    {ν ι : Type*} [Fintype ν] [Fintype ι]
    (P : ν → TorusFirstTreesPlanarInput) (z : ι → HexCoord)
    (σ μ c cutoff : ℝ) (hc : 0 ≤ c) (hcσ : 2*c ≤ σ) (hcμ : c ≤ μ) (row : ℂ) :
    let line l := momentumNorm (rgIntegerDisplacement (z l))
    cutoff ≤ (∑ v, vacuumInputConnectingLength (P v)) + ∑ l, line l →
    ‖row‖ ≤ Real.exp (-c * Real.sqrt cutoff) *
      ‖(↑((∏ v, Real.exp (σ * ((P v).edges.card : ℝ))) *
        ∏ l, firstIntegrationSpatialWeight μ (z l)) : ℂ) * row‖ := by
  intro line hLength
  let τ : ν ⊕ ι → ℝ := Sum.elim (fun v => vacuumInputConnectingLength (P v)) line
  have hτ (a : ν ⊕ ι) : 0 ≤ τ a := by
    rcases a with a | a
    · exact vacuumInputConnectingLength_nonneg _
    · exact momentumNorm_nonneg _
  have hsum : (∑ a, τ a) = (∑ v, vacuumInputConnectingLength (P v)) + ∑ l, line l :=
    Fintype.sum_sum_type _
  have hPath := finiteVolumeWinding_sqrt_length_le Finset.univ 1 τ (fun _ => 1)
    zero_le_one (fun a _ => hτ a) (fun _ _ => le_rfl) cutoff (hsum ▸ hLength)
  simp only [one_mul, Fintype.sum_sum_type] at hPath
  have hPay (v : ν) : c * Real.sqrt (vacuumInputConnectingLength (P v)) ≤
      σ * ((P v).edges.card : ℝ) := by
    have hI := sqrt_internalLength_le_twiceSize (P v) (s := 1) le_rfl
    rw [one_mul] at hI
    calc
      _ ≤ c * (2 * ((P v).edges.card : ℝ)) := mul_le_mul_of_nonneg_left hI hc
      _ = (2*c) * ((P v).edges.card : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcσ (Nat.cast_nonneg _)
  have hLine (l : ι) : c * Real.sqrt (line l) ≤ μ * Real.sqrt (line l) :=
    mul_le_mul_of_nonneg_right hcμ (Real.sqrt_nonneg _)
  have hBudget : c * Real.sqrt cutoff ≤
      (∑ v, σ * ((P v).edges.card : ℝ)) + ∑ l, μ * Real.sqrt (line l) := by
    refine (mul_le_mul_of_nonneg_left hPath hc).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun v _ => hPay v) (Finset.sum_le_sum fun l _ => hLine l)
  have hW : (∏ v, Real.exp (σ * ((P v).edges.card : ℝ))) *
        ∏ l, firstIntegrationSpatialWeight μ (z l) =
      Real.exp ((∑ v, σ * ((P v).edges.card : ℝ)) + ∑ l, μ * Real.sqrt (line l)) := by
    rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
    rfl
  rw [hW, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    ← mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (by linarith only [hBudget]))

/-- The first exceptional endpoint pays its size threshold directly
from the original torus row. A selected-line weight with nonnegative
exponent only increases the available reserve. -/
theorem physicalT3_nativeUVExceptionalRow_le_of_sizeReserve
    {ν ι : Type*} [Fintype ν] [Fintype ι]
    (n : ν → ℝ) (hn : ∀ v, 0 ≤ n v) (z : ι → HexCoord)
    {σ μ cutoff : ℝ} (hσ : 0 ≤ σ) (hμ : 0 ≤ μ)
    (hLarge : ∃ v, cutoff ≤ n v) (row : ℂ) :
    ‖row‖ ≤ Real.exp (-σ * cutoff) *
      ‖(↑((∏ v, Real.exp (σ * n v)) * ∏ l, firstIntegrationSpatialWeight μ (z l)) : ℂ) * row‖ := by
  obtain ⟨v, hv⟩ := hLarge
  have hc : cutoff ≤ ∑ a, n a :=
    hv.trans (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ v))
  have hline : 1 ≤ ∏ l, firstIntegrationSpatialWeight μ (z l) :=
    Finset.one_le_prod₀ fun l _ => Real.one_le_exp (mul_nonneg hμ (Real.sqrt_nonneg _))
  rw [← Real.exp_sum, ← Finset.mul_sum, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans hline))]
  calc
    ‖row‖ ≤ (Real.exp (-σ * cutoff) * Real.exp (σ * ∑ a, n a)) * ‖row‖ := by
      rw [← Real.exp_add]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hc hσ]))
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hline)
        (norm_nonneg _)

/-- A pointwise cost paid on a subset of the rooted histories can be
summed in ENNReal with the same rate and the full rooted mass. -/
theorem vacuumRooted_tail_mass_le_of_reserve
    {I : Type*} (u : I → ℂ) (w : I → ℝ≥0∞)
    (root tail : I → Prop) [DecidablePred root] [DecidablePred tail] (rate : ℝ)
    {C : ℝ≥0∞} (hMass : (∑' i, if root i then w i else 0) ≤ C)
    (hPay : ∀ i, root i → tail i → ENNReal.ofReal ‖u i‖ ≤ ENNReal.ofReal rate * w i) :
    (∑' i, if root i ∧ tail i then ENNReal.ofReal ‖u i‖ else 0) ≤ ENNReal.ofReal rate * C := by
  refine (calc
    _ ≤ ∑' i, ENNReal.ofReal rate * (if root i then w i else 0) := ?_
    _ = ENNReal.ofReal rate * ∑' i, (if root i then w i else 0) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass bot_le)
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : root i ∧ tail i
  · rw [ite_eq_left hi, ite_eq_left hi.1]
    exact hPay i hi.1 hi.2
  · rw [ite_eq_right hi]
    exact bot_le

end TiltedIsing.Impl.RG.Packet3
