-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ChronologicalAddresses
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointCover

import Mathlib.Tactic

/-! # The normalized coefficient at an actual source endpoint -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Extract a fixed positive Taylor coefficient from the joint endpoint
budget. Each term keeps its degree, dimensional and derivative weights
and its joined field-source cover. The source-order cost is
`ρ⁻¹^(m+1)` and does not shrink the ordinary reserve. -/
theorem item5_endpointCoefficient_le_of_mass (U : SourceWord → Raw)
    {κ b s ρ C : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hU : item5EndpointMass U κ b s ρ ≤ ENNReal.ofReal C)
    {n m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖U (List.ofFn e) n a x‖ * (b ^ n / n.factorial) *
      s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) ≤
        C / ρ ^ (m + 1) := by
  let z := Fin.append x (anchor ∘ e)
  let μ := ‖U (List.ofFn e) n a x‖ * (b ^ n / n.factorial) *
      s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a
  let p := Real.exp (κ * conditionalRGPositionTreeLength s z)
  let p' := Real.exp (κ * wickSpatialLength (wickSpatialSites s z))
  let E : {v : Fin (m + 1) → CoefficientRgEdge // anchor (v 0) = anchor (e 0)} := ⟨e, rfl⟩
  have hcoeff : ENNReal.ofReal (μ * p) ≤ jointSectorMass U κ b s n m := by
    unfold jointSectorMass
    apply le_iSup_of_le (anchor (e 0))
    refine le_trans ?_ (ENNReal.le_tsum E)
    refine le_trans ?_ (ENNReal.le_tsum a)
    let term (y : Fin n → Pt) :=
      ENNReal.ofReal (‖U (List.ofFn e) n a y‖ * (b ^ n / n.factorial) *
        s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append y (anchor ∘ e))))
    change term x ≤ ∑' y, term y
    exact ENNReal.le_tsum (f := term) x
  have hmass : ENNReal.ofReal (ρ ^ (m + 1)) * jointSectorMass U κ b s n m ≤
      item5EndpointMass U κ b s ρ := by
    let total (i : ℕ) := ENNReal.ofReal (ρ ^ (i + 1)) *
      ∑' k : ℕ, jointSectorMass U κ b s k i
    change _ ≤ ∑' i, total i
    calc
      _ ≤ total m := mul_le_mul' le_rfl
        (ENNReal.le_tsum (f := fun k : ℕ => jointSectorMass U κ b s k m) n)
      _ ≤ _ := ENNReal.le_tsum (f := total) m
  have hreal : ρ ^ (m + 1) * (μ * p) ≤ C := by
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ρ ^ (m + 1))]
    exact ((mul_le_mul' le_rfl hcoeff).trans hmass).trans hU
  have hp : p' ≤ p :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (wickSpatialLength_sites_le_endpointLength (by omega) s hs.le z) hκ)
  change μ * p' ≤ _
  exact (mul_le_mul_of_nonneg_left hp (by dsimp [μ]; positivity)).trans
    ((le_div_iff₀ (pow_pos hρ _)).2 (by simpa only [mul_comm] using hreal))

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The actual shell-zero prepared positive child is its initial
coefficient, including on a simultaneous ordinary and source cutoff. -/
theorem jointFiniteInput_zero_positive (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (hz : (B.history 0).2 = 0)
    {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) :
    B.jointFiniteInput F 0 (List.ofFn e) =
      B.initial (e 0, List.ofFn (e ∘ Fin.succ)) := by
  rw [List.ofFn_succ]
  funext n a x
  simp only [jointFiniteInput, KernelChart.sourceInput, KernelChart.z, Fin.val_last,
    hz, add_zero, sourceRGRawAdd, sourceRGRawNormalize, inv_one, one_pow, one_mul,
    jointFiniteSource, ne_eq, not_true_eq_false, false_and, ite_false]
  rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
