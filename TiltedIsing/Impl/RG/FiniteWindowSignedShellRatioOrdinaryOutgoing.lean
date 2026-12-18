-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryTuple
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryUnary
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryRescale
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryEngineering
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryFactor
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryReserve
import Mathlib.Tactic

/-! # Ordinary retained-cut prices in the outgoing units -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open GMT20Parameters Packet7R1 TwoRun

/-- After the outgoing field division, the ordinary retained-cut budget
is bounded by a geometric factor times the product of incoming ordinary
masses. The order-zero branch includes the uncontracted word. -/
theorem stagedOrdinaryRetainedTuple_outgoingMass_le_atPrescribedRatios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ A Γ : ℝ, 0 < κ₀ ∧ 1 ≤ A ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z d : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let R := stagedScale j
      letI : Fact (0 < packet7InitialRadius w.D / 2 * L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      ‖z‖ ≤ 1/2 → ‖d‖ ≤ 9/8 → 1 ≤ R*L → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ H : ℝ, 16 * Real.sqrt Γ ≤ H → ∀ {r : ℕ} (tt : Fin (r+1) → StagedTerm w),
      let KType := NativePositionRetainedSubset (fun k => (tt k).f) (fun k => (tt k).β)
      let dirs (k : Fin (r+1)) := (tt k).dirs
      let ν (K : KType) := K.coefficient (selectedTorusGeometryAtRatio w.D z j L) 0 dirs
        (Fin.elim0 : Fin 0 → Σ k : Fin (r+1), Fin 0) (fun k => (tt k).kernel) (fun _ => 1)
        ((r+1 : ℂ)⁻¹)
      (∀ k, stagedAnchoredVariation w κ R (stagedScale_pos j) (tt k).kernel < ⊤) →
      (∑' K, stagedOrdinaryMass w H κ (j+1) (K.directions dirs) ((d^(K.degree/2)) • ν K)) ≤
        (4 * ENNReal.ofReal (A^r)) *
          ∏ k, stagedOrdinaryMass w H κ j (tt k).dirs (tt k).kernel := by
  classical
  obtain ⟨B,κ₁,Γ₁,hB,hκ₁,hΓ₁,hTuple⟩ := stagedOrdinaryRetainedTuple_weightedMass_le_atPrescribedRatio P
  obtain ⟨κ₂,Γ₂,hκ₂,hΓ₂,hUnary⟩ := stagedOrdinaryRetainedUnary_weightedMass_le_atPrescribedRatio P
  refine ⟨min κ₁ κ₂, max 1 ((16*B)/Γ₁), max Γ₁ Γ₂, lt_min hκ₁ hκ₂, le_max_left _ _,
    hΓ₁.trans (le_max_left _ _), ?_⟩
  intro i z d j L hL N w R hz hd hSide κ hκ hκ₀ H hH r tt
  have hR : 0 < R := stagedScale_pos j
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 16 * Real.sqrt (max Γ₁ Γ₂)).trans hH
  have hRes := stagedOrdinary_outgoing_degree_reserves hd hH
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    obtain ⟨t, rfl⟩ : ∃ t : StagedTerm w, tt = fun _ => t :=
      ⟨tt 0, funext fun k => congrArg tt (Fin.eq_zero k)⟩
    simp only [Nat.cast_zero, zero_add, inv_one]
    intro hM
    have : Fact (0 < packet7InitialRadius w.D / 2 * L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
    have hStep := fun K : NativePositionRetainedSubset (fun _ : Fin 1 => t.f) (fun _ => t.β) =>
      stagedOrdinaryMass_succ_smul_le w H κ hH₀ hκ j K.degree_pos K.degree_even
        (K.directions fun _ => t.dirs) d (K.coefficient (selectedTorusGeometryAtRatio w.D z j L) 0
          (fun _ => t.dirs) Fin.elim0 (fun _ => t.kernel) (fun _ => 1) 1)
    refine (ENNReal.tsum_le_tsum hStep).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hU := hUnary i z j L hL N hz hSide κ hκ (hκ₀.trans (min_le_right _ _))
      (H * Real.sqrt (‖d‖ / 2)) hRes.1 t (hM 0)
    have hWeight : ENNReal.ofReal ((H * Real.sqrt (‖d‖ / 2) + Real.sqrt Γ₂)^t.f) ≤
        ENNReal.ofReal (H^t.f) :=
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hRes.2.2 _)
    have hEng := outgoingArea_mul_ordinaryEngineering (r := 0) w H κ hH₀ j (fun _ => t)
    have hEng' : ENNReal.ofReal (4/(stagedScale j)^2) * (stagedAnchoredVariation w κ (stagedScale j)
        (stagedScale_pos j) t.kernel * ENNReal.ofReal ((Real.sqrt (stagedScale j))^t.f *
          (stagedScale j)^(ordinaryJetOrder t.dirs) * H^t.f)) =
        4 * ∏ _x : Fin 1, stagedOrdinaryMass w H κ j t.dirs t.kernel := by
      rw [Fin.prod_univ_one]
      simpa only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_zero,
        mul_one, add_zero, Nat.mul_zero, pow_zero, div_one] using hEng
    exact stagedOrdinary_outgoing_sum_of_abstract_prices _ _ _ _ 1 _ 1 _ _ 0 zero_le_one
      (by positivity) zero_le_one (by positivity) (by simp)
      (by simpa only [ENNReal.ofReal_one, one_mul] using hU.trans (mul_le_mul' le_rfl hWeight)) hEng'
  · intro KType dirs ν hM
    let a := H * Real.sqrt (‖d‖ / 2)
    let e (K : KType) := ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
      R^(ordinaryJetOrder (K.directions dirs))) *
        stagedAnchoredVariation w κ R (stagedScale_pos j) (ν K)
    have hStep (K : KType) : stagedOrdinaryMass w H κ (j+1) (K.directions dirs) ((d^(K.degree/2)) • ν K) ≤
        ENNReal.ofReal (4/R^2) * e K :=
      stagedOrdinaryMass_succ_smul_le w H κ hH₀ hκ j K.degree_pos K.degree_even
        (K.directions dirs) d (ν K)
    refine (ENNReal.tsum_le_tsum hStep).trans ?_
    rw [ENNReal.tsum_mul_left]
    have h := hTuple i z j L hL N hz hSide κ hκ (hκ₀.trans (min_le_left _ _))
      a H hRes.1 hRes.2.1 hr tt 0 ((r+1 : ℂ)⁻¹) hM
    have hΓ₁' : 0 < Γ₁ := zero_lt_one.trans_le hΓ₁
    have hfactor := stagedOrdinary_positiveOrder_factor_le (r := r) hB.le hΓ₁' (le_max_right 1 ((16*B)/Γ₁))
    have hprice : (∑' K, e K) ≤ (∏ k, stagedAnchoredVariation w κ R (stagedScale_pos j) (tt k).kernel) *
        (ENNReal.ofReal ‖((r+1 : ℂ)⁻¹) * (r.factorial : ℂ)⁻¹‖ *
          ENNReal.ofReal ((Real.sqrt R)^(∑ k, (tt k).f) * R^(∑ k, ordinaryJetOrder (tt k).dirs) / R^(2*r))) *
        ENNReal.ofReal (((r - 1).factorial : ℝ) / 4^(r+1) * ((16*B)/Γ₁)^r * H^(∑ k, (tt k).f)) := by
      rw [ofReal_norm]; exact h
    exact stagedOrdinary_outgoing_sum_of_abstract_prices e _ _ _ _ _ _ _ _ r (norm_nonneg _)
      (by positivity) (by positivity) (by positivity) hfactor hprice
      (outgoingArea_mul_ordinaryEngineering w H κ hH₀ j tt)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
