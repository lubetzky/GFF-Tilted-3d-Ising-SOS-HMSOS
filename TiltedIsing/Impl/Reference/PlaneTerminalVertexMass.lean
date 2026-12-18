-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
import TiltedIsing.Impl.Reference.PlaneMarkedContactSummability
import TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
import Mathlib.Tactic

/-! # An untrimmed terminal estimate with individual vertex measures -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A fixed positive-order terminal tuple accepts an independent measure
at each of its vertices. This permits the signed vertex telescope even
when the same ordinary label appears in two different slots. -/
theorem selectedPositionPlaneMarkedTerminalTuple_enorm_sum_le_of_vertexMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (L : NativePositionWordLabels I)
        {r : ℕ} (hr : 0 < r) (t : NativePositionShellTuple I 1 r),
      let f (k : Fin (r+1)) := L.degree _ (t k)
      let dirs (k : Fin (r+1)) := L.directions _ (t k)
      let β (k : Fin (r+1)) := L.colors _ (t k)
      let src (k : Fin (r+1)) := (nativePositionTupleSector 1 k).val
      (∀ k l, (dirs k l).length ≤ 2) →
      ∀ (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
        (scale : Fin (r+1) → ℂ) (a A : ℝ), 0 < a → a + 4*Real.sqrt Γ ≤ A →
      let Wn (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
      (∀ k, Wn k < ⊤) → ∀ l : NativePositionLocalLabel 1,
      let ν (K : NativePositionRetainedSubset f β) :=
        K.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource U scale 1
      let price (k : Fin (r+1)) :=
        ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
          R^(ordinaryJetOrder (dirs k) + src k) / R^2) * (‖scale k^(f k/2)‖ₑ * Wn k)
      (∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        ‖nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
          nativePositionTrimGeometryP K.val.colors 1 (ν K.val) l‖ₑ) ≤
        ENNReal.ofReal ((a^2)⁻¹) * ENNReal.ofReal θ^r * ∏ k, price k := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hConnected⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass P
  refine ⟨B/Γ, Γ, κ₀, div_pos hB (zero_lt_one.trans_le hΓ), hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I L r hr t f dirs β src hDirs U scale a A ha hRes Wn hWin l ν price
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  have hA : 0 < A := ha.trans_le ((le_add_of_nonneg_right (by positivity : 0 ≤ 4*Real.sqrt Γ)).trans hRes)
  have hR : 0 < R := by dsimp [R]; positivity
  let C := ENNReal.ofReal ((a^2)⁻¹)
  let F := C * ENNReal.ofReal R⁻¹
  let mass (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^ordinaryJetOrder (K.directions dirs)) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν K).variation
  have hRaw := (hConnected i g j hz κ hκ hcap β hr 0 dirs hDirs
    (fun k => ⟨.inl ⟨0, L.positive _ (t k)⟩⟩) nativePositionTupleSource U scale 1 a A ha.le hRes hWin).2
  have hTerm (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) :
      ‖nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
        nativePositionTrimGeometryP K.val.colors 1 (ν K.val) l‖ₑ ≤ F * mass K.val := by
    refine (nativePositionMarkedContactAmplitudeP_enorm_le_of_mass
      (K.val.trim dirs (nativePositionSourceDegree_le 1)) κ R a hκ hR ha K.val.colors (ν K.val) l).trans_eq ?_
    unfold F mass
    rw [mul_assoc C, ← mul_assoc (ENNReal.ofReal R⁻¹), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [mul_pow, pow_succ]
    field_simp
  have hPrice :
      (∏ k, Wn k) * (‖(1 : ℂ) * (r.factorial : ℂ)⁻¹ *
        ∏ k, scale k^(f k/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
          R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
        ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k)) ≤
      ENNReal.ofReal (R/4) * ENNReal.ofReal θ^r * ∏ k, price k := by
    have hEprice (k : Fin (r+1)) :
        price k =
          ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) *
            R^(ordinaryJetOrder (dirs k) + (nativePositionTupleSector 1 k).val) / R^2) *
          (‖scale k^(f k/2)‖ₑ * Wn k) := rfl
    let P (k : Fin (r+1)) := A^(f k) * (Real.sqrt R)^(f k) *
      R^(ordinaryJetOrder (dirs k) + (nativePositionTupleSector 1 k).val) / R^2
    let Y := (Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)
    let Q := ((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ k, f k)
    have hSource : ∑ k : Fin (r+1), (nativePositionTupleSector 1 k).val = 1 := by
      rw [Fin.sum_univ_succ]
      simp [nativePositionTupleSector]
    have hEng : R * (∏ k, P k) = A^(∑ k, f k) * Y := by
      simp only [P, Y, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_add_distrib, hSource, Finset.sum_const_zero, Nat.add_zero,
        pow_succ R, ← pow_mul, Nat.mul_succ]
      field_simp <;> ring
    have hFac : ((r.factorial : ℕ) : ℝ)⁻¹ * (((r-1).factorial : ℝ) / 4^(r+1)) ≤ 1/4 := by
      have h₁ : ((r-1).factorial : ℝ) ≤ r.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le r 1)
      have h₂ : (4 : ℝ) ≤ 4^(r+1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_le_succ (Nat.zero_le r))
      rw [mul_comm, ← div_eq_mul_inv]
      refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂)
        (by positivity)).trans ?_
      rw [div_div, div_le_iff₀ (by positivity)]
      linarith
    have hPriceReal : (r.factorial : ℝ)⁻¹ * Y * Q ≤ (R/4) * θ^r * ∏ k, P k := by
      calc
        _ = ((r.factorial : ℝ)⁻¹ * (((r-1).factorial : ℝ) / 4^(r+1))) *
            θ^r * (A^(∑ k, f k) * Y) := by dsimp [Q]; ring
        _ ≤ (1/4) * θ^r * (A^(∑ k, f k) * Y) := by
          have hY : 0 ≤ Y := by dsimp [Y]; positivity
          gcongr
        _ = _ := by rw [← hEng]; ring
    have hP (k : Fin (r+1)) : 0 ≤ P k := by dsimp [P]; positivity
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hFactor :
        ‖(1 : ℂ) * (r.factorial : ℂ)⁻¹ * ∏ k, scale k^(f k/2)‖ₑ =
          ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * ∏ k, ‖scale k^(f k/2)‖ₑ := by
      simp only [← ofReal_norm, one_mul, norm_mul, norm_inv, norm_prod, Complex.norm_natCast]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg]
      exact fun _ _ => norm_nonneg _
    change (∏ k, Wn k) * (‖_‖ₑ * ENNReal.ofReal Y) * ENNReal.ofReal Q ≤ _
    rw [hFactor]
    simp only [hEprice, ← ENNReal.ofReal_pow hθ.le]
    change _ ≤ ENNReal.ofReal (R/4) * ENNReal.ofReal (θ^r) *
      ∏ k, ENNReal.ofReal (P k) * (‖scale k^(f k/2)‖ₑ * Wn k)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← ENNReal.ofReal_prod_of_nonneg (fun k _ => hP k)]
    calc
      _ = ENNReal.ofReal ((r.factorial : ℝ)⁻¹ * Y * Q) *
          ((∏ k, ‖scale k^(f k/2)‖ₑ) * ∏ k, Wn k) := by
        rw [ENNReal.ofReal_mul (show 0 ≤ (r.factorial : ℝ)⁻¹ * Y by positivity),
          ENNReal.ofReal_mul (show 0 ≤ (r.factorial : ℝ)⁻¹ by positivity)]
        ac_rfl
      _ ≤ ENNReal.ofReal ((R/4) * θ^r * ∏ k, P k) *
          ((∏ k, ‖scale k^(f k/2)‖ₑ) * ∏ k, Wn k) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hPriceReal) le_rfl
      _ = _ := by
        rw [ENNReal.ofReal_mul (show 0 ≤ (R/4) * θ^r by positivity),
          ENNReal.ofReal_mul (show 0 ≤ R/4 by positivity)]
        ac_rfl

  refine (ENNReal.tsum_le_tsum hTerm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective mass)).trans ?_
  refine (mul_le_mul' le_rfl (hRaw.trans hPrice)).trans ?_
  have hUnit : F * ENNReal.ofReal (R/4) ≤ C := by
    have hCancel : ENNReal.ofReal R⁻¹ * ENNReal.ofReal R = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one]
    calc
      _ = C * (ENNReal.ofReal R⁻¹ * ENNReal.ofReal R) * ENNReal.ofReal (1/4) := by
        rw [show R/4 = R * (1/4) by ring, ENNReal.ofReal_mul hR.le]
        dsimp only [F]
        ac_rfl
      _ ≤ _ := by rw [hCancel, mul_one]; exact mul_le_of_le_one_right' (by norm_num)
  calc
    _ = (F * ENNReal.ofReal (R/4)) * (ENNReal.ofReal θ^r * ∏ k, price k) := by ac_rfl
    _ ≤ C * (ENNReal.ofReal θ^r * ∏ k, price k) := mul_le_mul' hUnit le_rfl
    _ = _ := by rw [mul_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
