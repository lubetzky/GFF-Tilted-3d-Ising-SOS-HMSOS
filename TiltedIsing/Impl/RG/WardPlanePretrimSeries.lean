-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTrimmedOrdinaryWinding
import TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
import all TiltedIsing.Impl.Reference.PositionTorusConnectedBudget
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The absolute plane pretrim budget at the stronger spatial weight
sums the positive ordinary orders with their actual logarithm factors. -/
theorem selectedWardOrdinaryPlanePretrimSeries_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
          (a A : ℝ), 0 ≤ a → a+4*Real.sqrt Γ ≤ A →
        (∀ l k, (labels.directions 0 l k).length ≤ 2) →
        let W (l : I 0) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 l).variation
        (∀ l, W l < ⊤) →
        let e (l : I 0) := ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) * W l
        ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
          nativePositionOrdinaryPlanePretrimTupleMass labels D g j κ a U (nativePositionRootedTuple h p)) ≤
          (128 : ℝ≥0∞) * ENNReal.ofReal θ * (∑' l, e l)^2 := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTuple⟩ := selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I labels U a A ha hReserve hDirs W hW e hSmall
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hA : 0 ≤ A := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hReserve
  let M (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :=
    nativePositionOrdinaryPlanePretrimTupleMass labels D g j κ a U (nativePositionRootedTuple h p)
  have hEach (n : ℕ) (h : I 0) (p : Fin (n+1) → I 0) :
      M n h p ≤ (16 : ℝ≥0∞)*(2*(n+1 : ℝ≥0∞)+0)*ENNReal.ofReal (2*θ)^(n+1)*e h*∏ k, e (p k) := by
    let r := n+1
    let q : NativePositionShellTuple I 0 r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector 0 l).val
    let keep : Fin (0 : Fin 2).val ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective 0 r)
    have hSrc : (0 : ℕ) = ∑ l, src l := by
      simpa only [Fin.val_zero, Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keep
    have hIn (l : Fin (r+1)) :
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U _ (q l)).variation) < ⊤ :=
      Fin.cases (hW h) (fun k => hW (p k)) l
    have hDirs' (l : Fin (r+1)) (k : Fin (f l)) : (dirs l k).length ≤ 2 := by
      revert k
      exact Fin.cases (hDirs h) (fun k => hDirs (p k)) l
    have hSlots (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    let fac : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    have hFac : ‖fac‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simp only [fac, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    let Wl (l : Fin (r+1)) :=
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U _ (q l)).variation
    let X := ‖fac*(r.factorial : ℂ)⁻¹ * ∏ l : Fin (r+1), (1 : ℂ)^(f l/2)‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ l, f l) * R^(∑ l, ordinaryJetOrder (dirs l)) / R^(2*r))
    let Y := ENNReal.ofReal (((r-1).factorial : ℝ)/4^(r+1)*(B/Γ)^r * A^(∑ l, f l))
    have hP := (hTuple i g j hz κ hκ hcap β (Nat.succ_pos n) 0 dirs hDirs' hSlots keep
      (fun l => U _ (q l)) (fun _ => 1) fac a A ha hReserve hIn).2
    have hAbs : M n h p ≤ ENNReal.ofReal (4/R^2)*((∏ l, Wl l)*X*Y) :=
      mul_le_mul' le_rfl hP
    have hPrice := positionTorusTuple_geometricWeight_le (m := 0) (Nat.succ_pos n) f
      (fun l => ordinaryJetOrder (dirs l)) src hSrc R A θ hR hA hθ.le (fun _ => 1) fac 1 Wl
    let e' (l : Fin (r+1)) := ENNReal.ofReal (A^(f l)*(Real.sqrt R)^(f l) *
        R^(ordinaryJetOrder (dirs l)+src l)/R^2) * (‖(1 : ℂ)^(f l/2)‖ₑ*Wl l)
    have hE (l : Fin (r+1)) : e' l = e (Fin.cases h p l) := by
      refine Fin.cases ?_ (fun k => ?_) l
      · simp only [e', e, Wl, W, q, nativePositionRootedTuple, f, dirs, src, nativePositionTupleSector,
          Fin.val_zero, Nat.add_zero, one_pow, enorm_one, one_mul]
        rfl
      · simp only [e', e, Wl, W, q, nativePositionRootedTuple, f, dirs, src, nativePositionTupleSector,
          Fin.val_zero, Nat.add_zero, one_pow, enorm_one, one_mul]
        rfl
    have hProd : (∏ l, e' l) = e h * ∏ k, e (p k) := by
      rw [Fin.prod_univ_succ, hE 0]
      congr 1
      exact Finset.prod_congr rfl (fun k _ => hE k.succ)
    have hEst : (∏ l, Wl l)*(8*1*(ENNReal.ofReal (4/R^2)*(X*Y))) ≤
        32*1*‖fac‖ₑ*ENNReal.ofReal (2*θ)^r*(∏ l, e' l) := by
      simpa only [pow_zero, mul_one] using hPrice
    refine hAbs.trans ?_
    calc
      _ ≤ ENNReal.ofReal (4/R^2)*((∏ l, Wl l)*X*Y)*(8*1) :=
        le_mul_of_one_le_right' (by norm_num)
      _ = _ := by
        show _ = (∏ l, Wl l)*(8*1*(ENNReal.ofReal (4/R^2)*(X*Y)))
        ac_rfl
      _ ≤ _ := hEst
      _ ≤ _ := by
        rw [mul_one, hProd, ← mul_assoc, show (16 : ℝ≥0∞)*(2*(n+1)+0) = 32*(n+1) by ring]
        have hLinear : ‖fac‖ₑ ≤ (n+1 : ℝ≥0∞) :=
          hFac.trans (by exact le_add_of_nonneg_left zero_le)
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hLinear) le_rfl) le_rfl) le_rfl
  refine (wardWinding_orderSum_le_of_tupleMass e e (ENNReal.ofReal (2*θ)) 0 16 hSmall M hEach).trans_eq ?_
  rw [pow_two, add_zero, show (128 : ℝ≥0∞) = 4*16*2 by norm_num]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
