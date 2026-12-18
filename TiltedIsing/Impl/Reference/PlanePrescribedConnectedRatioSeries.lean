-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedRatioOrderBudget
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # The connected plane series under a prescribed ratio change -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed variation of the normalized connected rows of one ordered tuple. -/
@[expose] noncomputable def nativePositionPlaneConnectedRatioDifferenceTupleMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z z' incoming ζ : ℂ) (κ ρ : ℝ)
    (U : NativePositionWords labels) {m : Fin 2} {r : ℕ} (p : NativePositionShellTuple I m r) :
    ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let f (i : Fin (r+1)) := labels.degree _ (p i)
  let β (i : Fin (r+1)) := labels.colors _ (p i)
  let dirs (i : Fin (r+1)) := labels.directions _ (p i)
  let trim (K : NativePositionRetainedSubset f β) := K.trim dirs (nativePositionSourceDegree_le m)
  let d (a : Fin 2) := if a = 0 then (1 : ℂ) else incoming⁻¹
  let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
  let row (a : ℂ) (l : NativePositionTrimFamilyLabel trim) :=
    l.1.trimmedCoefficient (nativePositionShellGeometryPAtRatio D j a) nativePositionTrimGeometryP
      0 dirs nativePositionTupleSource (nativePositionSourceDegree_le m)
      (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i)) factor ζ l.2
  nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
    κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row z - row z')

/-- Summing the changed connected tuple rows costs one ratio difference.
A smaller ordinary activity guard pays the order factor. -/
theorem selectedPositionPlaneConnectedSeries_ratioDifference_mass_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' incoming ζ : ℂ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
          (U : NativePositionWords labels) (hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
          (m : Fin 2) (ρ A : ℝ), 0 ≤ ρ →
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else incoming⁻¹
        ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U n l).variation) < ⊤) →
        let e (n : Fin 2) (l : I n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
            ∂((d n ^ (labels.degree n l/2)) • U n l).variation
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
          nativePositionPlaneConnectedRatioDifferenceTupleMass labels D j z z' incoming ζ κ ρ U (nativePositionRootedTuple h p)) ≤
          (832 : ℝ≥0∞) * ENNReal.ofReal
            (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
            ‖z-z'‖ₑ * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, e 0 l) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionPlaneConnectedTuple_geometricRatioDifference_of_inputMass P
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j z z' incoming ζ D R hg hz hz' κ hκ hcap I labels U hDirs m ρ A hρ d hReserve hWin e hsmall
  let C := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  let M (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :=
    nativePositionPlaneConnectedRatioDifferenceTupleMass labels D j z z' incoming ζ κ ρ U (nativePositionRootedTuple h p)
  have hM (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :
      M n h p ≤ 4 * (104*C * ‖z-z'‖ₑ * e m h) * ENNReal.ofReal (2*θ)^(n+1) * ∏ k, e 0 (p k) := by
    let r := n+1
    let q : NativePositionShellTuple I m r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector m l).val
    let keep : Fin m.val ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective m r)
    let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
    have hSlots (l : Fin (r+1)) : Nonempty (Fin (f l) ⊕ Fin (src l)) :=
      ⟨.inl ⟨0, labels.positive _ (q l)⟩⟩
    have hFactor : ‖factor‖ₑ ≤ 1 := by
      by_cases hm : m = 0
      · rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
        simp only [factor, hm, ite_true, norm_inv, Complex.norm_natCast]
        apply inv_le_one_of_one_le₀
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
      · simp [factor, hm]
    have hRow := hTuple i g j z z' hg hz hz' κ hκ hcap β (Nat.succ_pos n) (nativePositionSourceDegree_le m)
      0 dirs (fun l k => hDirs _ _ k) hSlots keep (fun l => U _ (q l))
      (fun l => d (nativePositionTupleSector m l)) factor ζ ρ A hρ hReserve (fun l => hWin _ _)
    let S := ENNReal.ofReal ((5*r+8) * ‖z-z'‖)
    change M n h p ≤ (32 : ℝ≥0∞) * C * ‖factor‖ₑ * ENNReal.ofReal θ^r * S *
      ∏ l, e (nativePositionTupleSector m l) (q l) at hRow
    have hPow : ENNReal.ofReal θ^r * S ≤ 13 * ‖z-z'‖ₑ * ENNReal.ofReal (2*θ)^r := by
      dsimp only [S]
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow hθ.le,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*θ),
        ← ENNReal.ofReal_mul (pow_nonneg hθ.le r),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (13 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (13 : ℝ) * ‖z-z'‖)]
      apply ENNReal.ofReal_le_ofReal
      have h₁ : (r : ℝ) ≤ 2^r := by
        exact_mod_cast (Nat.le_succ r).trans (by simpa using Nat.choose_succ_le_two_pow r 1)
      have h₂ : (1 : ℝ) ≤ 2^r := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [mul_pow (2 : ℝ)]
      calc
        _ = (5*r+8) * (‖z-z'‖ * θ^r) := by ring
        _ ≤ (13 * 2^r) * (‖z-z'‖ * θ^r) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    refine hRow.trans ?_
    rw [Fin.prod_univ_succ]
    change (32 : ℝ≥0∞) * C * ‖factor‖ₑ * ENNReal.ofReal θ^r * S * (e m h * ∏ k, e 0 (p k)) ≤ _
    calc
      _ = (32 * C * ‖factor‖ₑ) * (ENNReal.ofReal θ^r * S) * (e m h * ∏ k, e 0 (p k)) := by ac_rfl
      _ ≤ (32 * C * 1) * (13 * ‖z-z'‖ₑ * ENNReal.ofReal (2*θ)^r) * (e m h * ∏ k, e 0 (p k)) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) hPow) le_rfl
      _ = _ := by
        rw [mul_one, show (32 : ℝ≥0∞) = 4*8 by norm_num, show (104 : ℝ≥0∞) = 8*13 by norm_num]
        ac_rfl
  have hTotal := (nativeSquareRootedConnected_mass_le_of_tupleRows
    (e 0) (fun _ => 0) (e m) (fun _ => 0) (ENNReal.ofReal (2*θ)) (104*C*‖z-z'‖ₑ)
    hsmall M (fun _ _ _ => 0) hM (fun _ _ _ => zero_le)).1
  refine hTotal.trans_eq ?_
  rw [show (832 : ℝ≥0∞) = 104*8 by norm_num]
  unfold C
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
