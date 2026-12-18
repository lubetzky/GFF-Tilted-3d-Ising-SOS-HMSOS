-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchedUnary
import all TiltedIsing.Impl.Reference.NativeMarkedContactComparison
import TiltedIsing.Impl.Reference.NativeColumnCarry

/-! # Absolute unary probe mass at a receiving depth -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The proper unary probes are absolutely summable on the incoming
marked words at any depth, with the same degree reserve as the native limit. -/
theorem routeB_receivingUnaryProbe_summable_of_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ cap : ℝ, 1 ≤ Γ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (w : ℤˣ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let d := (nativeDivisor D g j)⁻¹
      let c := packet7InitialRadius D
      let amp : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (V : NativePositionWords L),
      (∀ l k, (L.directions 1 l k).length ≤ 2) →
      nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (V 1) < ⊤ →
      Summable (fun l : I 1 => ∑' K : NativePositionProperUnarySubset (L.colors 1 l),
        ‖routeBPlaneOutgoingProbe D g w (j+1) amp K.val.colors (K.val.directions (fun _ => L.directions 1 l))
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => L.directions 1 l)
            (fun k => ⟨0,k⟩) (fun _ => V 1 l) (fun _ => d) 1)‖) := by
  classical
  obtain ⟨Γ, cap, hΓ, hcap, hBudget⟩ := routeB_planeProperUnaryProbe_enorm_le_of_inputMass P
  refine ⟨Γ, cap, hΓ, hcap, ?_⟩
  intro i g j w D R d c amp hz κ ρ hκ hκcap hρ hPrice I L V hDirs hV
  let A := ρ/2
  have hA : 0 < A := half_pos hρ
  have hR : 0 < R := by dsimp [R]; positivity
  have hsqrt : Real.sqrt ‖d‖ ≤ 2 :=
    (Real.sqrt_le_sqrt ((nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans
      (show (201/200 : ℝ) ≤ 4 by norm_num))).trans_eq (by norm_num)
  have hDegree : A * Real.sqrt ‖d‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_left hsqrt hA.le).trans_eq (by dsimp [A]; ring)
  have hScaled := (plane_degreeReserve L 1 κ ρ R A hA.le d hDegree V).trans_lt hV
  have hΓA : Γ ≤ (A/4)^2 := by
    have hRoot : Real.sqrt Γ ≤ A/4 := by dsimp only [A]; linarith [Real.sqrt_nonneg Γ]
    simpa only [Real.sq_sqrt (zero_le_one.trans hΓ)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hRoot 2
  let cost := ENNReal.ofReal (2 * ‖nativeDivisor D g (j+1)‖⁻¹ *
    (c/2)⁻¹^2 * ‖amp‖⁻¹^2 / (A/2)^2) * ENNReal.ofReal (16*Γ/A^2)
  let mass (l : I 1) := nativeJetPlaneFamilyMass (m := 1) (fun _ : Unit => L.degree 1 l) κ A R R
    (fun _ => L.directions 1 l) (fun _ => d^(L.degree 1 l/2) • V 1 l)
  let probe (l : I 1) (K : NativePositionProperUnarySubset (L.colors 1 l)) :=
    routeBPlaneOutgoingProbe D g w (j+1) amp K.val.colors (K.val.directions (fun _ => L.directions 1 l))
      (K.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun _ => L.directions 1 l)
        (fun k => ⟨0,k⟩) (fun _ => V 1 l) (fun _ => d) 1)
  have hMassSum : (∑' l, mass l) = nativeJetPlaneFamilyMass (m := 1) (L.degree 1) κ A R R
      (L.directions 1) (fun l => d^(L.degree 1 l/2) • V 1 l) := by
    unfold mass nativeJetPlaneFamilyMass
    apply tsum_congr
    intro l
    rw [tsum_fintype, Fintype.sum_unique]
  have hSum : (∑' l, mass l) < ⊤ := hMassSum.symm ▸ hScaled
  have hBound (l : I 1) : ‖∑' K, ‖probe l K‖‖ₑ ≤ cost * mass l := by
    letI instFinite : IsFiniteMeasure (V 1 l).variation := complexMeasure_isFiniteMeasure_variation _
    have hWin : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V 1 l).variation) < ⊤ :=
      ENNReal.lt_top_of_mul_ne_top_right ((ENNReal.le_tsum l).trans_lt hV).ne
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h := hBudget i g j (hz.trans (by norm_num)) κ hκ hκcap (L.even 1 l)
      (L.colors 1 l) (L.directions 1 l) (hDirs l) (V 1 l) d (A/2) A (half_pos hA) hA
      (by linarith) hΓA hWin w amp
    rw [Real.enorm_eq_ofReal (tsum_nonneg (fun _ => norm_nonneg _)),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) Summable.of_finite]
    simpa only [ofReal_norm, probe, cost, mass] using h
  apply Summable.of_enorm
  refine ((ENNReal.tsum_le_tsum hBound).trans_lt ?_).ne
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hSum

end TiltedIsing.Impl.Reference.Packet7R1
