-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshWord
import Mathlib.Tactic

/-! # Inverse-period bound for the higher-jet quadratic remainder -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On retained corner modes the receiving mask preserves the diagonal
quadratic mesh. -/
theorem nativePositionQuadraticMeshRead_lowModeProjection (c L T : ℝ) (j : ℕ)
    (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,w) ∈ lowShellModes c L j)
    (V : Alg (irDim c L)) :
    nativePositionQuadraticMeshRead c L w axis (nativeReceivingLowModeProjection c L j V) =
      nativePositionQuadraticMeshRead c L w axis V := by
  simpa using nativePositionQuadraticMeshRead_of_maskedPairCoords c L T j w axis hMode
    (Finset.univ : Finset Unit) (fun _ => nativeReceivingLowModeProjection c L j V) V 1 (by
      intro u _ _ hMask
      simp [hMask])

/-- Each quadratic branch with at least two derivatives has an
inverse-period bound in the pretrim mass, for mass and either slope. -/
theorem nativePositionQuadraticMeshRead_higherJet_le_pretrim
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (κ ρ r : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    [Fact (0 < (packet7InitialRadius D/2)*L)] [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (hFine : Real.pi / ((packet7InitialRadius D/2)*L) ≤ r/2) (hPeriod : Real.pi ≤ L)
    (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n,hn⟩,w) ∈ lowShellModes (packet7InitialRadius D) L j)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (hOrder : 2 ≤ ordinaryJetOrder dirs)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖nativePositionQuadraticMeshRead c L w axis (nativeReceivingLowModeProjection c L j
      (nativeSuccessorPairedJetWord c L T a β dirs μ))‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*r*ρ^2))) * ordinaryJetMass T κ ρ (r/2) r dirs μ := by
  intro c T Q a
  rw [nativePositionQuadraticMeshRead_lowModeProjection c L T j w axis hMode]
  have h := nativePositionQuadraticMeshRead_pairedWord_enorm_le D hL
    (fun n hn => (hMode n hn).1) w axis β dirs (by omega) μ
  let A := Real.pi/T
  let s := r/2
  let n := ordinaryJetOrder dirs
  have hT : 0 < T := Fact.out
  have hs : 0 < s := half_pos hr
  have hA : 0 ≤ A := div_nonneg Real.pi_pos.le hT.le
  have hn : n = (n-1)+1 := by dsimp [n]; omega
  have hPower : A^(n-1) ≤ (A/s)*s^(n-1) := by
    have hFine' : A/s ≤ 1 := (div_le_one hs).mpr hFine
    have he : 1 ≤ n-1 := by dsimp [n]; omega
    rw [show A^(n-1) = (A/s)^(n-1)*s^(n-1) by rw [← mul_pow, div_mul_cancel₀ _ hs.ne']]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (div_nonneg hA hs.le) hFine' he).trans_eq (pow_one _))
      (pow_nonneg hs.le _)
  have hAxis : (if axis.isSome then A^(n-1) else c/2 * A^n) ≤ A^(n-1) := by
    cases axis with
    | some i => rfl
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      have hChart : 0 < c/2 := (mul_pos_iff_of_pos_right hL).mp hT
      have hSmall : c/2 * A ≤ 1 := by
        dsimp only [A, T]
        rw [show c/2 * (Real.pi / (c/2*L)) = Real.pi / L by
          field_simp [show c ≠ 0 by linarith only [hChart]]]
        exact (div_le_one hL).mpr hPeriod
      have he : A^n = A^(n-1)*A := by rw [← pow_succ, ← hn]
      rw [he, mul_left_comm]
      exact mul_le_of_le_one_right (pow_nonneg hA _) hSmall
  have hWeight : μ.variation Set.univ ≤
      ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
    simpa only [lintegral_one] using lintegral_mono (μ := μ.variation)
      (fun x => referenceUV_torusSteinerWeight_one_le (r*T) κ hκ (r • x))
  refine h.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hAxis.trans hPower) Q.sqrtDisc_pos.le)) hWeight).trans_eq ?_)
  have hCoef : ENNReal.ofReal (Q.sqrtDisc * (A/s*s^(n-1))) =
      ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*r*ρ^2))) *
        ENNReal.ofReal (ρ^2*s*s^n/s^2) := by
    rw [← ENNReal.ofReal_mul (by positivity [Q.sqrtDisc_pos])]
    congr 1
    have hSn : s^n = s^(n-1)*s := by rw [← pow_succ, ← hn]
    rw [hSn]
    dsimp [A, s]
    field_simp
  change ENNReal.ofReal (Q.sqrtDisc * (A/s*s^(n-1))) * _ =
    ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T*r*ρ^2))) *
      (ENNReal.ofReal (ρ^2 * (Real.sqrt s)^2 * s^n / s^2) * _)
  rw [Real.sq_sqrt hs.le, hCoef, mul_assoc]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
