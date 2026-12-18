-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedPeriodRate
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedSpatialPassages
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import TiltedIsing.Impl.Reference.SelectedCenteredKineticPairing
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients

/-! # The initial signed defect against the actual lifted plane seed -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At fixed window, removing the evaluation period from the compensated
seed keeps its original lifted bare words. The total signed initial
defect is the winding error of the two unit-ratio kinetic measures. -/
theorem finiteWindow_auxiliaryCompensatedSeed_planeMass_le_winding
    (D : AdaptedInfraredCutoffData) :
    ∃ κ C c : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧
      ∀ (w : Window) (T : ℝ), 0 < T →
        (packet7C3Parameters w.D).chi = (packet7C3Parameters D).chi →
        ∀ (g ρ : ℝ) (z : ℂ),
          let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
            (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map
              (fun x => (packet7InitialRadius w.D/2) • x)
          let P := auxiliaryCompensatedPlaneSeed w.D g z X
          (∑' p : AuxiliaryCompensatedWord, ENNReal.ofReal (ρ^auxiliaryCompensatedDegree p) *
            ∫⁻ x, referencePlanar_steinerWeight κ x
              ∂(auxiliaryCompensatedMeasure w g T z p-P p).variation) ≤
          2 * ENNReal.ofReal (ρ^2) *
            (‖(-(1+z)⁻¹)*z‖ₑ * ENNReal.ofReal (C*Real.exp (-c*√(T/2)))) := by
  obtain ⟨C,c,κ,hC,hc,hκ,H⟩ := nativeCenteredC3KineticCoefficient_planarWinding_le
    (packet7C3Parameters D)
  refine ⟨κ,C,c,hκ,hC,hc,?_⟩
  intro w T hT hχ g ρ z X P
  let F (p : AuxiliaryCompensatedWord) := ENNReal.ofReal (ρ^auxiliaryCompensatedDegree p) *
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂(auxiliaryCompensatedMeasure w g T z p-P p).variation
  let s := packet7InitialRadius w.D/2
  let Q := packet7C3Parameters w.D
  let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
  let b : ℂ := (-(1+z)⁻¹)*z
  let K := ENNReal.ofReal (ρ^2) * (‖b‖ₑ * ENNReal.ofReal (C*Real.exp (-c*√(T/2))))
  have hZero (p) : F (.inl p) = 0 := by
    change ENNReal.ofReal (ρ^auxiliaryCompensatedDegree (.inl p)) *
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(P (.inl p)-P (.inl p)).variation) = 0
    simp
  have hOne (v : ℤˣ) : F (.inr v) ≤ K := by
    apply mul_le_mul' le_rfl
    let B := nativeCenteredC3KineticCoefficient Q s T 0 1 a v
    let J := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 1 v q))).map
        nativeCenteredKineticPositions
    have hRow : auxiliaryCompensatedMeasure w g T z (.inr v) = b • B := by
      simp only [auxiliaryCompensatedMeasure, b, B, Q, s, a]
      rw [centeredC3KineticCoefficient_linear, smul_smul]
    have hPlane : P (.inr v) = b • J := rfl
    change (∫⁻ x, referencePlanar_steinerWeight κ x
      ∂(auxiliaryCompensatedMeasure w g T z (.inr v)-P (.inr v)).variation) ≤ _
    rw [hRow, hPlane]
    change (∫⁻ x : Pos 2 0, referencePlanar_steinerWeight κ x ∂(b • B-b • J).variation) ≤ _
    rw [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure]
    apply mul_le_mul' le_rfl
    simpa only [norm_one, mul_one] using
      H Q hχ s T κ hT (packet7InitialRadius_half_pos w.D) hκ.le le_rfl 1 v
  change (∑' p, F p) ≤ _
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [hZero, tsum_zero, zero_add]
  calc
    _ ≤ ∑' _ : ℤˣ, K := ENNReal.tsum_le_tsum hOne
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_units_int, two_nsmul]
      dsimp only [K,b]
      ring

/-- On the selected physical window the actual compensated input and
its lifted plane seed have a linear winding defect in one positive
spatial weight. The degree weight is chosen before the chart. -/
theorem selectedFiniteWindow_compensatedSeed_planeMass_le_linear_winding
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ C c d : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
          let T := packet7InitialRadius w.D/2*L
          let z := zAt w g 0
          let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
            (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map
              (fun x => (packet7InitialRadius w.D/2) • x)
          let V := auxiliaryCompensatedPlaneSeed w.D g z X
          (∑' p : AuxiliaryCompensatedWord, ENNReal.ofReal (ρ^auxiliaryCompensatedDegree p) *
            ∫⁻ x, referencePlanar_steinerWeight κ x
              ∂(auxiliaryCompensatedMeasure w g T z p-V p).variation) ≤
          ENNReal.ofReal (C * |g| * Real.exp (-c*√(T/2))) := by
  classical
  rcases isEmpty_or_nonempty (W.weights × DressedSourceParameter s.val b) with h | h
  · exact ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos,fun i => (h.false i).elim⟩
  obtain ⟨κ,C,c,hκ,hC,hc,hSeed⟩ := finiteWindow_auxiliaryCompensatedSeed_planeMass_le_winding
    (packet7C3SelectedChart P h.some)
  obtain ⟨A,d,hA,hd,hFactor⟩ := selectedFiniteWindow_seedKineticFactor_eventually_le_linear P
  refine ⟨κ,2*ρ^2*A*C,c,d,hκ,by positivity,hc,hd,?_⟩
  intro i g hg
  filter_upwards [hFactor i g hg] with L hL'
  intro hL
  filter_upwards [hL' hL] with N hN
  intro w T z X V
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hL
  refine (hSeed w T hT rfl g ρ z).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' hN le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
