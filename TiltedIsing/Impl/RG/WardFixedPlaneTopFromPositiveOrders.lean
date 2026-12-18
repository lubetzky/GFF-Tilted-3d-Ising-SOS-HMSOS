-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneTopMass
import TiltedIsing.Impl.Reference.SelectedCenteredKineticWinding
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A positive-order UV comparison supplies the initial signed defect
of the growing-horizon induction once the centered kinetic term is included. -/
theorem selectedWardFixedPlane_topMass_of_positiveOrders
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d κ₀ J₀ w₀ : ℝ, 0 < d ∧ 0 < κ₀ ∧ 0 < J₀ ∧ 0 < w₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (L κ ρ J w : ℝ),
      ‖g‖ < d → ∀ hL : 0 < L, 0 ≤ κ → κ ≤ κ₀ → 0 ≤ J → 0 < w →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let t := packet7InitialRadius D/2
      let T := t*L
      let z := nativeStepRatio D g 0
      let γ := g / (Q.discriminant : ℂ)
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      let K := nativeCenteredC3KineticCoefficient Q t T 0 z a
      let Kplane (ω : ℤˣ) :=
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
          nativeCenteredKineticPositions
      letI : Fact (0 < T) := ⟨mul_pos ((packet7C3SelectedChart_gaussianWidth_mem_compact P i).1.trans_le
        (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1) hL⟩
      ∀ (U V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      let base := nativePositionOrdinaryTrackSeedLabels
      let u : NativePositionWords base.2 :=
        Fin.cases (nativeCenteredZeroMeasure z γ U K) (fun _ l => PEmpty.elim l)
      let v : NativePositionWords base.2 :=
        Fin.cases (nativeCenteredZeroMeasure z γ V Kplane) (fun _ l => PEmpty.elim l)
      let M (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
        ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
          ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U f hf β (r+1)-V f hf β (r+1)).variation)
        else 0
      (∑' f : ℕ, ENNReal.ofReal (ρ^f) * M f) ≤ ENNReal.ofReal (J*‖g‖*Real.exp (-w*Real.sqrt L)) →
      nativeJetFamilyMassAt (base.2.degree 0) T κ ρ 1 1 (base.2.directions 0) (u 0-v 0) ≤
        ENNReal.ofReal ((J+J₀*ρ^2)*‖g‖*Real.exp (-(min w w₀)*Real.sqrt L)) := by
  obtain ⟨d, C, hd, hC, hz⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨B, e, κ₀, hB, he, hκ, hKin⟩ :=
    nativeCenteredC3KineticCoefficient_signedWinding_le nativeUVC3Parameters
  let lo := s.val / (4 * (1+b*s.val))
  have hlo : 0 < lo := div_pos s.property (by positivity [P.hb.le, s.property.le])
  let w₀ := e * √(lo/2)
  have hw₀ : 0 < w₀ := mul_pos he (Real.sqrt_pos.mpr (half_pos hlo))
  refine ⟨d, κ₀, 4*B*C, w₀, hd, hκ, by positivity, hw₀, ?_⟩
  intro i g L κ ρ J w hg hL hk hcap hJ hw D Q t T z γ a K Kplane U V base u v M hOrd
  have htlo : lo ≤ t := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have htz : 0 < t := hlo.trans_le htlo
  let : Fact (0 < T) := ⟨mul_pos htz hL⟩
  obtain ⟨hz₁, hz₂, _⟩ := hz i g hg
  let tail := Real.exp (-(min w w₀)*Real.sqrt L)
  have hRate : Real.exp (-e*√(T/2)) ≤ tail := by
    have hroot : √(lo/2)*√L ≤ √(T/2) := by
      rw [← Real.sqrt_mul (half_pos hlo).le]
      apply Real.sqrt_le_sqrt
      dsimp only [T]
      linarith only [mul_le_mul_of_nonneg_right htlo hL.le]
    apply Real.exp_le_exp.mpr
    dsimp only [tail, w₀]
    nlinarith only [mul_le_mul_of_nonneg_left hroot he.le,
      mul_le_mul_of_nonneg_right (min_le_right w w₀) (Real.sqrt_nonneg L)]
  have hCoeff (ω : ℤˣ) :
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(K ω-Kplane ω).variation) ≤
        ENNReal.ofReal (B*(C*‖g‖)*tail) := by
    refine (hKin Q rfl t T κ htz hk hcap z ω).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz₁ hB.le) hRate (by positivity) (by positivity)
  have hr : ‖(1+z)⁻¹‖ₑ ≤ ENNReal.ofReal 2 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (inverseRatio_norm_le_two hz₂)
  have hcard : Fintype.card ℤˣ = 2 := by decide
  have hkPart : ENNReal.ofReal (ρ^2) * (‖(1+z)⁻¹‖ₑ *
      ∑ ω, ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(K ω-Kplane ω).variation) ≤
        ENNReal.ofReal ((4*B*C*ρ^2)*‖g‖*tail) := by
    calc
      _ ≤ ENNReal.ofReal (ρ^2) * (ENNReal.ofReal 2 *
          ∑ _ : ℤˣ, ENNReal.ofReal (B*(C*‖g‖)*tail)) :=
        mul_le_mul' le_rfl (mul_le_mul' hr (Finset.sum_le_sum fun ω _ => hCoeff ω))
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, hcard, two_nsmul,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (sq_nonneg ρ)]
        congr 1
        ring
  have hOrd' : (∑' f, ENNReal.ofReal (ρ^f) * M f) ≤ ENNReal.ofReal (J*‖g‖*tail) := by
    refine hOrd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_left w w₀) (Real.sqrt_nonneg L)])
  apply wardFixedPlane_topMass_of_signedOrderDifferences T κ ρ (J+4*B*C*ρ^2) (min w w₀) L g z γ U V K Kplane
  refine (add_le_add hOrd' hkPart).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Weak51.WardMerger
