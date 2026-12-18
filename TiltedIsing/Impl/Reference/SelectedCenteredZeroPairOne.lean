-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
public import TiltedIsing.Impl.Reference.SelectedCenteredPairHistory
import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedSingle
import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.Tactic

/-! # The linear arity of the actual selected shell-zero pair -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The arity-one selected pair of the actual centered shell-zero
pencil costs the full ordinary input mass, including the signed
localized kinetic term. It contains the outgoing divisor once. -/
theorem selectedCenteredZeroLog_one_bound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
        ‖g‖ < d → ∀ {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := (c/2)*L
        1 ≤ T → ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        ‖nativeOutgoingProbe D g w L 1 (nativeCenteredLogCoefficient D g w L 0 x τ 1)‖ₑ ≤
          ENNReal.ofReal (‖nativeCarry D 0 g‖ * ((c/2)*(packet7C3Parameters D).sqrtDisc) * (C * ‖g‖)) := by
  classical
  obtain ⟨Γ, κ, hΓ, hκ, H⟩ := selectedCenteredZeroOccupiedPair_single_placements_le P
  let ρ := 1 + 4 * Real.sqrt Γ
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (by positivity : 0 ≤ 4 * Real.sqrt Γ)
  obtain ⟨du, C, k, hdu, hC, hk, U, Uplane, hPlane, hU⟩ :=
    selectedCenteredZeroInput_signedBudget P ρ (zero_lt_one.trans_le hρ)
  obtain ⟨dz, C', hdz, hC', hGuard⟩ := selectedNativeUV_kinetic_le P
  refine ⟨min du dz, C, κ, lt_min hdu hdz, hC, hκ, ?_⟩
  intro i g w hg L hL x τ D c T hSide hn hτ
  let Q := packet7C3Parameters D
  let t := c/2
  letI periodPositive : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  let z := nativeStepRatio D g 0
  let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let b₀ := g / (Q.discriminant : ℂ)
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
  let width : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let side : {T : ℝ // 1 ≤ T} := ⟨T,hSide⟩
  let μ := nativeCenteredC3KineticCoefficient Q t T 0 z a
  let V := nativeCenteredZeroMeasure z b₀ (fun f hf β r => U f hf β width side r) μ
  let J := rescaleEven (1+z)⁻¹
    (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
      nativeCenteredKinetic Q c L 0 z)
  have hgu : ‖g‖ < du := hg.trans_le (min_le_left _ _)
  have hgz : ‖g‖ < dz := hg.trans_le (min_le_right _ _)
  have hz : ‖z‖ ≤ 1/2 := (hGuard i g hgz).2.1
  have hInput := (hU i g hgu).2 L hL hSide
  obtain ⟨hmass, hcoord, hsum⟩ := hInput.2.2.2.2 hρ
  let mass := ∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ
  have hm : mass ≤ ENNReal.ofReal (C * ‖g‖) := hmass
  haveI hV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation := by
    refine ⟨lt_of_le_of_lt (le_trans ?_ (ENNReal.le_tsum
      (f := fun l => ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ) l))
        (hm.trans_lt ENNReal.ofReal_lt_top)⟩
    apply le_mul_of_one_le_left'
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
  have he (l : NativeCenteredZeroIndex) : Even (nativeCenteredZeroDegree l) := by
    cases l with
    | inl l => exact l.1.property.2
    | inr l => change Even 2; decide
  have hmesh : planeNorm (adaptedMode L (0,0)) ≤ packet7InitialRadius D / 2^0 := by
    simpa only [pow_zero, div_one] using (Finset.mem_filter.mp hn).2.le
  have hp : ‖adaptedMode L (0,0)‖ ≤ c :=
    (norm_le_planeNorm _).trans ((Finset.mem_filter.mp hn).2.le)
  let Cτ l := nativeReceivingCovariance D g L 0 l * (1 + τ * nativeCenteredCovarianceDirection D g w L 0 x l)
  let R := nativeOutgoingProbe D g w L 1
  let E := ‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc)
  let massWord (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
    (V l).variation univ
  have hlocal := (nativeCenteredLogCoefficient_eq_localizedKinetic D g w L 0 x τ 1 hmesh).2
  rw [hlocal]
  have h := nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    nativeCenteredZeroDegree c L T a nativeCenteredZeroColors V Cτ R J 1 hcoord hsum
  have hbound :
      ‖R (stepLogCoefficient Cτ (substitute J) 1)‖ₑ ≤
        ∑' p : Fin 1 → NativeCenteredZeroIndex, ENNReal.ofReal E * massWord (p 0) := by
    apply h.enorm_le_of_bounded ENNReal.summable.hasSum
    intro p
    rw [enorm_mul, ← ofReal_norm, norm_inv, Complex.norm_natCast]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, ENNReal.ofReal_one, one_mul]
    exact (nativeCenteredPair_wordIntegral_le_occupied D g w L 0 x τ hn
      (fun l => nativeCenteredZeroColors (p l)) (fun l => he (p l)) (fun l => V (p l))).trans
      (H i g w hL x τ hz hp hτ hn (nativeCenteredZeroDegree ∘ p)
        (fun l => nativeCenteredZeroColors (p l)) (fun l => V (p l)) ρ (le_refl _))
  have hsum₀ : (∑' p : Fin 1 → NativeCenteredZeroIndex, ENNReal.ofReal E * massWord (p 0)) =
      ENNReal.ofReal E * mass := by
    rw [← ENNReal.tsum_mul_left]
    exact (Equiv.funUnique (Fin 1) NativeCenteredZeroIndex).tsum_eq (fun l => ENNReal.ofReal E * massWord l)
  have hE : 0 ≤ E := by
    have ht : 0 < t := (packet7C3_selectedTopCarrier D).1
    positivity [Q.sqrtDisc_pos]
  exact (hbound.trans_eq hsum₀).trans
    ((mul_le_mul' le_rfl hm).trans_eq (ENNReal.ofReal_mul hE).symm)

end TiltedIsing.Impl.Reference.Packet7R1
