-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3CoefficientLifts
import TiltedIsing.Impl.Reference.LatticeTaylorBranch
import TiltedIsing.Impl.Reference.LatticeTorusReconstruction
import Mathlib.Tactic

/-! # The signed native coefficient readout across reconstruction -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT20Parameters
open Packet7R1 TwoBlock

/-- The physical lattice lift preserves the retained Fourier test after
returning each lattice address to square-torus coordinates. In these
coordinates Haar restoration contributes the same torus area to both
pinned readouts. External derivative multipliers can multiply this
identity without changing the coefficient measures. -/
theorem packet7C3NativeCoefficientLift_restoredRetainedFourier
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (L : ℝ) (hL : 0 < L)
    (α : Fin (n + 1) → Fin 4) (k : Fin (n + 1) → ℤ × ℤ)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0)
    [Fact (0 < packet7InitialRadius G / 2 * L)] :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let T := s * L
    let ε i := (referenceTorus_jetToLabel (α i)).2
    let q i := jetLabelSign (α i) • P.modeMomentum L (k i)
    let ν := μ.map (fun x => (nativeUVC3PositionEquiv P s
      (packet7C3PositionScale_pos G)).symm ∘ x)
    let U := packet7C3NativePCompositionCoefficientMeasure G j ν
    (∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G j) →
    (∑ i, q i = 0) →
    (∑ i, packet7C3RetainedPhaseSign (ε i) • referenceDensityShellMomentum T (k i)) = 0 →
    Summable (fun y : RGAnchoredPositionTuple n => ‖packet7C3NativePComposition G j ν y‖) →
    (∫ᵛ x, packet7C3RetainedFourierPhase T k ε x
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T (packet7C3SquareOccurrenceMeasure G U)]) =
      (T : ℂ)^2 * ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro P s T ε q ν U hq hqzero hkzero hrows
  have hU : IsFiniteMeasure U.variation :=
    packet7C3NativePCompositionCoefficientMeasure_finite G j ν hrows
  have hSquare : IsFiniteMeasure (packet7C3SquareOccurrenceMeasure G U).variation := by
    unfold packet7C3SquareOccurrenceMeasure
    infer_instance
  rw [packet7C3RetainedFourierPhase_restored_eq_area_mul_pinned T
    (mul_pos (packet7C3PositionScale_pos G) hL) k ε hkzero,
    packet7C3SquareOccurrenceMeasure_pair G L hL n α k U]
  have hphase (x : (Fin (n + 1) ⊕ Fin 0) → ℝ × ℝ) :
      packet7C3SampledCoefficientPhase α (fun i => P.modeMomentum L (k i)) x =
        ∏ i, o4WardSamplingPhase (q i) (x (.inl i)) := by
    simp only [packet7C3SampledCoefficientPhase, Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    unfold o4WardSamplingPhase q momentumPairing
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    congr 1
    ring
  change (T : ℂ)^2 * (∫ᵛ x, packet7C3SampledCoefficientPhase α
      (fun i => P.modeMomentum L (k i)) x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) = _
  rw [funext hphase]
  exact congrArg ((T : ℂ)^2 * ·)
    (packet7C3NativeCoefficientLift_fourier_readout G s (packet7C3PositionScale_pos G)
      j n q hq hqzero μ hpin hrows)

/-- A finite set of exterior coordinates suffices for the full
receiving-mask test in the lift contract. The reconstruction identity
is needed only after projection to the mask. -/
theorem nativeReceiving_hasSum_of_coordinateReconstruction
    {I : Type*} (c L : ℝ) (j : ℕ) (X J : Alg (irDim c L))
    (before after : I → Alg (irDim c L))
    (hJ : nativeReceivingLowModeProjection c L j J = nativeReceivingLowModeProjection c L j X)
    (hrow : ∀ a, nativeReceivingLowModeProjection c L j (after a) =
      nativeReceivingLowModeProjection c L j (before a))
    (hcoords : ∀ u, HasSum (fun a => (basis _).coord u (before a)) ((basis _).coord u J))
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (hread : ∀ Y, read (nativeReceivingLowModeProjection c L j Y) = read Y) :
    HasSum (fun a => read (after a)) (read (nativeReceivingLowModeProjection c L j X)) := by
  classical
  have h (Y : Alg (irDim c L)) :
      read Y = ∑ u, ((basis _).coord u Y) * read (basis _ u) := by
    conv_lhs => rw [← (basis (irDim c L)).sum_repr Y]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hSum :
      HasSum (fun a => ∑ u, (basis _).coord u (before a) * read (basis _ u))
        (∑ u, (basis _).coord u J * read (basis _ u)) :=
    hasSum_sum fun u _ => (hcoords u).mul_right _
  simp_rw [← h] at hSum
  rw [← hread J, hJ] at hSum
  apply hSum.congr_fun
  intro a
  rw [← hread (before a), ← hread (after a), hrow a]

/-- At the sampler spatial radius the continuum torus budget pays for
the actual P-composed lift by reserving one factor of `B` in the
degree weight for each fermion occurrence. The continuum positions
here are expressed in the coordinates used in the P sum. -/
theorem packet7C3NativeCoefficientLift_mass_le
    {I : Type*} (G : AdaptedInfraredCutoffData) (j : ℕ) (n : I → ℕ)
    (T κ ρ s : ℝ) (dirs : ∀ a, Fin (n a + 1) → List (Fin 2))
    (μ : ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ) (B : ℝ≥0)
    [Fact (0 < infraredScale G.shell j * T)] :
    let r := infraredScale G.shell j
    let ν a := (μ a).map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm ∘ x)
    let W (a : I) (x : Fin (n a + 1) → ℝ × ℝ) :=
      referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i)
    let E a w := ENNReal.ofReal
      (w^(n a + 1) * (Real.sqrt s)^(n a + 1) * s^(ordinaryJetOrder (dirs a)) / s^2)
    0 ≤ κ →
    (∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (r • x) (r • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ (B : ℝ≥0∞)) →
    ∀ [∀ a, IsFiniteMeasure (ν a).variation],
    (∀ a, ∀ᵐ u ∂(ν a).variation, u 0 = 0) →
    nativeJetFamilyMassAt (fun a => n a + 1) T κ ρ s r dirs
        (packet7C3NativeCoefficientLift G j n μ) ≤
      ∑' a, E a ((B : ℝ) * ρ) * ∫⁻ x, W a x ∂(ν a).variation := by
  classical
  intro r ν W E hκ hrows finiteν hpin
  rw [nativeJetFamilyMassAt, dite_eq_left (show 0 < r*T from Fact.out)]
  unfold nativeJetFamilyMass
  apply ENNReal.tsum_le_tsum
  intro a
  let w (x : (Fin (n a + 1) ⊕ Fin 0) → ℝ × ℝ) := W a (x ∘ Sum.inl)
  have hw : Measurable w := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply (Sum.inl i)).const_smul r)
  have hweight (x : (Fin (n a + 1) ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) = w x := by
    unfold w W referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
    congr 2
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => exact ⟨i, hi⟩
      | inr i => exact Fin.elim0 i
    · rintro ⟨i, hi⟩
      exact ⟨.inl i, hi⟩
  have hmeasure : packet7C3NativeCoefficientLift G j n μ a =
      nativeJetLatticeRowMeasure rgIntegerDisplacement
        (fun y : RGAnchoredPositionTuple (n a) => Sum.elim y.val Fin.elim0)
        (packet7C3NativePComposition G j (ν a)) := by
    unfold packet7C3NativeCoefficientLift packet7C3NativePCompositionCoefficientMeasure
      nativeJetLatticeRowMeasure
    congr 1
    funext y i
    cases i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  have hm : (∫⁻ x, w x ∂(packet7C3NativeCoefficientLift G j n μ a).variation) ≤
      (B : ℝ≥0∞)^(n a + 1) * ∫⁻ x, W a x ∂(ν a).variation := by
    rw [hmeasure]
    exact (nativeJetLatticeRowMeasure_weight_le _ _ _ w hw).trans
      (packet7C3NativePComposition_torusWeight_le G j (n a) r (r*T) κ hκ
        (B : ℝ≥0∞) hrows (ν a) (hpin a))
  have hfactor : E a ((B : ℝ) * ρ) = (B : ℝ≥0∞)^(n a + 1) * E a ρ := by
    unfold E
    rw [mul_pow, mul_assoc, mul_assoc, mul_div_assoc,
      ENNReal.ofReal_mul (pow_nonneg B.coe_nonneg _),
      ENNReal.ofReal_pow B.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← mul_assoc]
  rw [nativeJetMass_zeroSources, ordinaryJetMass]
  simp_rw [hweight]
  change E a ρ * _ ≤ _
  exact (mul_le_mul' le_rfl hm).trans_eq (by rw [hfactor]; ac_rfl)

end TiltedIsing.Impl.Reference
