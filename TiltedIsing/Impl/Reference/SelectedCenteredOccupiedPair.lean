-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupied
public import TiltedIsing.Impl.Reference.SelectedCenteredPairArea
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.JetKernelOneStepHistoryWickCount
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import Mathlib.Tactic

/-! # Sum of the occupied histories of one selected pair placement -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The restored signed integral for a specified placement of the two
surviving fields. The two Wick signs can be supplied as a scalar factor
outside the integral. -/
@[expose] noncomputable def nativeCenteredRestoredPairHistory
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (u v : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (keep : Fin 2 → Σ i, Fin (f i)) (β : Fin 2 → Bool × Bool)
    (S : Finset (ForestPair (Fin (n+1))))
    (H : ContractionHistory m S.toList.length)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] : ℂ :=
  let Q := packet7C3Parameters D
  let c := packet7InitialRadius D
  let t := c/2
  let T := t*L
  let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let C (y : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k => ∑ l,
    packet7C3RetainedPositionProbe c L T a (χ h,true) (y (u h).1 (.inl (u h).2)) (phiIdx l false) *
    (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
    packet7C3RetainedPositionProbe c L T a (ψ k,false) (y (v k).1 (.inl (v k).2)) (phiIdx l true)
  let F (y : X) := nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2
    (fun k => packet7C3RetainedPositionProbe c L T a (β k) (y (keep k).1 (.inl (keep k).2))))
  ∫ᵛ y, F y * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (u k).1) (fun k => (v k).1) (C y) p H).det) *
    contractionCovarianceProduct (C y) H) ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))]

/-- All compatible Wick histories of the selected pair placement pay
the occupied capacities of the contracted slots. The outgoing probe
cancels the free restored Haar area before the histories are summed. -/
theorem selectedCenteredOccupiedPair_historySum_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ B κ : ℝ, 1 ≤ Γ ∧ 0 < B ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        let r := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c*r →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] {n m : ℕ} {f : Fin (n+1) → ℕ}
          (u v : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
          (keep : Fin 2 → Σ i, Fin (f i)) (β : Fin 2 → Bool × Bool)
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation]
          (capacity : Fin (n+1) → ℕ)
          (hc : ∀ i, Nat.card {k : Fin m ⊕ Fin m //
            Sum.elim (fun k => (u k).1) (fun k => (v k).1) k = i} = capacity i),
          let Trees := wickSpanningTrees (V := Fin (n+1))
          ∀ (ε : ∀ S : Trees, JetKernelOneStepCompatibleHistories S.val.toList
                (fun k => (u k).1) (fun k => (v k).1) → ℂ)
            (_ : ∀ S H, ‖ε S H‖ ≤ 1),
          (∑ S : Trees, ∑ H : JetKernelOneStepCompatibleHistories S.val.toList
            (fun k => (u k).1) (fun k => (v k).1),
            ‖ε S H * nativeCenteredRestoredPairHistory D g w L j x τ u v χ ψ keep β S.val H.val U‖ₑ) ≤
            (ENNReal.ofReal (‖nativeCarry D j g‖ * (t*Q.sqrtDisc)) * ∏ k, (U k).variation Set.univ) *
              ((Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ≥0∞) *
                ENNReal.ofReal ((Γ*r)^(m-n)) * ENNReal.ofReal ((B/r)^n)) := by
  classical
  obtain ⟨Γ, B, κ, hΓ, hB, hκ, hI⟩ := selectedCenteredOccupiedHistory_integral_le P
  refine ⟨Γ, B, κ, hΓ, hB, hκ, ?_⟩
  intro i g w L hL j x τ D Q c t T r hz hp hτ hn _ n m f u v χ ψ keep β U _ capacity hc Trees ε hε
  let bv (k : Fin m) := (u k).1
  let wv (k : Fin m) := (v k).1
  have hcount : (∑ S : Trees, Fintype.card (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees capacity) := by
    have h := jetKernelOneStep_wick_histories_sum_le_assigned bv wv
    have hcap (i : Fin (n+1)) :
        Nat.card {k : Fin m ⊕ Fin m // Sum.elim bv wv k = i} = capacity i := hc i
    simp_rw [hcap] at h
    rw [← Finset.sum_coe_sort] at h
    simpa only [Trees, JetKernelOneStepCompatibleHistories, Fintype.card_coe] using h
  let A := ‖nativeCarry D j g‖ * (t*Q.sqrtDisc)
  have hA : 0 ≤ A := by positivity [packet7Radius_pos D, Q.sqrtDisc_pos]
  have hT : 0 < T := Fact.out
  let M := ENNReal.ofReal A * ∏ k, (U k).variation Set.univ
  let F := ENNReal.ofReal ((Γ*r)^(m-n)) * ENNReal.ofReal ((B/r)^n)
  have hI' (S : Trees) (H : JetKernelOneStepCompatibleHistories S.val.toList bv wv) :
      ‖ε S H * nativeCenteredRestoredPairHistory D g w L j x τ u v χ ψ keep β S.val H.val U‖ₑ ≤
        M * F := by
    rw [enorm_mul]
    have he : ‖ε S H‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hε S H)
    refine (mul_le_mul' he le_rfl).trans ?_
    rw [one_mul]
    unfold nativeCenteredRestoredPairHistory
    dsimp only
    refine (hI i g w hL j x τ hz hp hτ 0 S.val S.property u v χ ψ H U _
      (ENNReal.ofReal (A / T^2)) ?_).trans_eq ?_
    · intro y
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀ (sq_pos_of_pos hT), mul_comm]
      exact nativeOutgoingProbe_retainedPair_area_le D g w hL j hn β
        (fun k => y (keep k).1 (.inl (keep k).2))
    · rw [referenceUV_squareTorus_haarArea T hT]
      have hcancel : ENNReal.ofReal (A/T^2) * ENNReal.ofReal (T^2) = ENNReal.ofReal A := by
        rw [← ENNReal.ofReal_mul (div_nonneg hA (sq_nonneg T)), div_mul_cancel₀ _ (pow_ne_zero _ hT.ne')]
      dsimp only [M, F]
      calc
        _ = (ENNReal.ofReal (A/T^2) * ENNReal.ofReal (T^2)) *
            ((∏ k, (U k).variation Set.univ) *
              (ENNReal.ofReal ((Γ*r)^(m-n)) * ENNReal.ofReal ((B/r)^n))) := by ac_rfl
        _ = _ := by rw [hcancel, mul_assoc]
  calc
    _ ≤ ∑ S : Trees, ∑ _ : JetKernelOneStepCompatibleHistories S.val.toList bv wv, M * F :=
      Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun H _ => hI' S H
    _ = M * ((↑(∑ S : Trees, Fintype.card
        (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) : ℝ≥0∞) * F) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ac_rfl
    _ ≤ M * ((Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ≥0∞) * F) := by
      refine mul_le_mul' le_rfl (mul_le_mul' ?_ (le_refl F))
      exact_mod_cast hcount
    _ = _ := by
      dsimp only [M, F, A]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
