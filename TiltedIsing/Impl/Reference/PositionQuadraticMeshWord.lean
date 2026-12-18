-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshHigherJet
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Integrated bounds for the diagonal quadratic mesh -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

/-- The whole diagonal mesh of a restored position word is the signed
pairing with its pinned mesh test, multiplied by the Haar area. -/
theorem nativePositionQuadraticMeshRead_pairedWord_eq_pinned
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    let K := nativePositionQuadraticMeshRead c L w axis
    let G (x : Quad) := nativeOrdinaryLabelledRetainedRead c L T a K β
      (fun i => (dirs i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
    μ.Integrable G ∧ K (nativeSuccessorPairedJetWord c L T a β dirs μ) =
      (T : ℂ)^2 * (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  intro K G
  let B := ContinuousLinearMap.mul ℝ ℂ
  let X := nativeSuccessorPairedJetWord c L T a β dirs μ
  let d : Fin 2 → List (ℝ × ℝ) := fun i => (dirs i).map ![(1,0),(0,1)]
  let F (n : ℤ × ℤ) (x : Quad) :=
    nativeOrdinaryLabelledRetainedRead c L T a (nativeSourceProbe c L n w w) β d (x ∘ Sum.inl)
  have hP (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      μ.Integrable (F n) ∧ nativeSourceProbe c L n w w X = (T : ℂ)^2 * ∫ᵛ x, F n x ∂[B; μ] :=
    nativeSquareSourceProbe_pairedWord_eq_pinned c L T a n (hMode n hn) w β dirs μ
  have h00 := hP (0,0) (by simp)
  have h01 := hP (0,-1) (by simp)
  have h10 := hP (-1,0) (by simp)
  have h11 := hP (-1,-1) (by simp)
  change μ.Integrable G ∧ K X = _
  rcases axis with _ | i
  · let f := (F (0,0) + F (-1,0) + F (0,-1) + F (-1,-1))
    have hf : μ.Integrable f := ((h00.1.add h10.1).add h01.1).add h11.1
    have hG : G = (1/4 : ℂ) • f := by
      funext x
      simp [G, K, nativePositionQuadraticMeshRead, f, F, nativeOrdinaryLabelledRetainedRead, d]
      ring
    refine ⟨hG ▸ hf.const_mul _, ?_⟩
    rw [hG]
    simp only [Pi.smul_apply, smul_eq_mul, referenceUV_pair_const_mul μ _ hf]
    unfold f
    rw [VectorMeasure.integral_add (B := B) ((h00.1.add h10.1).add h01.1) h11.1,
      VectorMeasure.integral_add (B := B) (h00.1.add h10.1) h01.1,
      VectorMeasure.integral_add (B := B) h00.1 h10.1]
    simp only [K, nativePositionQuadraticMeshRead, LinearMap.smul_apply, LinearMap.add_apply,
      smul_eq_mul, h00.2, h01.2, h10.2, h11.2]
    ring
  · let n := if i = 0 then (-1,0) else (0,-1)
    let m := if i = 0 then (0,-1) else (-1,0)
    have hN := hP n (by by_cases hi : i = 0 <;> simp [n, hi])
    have hM := hP m (by by_cases hi : i = 0 <;> simp [m, hi])
    let f := F (0,0) - F n + F m - F (-1,-1)
    have hf : μ.Integrable f := ((h00.1.sub hN.1).add hM.1).sub h11.1
    have hG : G = ((L : ℂ) / (4 * Real.pi)) • f := by
      funext x
      by_cases hi : i = 0 <;>
        simp [G, K, nativePositionQuadraticMeshRead, f, F, nativeOrdinaryLabelledRetainedRead,
          d, n, m, hi]
    refine ⟨hG ▸ hf.const_mul _, ?_⟩
    rw [hG]
    simp only [Pi.smul_apply, smul_eq_mul, referenceUV_pair_const_mul μ _ hf]
    unfold f
    rw [VectorMeasure.integral_sub (B := B) ((h00.1.sub hN.1).add hM.1) h11.1,
      VectorMeasure.integral_add (B := B) (h00.1.sub hN.1) hM.1,
      VectorMeasure.integral_sub (B := B) h00.1 hN.1]
    have hX : K X = ((L : ℂ) / (4 * Real.pi)) *
        (nativeSourceProbe c L (0,0) w w X - nativeSourceProbe c L n w w X +
          nativeSourceProbe c L m w w X - nativeSourceProbe c L (-1,-1) w w X) := by
      by_cases hi : i = 0 <;>
        simp [K, nativePositionQuadraticMeshRead, n, m, hi]
    rw [hX, h00.2, hN.2, hM.2, h11.2]
    ring

/-- The integrated quadratic mesh retains the positive derivative
order of the row, apart from the one power used by a slope difference. -/
theorem nativePositionQuadraticMeshRead_pairedWord_enorm_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (w : ℤˣ) (axis : Option (Fin 2)) (β : Fin 2 → Bool × Bool)
    (dirs : Fin 2 → List (Fin 2)) (hOrder : 0 < ordinaryJetOrder dirs)
    (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖nativePositionQuadraticMeshRead c L w axis
        (nativeSuccessorPairedJetWord c L T a β dirs μ)‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc * (if axis.isSome then (Real.pi/T)^(ordinaryJetOrder dirs - 1)
        else s * (Real.pi/T)^(ordinaryJetOrder dirs))) * μ.variation Set.univ := by
  intro c s T Q a
  let K := nativePositionQuadraticMeshRead c L w axis
  let G (x : Quad) := nativeOrdinaryLabelledRetainedRead c L T a K β
    (fun i => (dirs i).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
  let C := Q.sqrtDisc * (if axis.isSome then (Real.pi/T)^(ordinaryJetOrder dirs - 1)
    else s * (Real.pi/T)^(ordinaryJetOrder dirs))
  obtain ⟨hG, hWord⟩ := nativePositionQuadraticMeshRead_pairedWord_eq_pinned c L T a w axis hMode β dirs μ
  change ‖K (nativeSuccessorPairedJetWord c L T a β dirs μ)‖ₑ ≤ _
  rw [hWord, ← referenceUV_pair_const_mul μ G hG]
  have hBound (x : Quad) : ‖(T : ℂ)^2 * G x‖ₑ ≤ ENNReal.ofReal C := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (nativePositionQuadraticMeshRead_pairJet_area_norm_le
      D hL hMode w axis β dirs hOrder (x ∘ Sum.inl))
  simpa only [ContinuousLinearMap.opENorm_mul, one_mul, mul_one, C] using
    (VectorMeasure.enorm_integral_le_of_enorm_le_const
      (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun x => (T : ℂ)^2 * G x)
      (ae_of_all _ hBound))

end TiltedIsing.Impl.Reference.Packet7R1
