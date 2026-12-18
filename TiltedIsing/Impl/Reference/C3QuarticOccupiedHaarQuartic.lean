-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarReadout
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedQuarticIntegral
import Mathlib.Tactic

/-! # Volume limit of a restored occupied quartic row -/

public section

open MeasureTheory Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The local quartic support of the two chiralities at the lowest
antiperiodic mode. -/
@[expose] noncomputable def packet7C3OccupiedQuarticSupport (c L : ℝ)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes c L) : Finset (Fin (2*irDim c L)) :=
  quadSet (irEquiv c L (⟨(0,0),h⟩,1)) (irEquiv c L (⟨(0,0),h⟩,-1))

private theorem occupiedQuarticSupport_neutral (c L T : ℝ)
    (h : ((0,0) : ℤ × ℤ) ∈ irModes c L) (y : ℝ × ℝ) :
    (∏ k ∈ packet7C3OccupiedQuarticSupport c L h, packet7C3SlowTranslationWeight c L T y k) = 1 := by
  apply packet7C3SlowTranslationWeight_quadSet
  intro he
  have hSign : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c L).injective he)
  norm_num at hSign

/-- The signed quartic row after dividing out the four Fourier areas
from its retained probes. The other position variables remain in the
same coefficient product. -/
@[expose] noncomputable def packet7C3OccupiedHaarQuartic
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (e : Fin (m+m+4) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  if h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L then
    letI _positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    ((s*L : ℝ) : ℂ)^8 * packet7C3OccupiedHaarReadout P s L j z A
      (e.trans (jetKernelOneStepInputEnum f).symm) β
      (packet7C3OccupiedQuarticSupport (2*s) L h.2) H.1.val H.2.val root x
  else 0

/-- The normalized Haar quartic is a measurable test of all incoming
positions. -/
theorem packet7C3OccupiedHaarQuartic_measurable
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (e : Fin (m+m+4) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) :
    Measurable (packet7C3OccupiedHaarQuartic P s L j z e β H root) := by
  by_cases h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L
  · let positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let U := packet7C3OccupiedQuarticSupport (2*s) L h.2
    let Q := packet7C3OccupiedHaarReadout P s L j z A
      (e.trans (jetKernelOneStepInputEnum f).symm) β U H.1.val H.2.val root
    have hEq : packet7C3OccupiedHaarQuartic P s L j z e β H root =
        fun x => ((s*L : ℝ) : ℂ)^8 * Q x := by
      funext x
      exact dite_eq_left h
    rw [hEq]
    exact (packet7C3OccupiedHaarReadout_measurable P s L j z A _ β U H.1.val
      H.1.property H.2.val root).const_mul _
  · have hEq : packet7C3OccupiedHaarQuartic P s L j z e β H root = fun _ => 0 := by
      funext x
      exact dite_eq_right h
    rw [hEq]
    exact measurable_const

/-- Finite-period identity between the normalized Haar test and the
actual signed row of the restored coefficient product, in the original
quartic readout units. -/
theorem packet7C3OccupiedHaarQuartic_pair_eq_restored
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (j : ℕ) (z : ℂ)
    (e : Fin (m+m+4) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i)) (h : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L)
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation] :
    let T := s*L
    letI _positivePeriod : Fact (0 < T) := ⟨mul_pos hs hL⟩
    let M := ContinuousLinearMap.mul ℝ ℂ
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let F := packet7C3OccupiedSignedRow P s L j z A (e.trans (jetKernelOneStepInputEnum f).symm)
      β (packet7C3OccupiedQuarticSupport (2*s) L h) H.1.val H.2.val
    (L : ℂ)^6 * (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (μ i))]) =
    (s : ℂ)⁻¹^6 * (∫ᵛ x, packet7C3OccupiedHaarQuartic P s L j z e β H root x
      ∂[M; referenceUV_coefficientProduct μ]) := by
  intro T M A F
  have hT : 0 < s*L := mul_pos hs hL
  letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
  let I := packet7C3OccupiedHaarReadout P s L j z A (e.trans (jetKernelOneStepInputEnum f).symm)
    β (packet7C3OccupiedQuarticSupport (2*s) L h) H.1.val H.2.val root
  have hPin : (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (μ i))]) =
    (T : ℂ)^2 * ∫ᵛ x, I x ∂[M; referenceUV_coefficientProduct μ] :=
    packet7C3OccupiedHaarReadout_pair_eq_restored P s L hs hL j z A _ β
      _ _ H.1.property _ root hf μ (occupiedQuarticSupport_neutral (2*s) L T h)
  have hRead : packet7C3OccupiedHaarQuartic P s L j z e β H root = fun x => T^8 • I x := by
    funext x
    rw [packet7C3OccupiedHaarQuartic, dif_pos ⟨hT,h⟩, Complex.real_smul, Complex.ofReal_pow]
  rw [hPin, hRead, VectorMeasure.integral_fun_smul, Complex.real_smul, Complex.ofReal_pow]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [T, Complex.ofReal_mul, mul_pow]
  field_simp

end TiltedIsing.Impl.Reference
