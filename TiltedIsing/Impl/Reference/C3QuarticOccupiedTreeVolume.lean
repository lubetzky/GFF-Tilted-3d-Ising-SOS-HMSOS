-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedTreePair
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarQuarticProduct
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarKineticProduct
import Mathlib.Tactic

/-! # Volume limits of one occupied choice after summing the BBF histories -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed quartic volume limit sums every compatible BBF history
of a fixed ordered slot choice, with the original finite normalization. -/
theorem packet7C3OccupiedQuarticTree_tendsto_of_variation
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/2) {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+4) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i))
    (μ : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (μ L i).variation]
    (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation]
    (hμ : ∀ i, Tendsto (fun L => (μ L i - ν i).variation univ) atTop (𝓝 0)) :
    let P := packet7C3Parameters G
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let slots := e.trans (jetKernelOneStepInputEnum f).symm
    let M := ContinuousLinearMap.mul ℝ ℂ
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let b (i : Fin m) := slots (Fin.castAdd 4 (Fin.castAdd m i))
    let w (i : Fin m) := slots (Fin.castAdd 4 (Fin.natAdd m i))
    let v (i : Fin 4) := slots (Fin.natAdd (m+m) i)
    let p (x : X) (i : JetKernelOneStepInputSlots f) := x i.1 (.inl i.2)
    let C L (x : X) := packet7C3OccupiedProbeMatrix P s L j z
      (fun i => (β (b i).1 (b i).2).1) (fun i => (β (w i).1 (w i).2).1) (p x ∘ b) (p x ∘ w)
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let E L (x : X) (i : Fin 4) := phiGen (shiftGen
      (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β (v i).1 (v i).2) (p x (v i))))
    let U (L : ℝ) [Fact (0 < s*L)] :=
      referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (μ L i))
    let R (L : ℝ) := if h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
      let Q := packet7C3OccupiedQuarticSupport (2*s) L h.2
      (L : ℂ)^6 * ∫ᵛ x, gaussianMarkedTreeCoefficient A id id (E L x) (C L x) Q ∂[M; U L]
      else 0
    Tendsto R atTop (𝓝 (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      (s : ℂ)⁻¹^6 * ∫ᵛ x, limUnder atTop (fun L => packet7C3OccupiedHaarQuartic P s L j z e β H root x)
      ∂[M; referenceUV_coefficientProduct ν])) := by
  intro P A slots M X b w v p C a E U R
  let Rₕ (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (L : ℝ) :=
    if h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
      let Q := packet7C3OccupiedQuarticSupport (2*s) L h.2
      (L : ℂ)^6 * ∫ᵛ x, packet7C3OccupiedSignedRow P s L j z A slots β Q H.1.val H.2.val x ∂[M; U L]
    else 0
  have hEach (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :=
    packet7C3OccupiedRestoredQuartic_tendsto_of_variation G s hs j z hz e β H root hf μ ν hμ
  refine (tendsto_finsetSum Finset.univ (fun H _ => hEach H)).congr' ?_
  have hModes := eventually_minimalMode_mem (2*s) (mul_pos zero_lt_two hs)
    (Or.inl (show ((0,0) : ℤ × ℤ) = (0,0) from rfl))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hModes] with L hL hn
  change (∑ H, Rₕ H L) = R L
  let hT := mul_pos hs hL
  let positivePeriod : Fact (0 < s*L) := ⟨hT⟩
  let Q := packet7C3OccupiedQuarticSupport (2*s) L hn
  have hSide : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L := ⟨hT, hn⟩
  rw [show R L = _ from dite_eq_left hSide]
  simp only [Rₕ, dite_eq_left hSide, ← Finset.mul_sum]
  exact congrArg ((L : ℂ)^6 * ·)
    (packet7C3OccupiedTree_pair_eq_sum P s L j z A slots β Q (μ L)).symm

/-- The signed kinetic limit sums every compatible BBF history of a
fixed ordered slot choice. Each history uses the same four-mode
linear combination before passing to its first-moment pairing. -/
theorem packet7C3OccupiedKineticTree_tendsto_of_positionMoments
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/2) {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+2) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i)) (d : Bool)
    (μ : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (μ L i).variation]
    (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation]
    (hμ : ∀ i, Tendsto (fun L => (μ L i - ν i).variation univ) atTop (𝓝 0))
    (B : Fin (r+1) → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hν : ∀ i, Integrable (fun x => 1 + ‖x‖^2) (ν i).variation)
    (hMoment : ∀ᶠ L in atTop, ∀ i,
      Integrable (fun x => 1 + ‖x‖^2) (μ L i).variation ∧
      (∫ x, (1 + ‖x‖^2) ∂(μ L i).variation) ≤ B i) :
    let P := packet7C3Parameters G
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let slots := e.trans (jetKernelOneStepInputEnum f).symm
    let M := ContinuousLinearMap.mul ℝ ℂ
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let b (i : Fin m) := slots (Fin.castAdd 2 (Fin.castAdd m i))
    let w (i : Fin m) := slots (Fin.castAdd 2 (Fin.natAdd m i))
    let v (i : Fin 2) := slots (Fin.natAdd (m+m) i)
    let p (x : X) (i : JetKernelOneStepInputSlots f) := x i.1 (.inl i.2)
    let C L (x : X) := packet7C3OccupiedProbeMatrix P s L j z
      (fun i => (β (b i).1 (b i).2).1) (fun i => (β (w i).1 (w i).2).1) (p x ∘ b) (p x ∘ w)
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let E L (x : X) (i : Fin 2) := phiGen (shiftGen
      (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β (v i).1 (v i).2) (p x (v i))))
    let U (L : ℝ) [Fact (0 < s*L)] :=
      referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (μ L i))
    let R (L : ℝ) := if hT : 0 < s*L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      let F (n : ℤ × ℤ) := if hn : n ∈ irModes (2*s) L then
        let Q := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
        ∫ᵛ x, gaussianMarkedTreeCoefficient A id id (E L x) (C L x) Q ∂[M; U L]
        else 0
      (-((L : ℂ)^3 / (4 * Real.pi))) * gradCombo d F
      else 0
    Tendsto R atTop (𝓝 (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      (s : ℂ)⁻¹^3 * ∫ᵛ x, limUnder atTop (fun L => packet7C3OccupiedHaarKinetic P s L j z e β H root d x)
      ∂[M; referenceUV_coefficientProduct ν])) := by
  intro P A slots M X b w v p C a E U R
  let Rₕ (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (L : ℝ) :=
    if hT : 0 < s*L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      let F (n : ℤ × ℤ) := if hn : n ∈ irModes (2*s) L then
        let Q := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
        ∫ᵛ x, packet7C3OccupiedSignedRow P s L j z A slots β Q H.1.val H.2.val x ∂[M; U L]
        else 0
      (-((L : ℂ)^3 / (4 * Real.pi))) * gradCombo d F
    else 0
  have hEach (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :=
    packet7C3OccupiedRestoredKinetic_tendsto_of_positionMoments G s hs j z hz e β H root hf d
      μ ν hμ B hB hν hMoment
  refine (tendsto_finsetSum Finset.univ (fun H _ => hEach H)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  change (∑ H, Rₕ H L) = R L
  let hT := mul_pos hs hL
  let positivePeriod : Fact (0 < s*L) := ⟨hT⟩
  let u (n : ℤ × ℤ) (hn : n ∈ irModes (2*s) L) :=
    pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
  let F (n : ℤ × ℤ) := if hn : n ∈ irModes (2*s) L then
    ∫ᵛ x, gaussianMarkedTreeCoefficient A id id (E L x) (C L x) (u n hn) ∂[M; U L]
    else 0
  let Fₕ (n : ℤ × ℤ) (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :=
    if hn : n ∈ irModes (2*s) L then
      ∫ᵛ x, packet7C3OccupiedSignedRow P s L j z A slots β (u n hn) H.1.val H.2.val x ∂[M; U L]
    else 0
  have hSum (n : ℤ × ℤ) : F n = ∑ H, Fₕ n H := by
    by_cases hn : n ∈ irModes (2*s) L
    · simp only [F, Fₕ, dite_eq_left hn]
      exact packet7C3OccupiedTree_pair_eq_sum P s L j z A slots β (u n hn) (μ L)
    · simp only [F, Fₕ, dite_eq_right hn, Finset.sum_const_zero]
  rw [show R L = (-((L : ℂ)^3 / (4 * Real.pi))) * gradCombo d F from dite_eq_left hT]
  simp only [Rₕ, dite_eq_left hT, ← Finset.mul_sum]
  apply congrArg ((-((L : ℂ)^3 / (4 * Real.pi))) * ·)
  change (∑ H, gradCombo d (fun n => Fₕ n H)) = gradCombo d F
  simp only [gradCombo, hSum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end TiltedIsing.Impl.Reference
