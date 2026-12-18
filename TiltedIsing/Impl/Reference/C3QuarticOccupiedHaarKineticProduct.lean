-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarKineticLimit
import TiltedIsing.Impl.Reference.C3QuarticOccupiedProductTransfer
import Mathlib.Tactic

/-! # Restored coefficient products in the occupied kinetic limit -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The four-mode readout of a fixed signed occupied row converges
against the product of the incoming coefficient measures in its
original finite-volume kinetic units. -/
theorem packet7C3OccupiedRestoredKinetic_tendsto_of_positionMoments
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/2) {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+2) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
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
    let Q L := packet7C3OccupiedHaarKinetic P s L j z e β H root d
    let R (L : ℝ) := if hT : 0 < s*L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      let F (n : ℤ × ℤ) := if hn : n ∈ irModes (2*s) L then
        let U := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
        ∫ᵛ x, packet7C3OccupiedSignedRow P s L j z A slots β U H.1.val H.2.val x
          ∂[M; referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (s*L) (μ L i))]
        else 0
      (-((L : ℂ)^3 / (4 * Real.pi))) * gradCombo d F
      else 0
    Tendsto R atTop (𝓝 ((s : ℂ)⁻¹^3 * ∫ᵛ x, limUnder atTop (fun L => Q L x)
      ∂[M; referenceUV_coefficientProduct ν])) := by
  intro P A slots M Q R
  obtain ⟨K,hK,hBound,hLim⟩ := packet7C3OccupiedHaarKinetic_tendsto G s hs j z hz e β H root hf d
  let Q₀ x := limUnder atTop (fun L => Q L x)
  have hQ (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
      Tendsto (fun L => Q L x) atTop (𝓝 (Q₀ x)) := by
    have h := hLim x
    rw [show Q₀ x = _ from h.limUnder_eq]
    exact h
  have hPair : Tendsto (fun L => ∫ᵛ x, Q L x ∂[M; referenceUV_coefficientProduct (μ L)])
      atTop (𝓝 (∫ᵛ x, Q₀ x ∂[M; referenceUV_coefficientProduct ν])) :=
    packet7C3_occupiedProduct_pair_tendsto_of_positionMoments μ ν hμ (fun _ x => ‖x‖)
      (fun _ => continuous_norm.measurable) (fun _ _ => norm_nonneg _) B hB hν hMoment
      Q Q₀ K hK (hBound.mono fun _ h => h.1) (hBound.mono fun _ h => h.2) hQ
  refine (hPair.const_mul ((s : ℂ)⁻¹^3)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let hT := mul_pos hs hL
  let positivePeriod : Fact (0 < s*L) := ⟨hT⟩
  rw [show R L = _ from dite_eq_left hT]
  have hRead := packet7C3OccupiedHaarPair_grad_eq_restored P s L hs hL j z A slots β H root hf d (μ L)
  let q (n : ℤ × ℤ) (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
    if hn : n ∈ irModes (2*s) L then
      let U := pairSet (irEquiv (2*s) L (⟨n,hn⟩, (1 : ℤˣ)))
      packet7C3OccupiedHaarReadout P s L j z A slots β U H.1.val H.2.val root x
    else 0
  have hEq : Q L = fun x => (-( (s*L)^5 / (4 * Real.pi) : ℝ)) •
      gradCombo d (fun n => q n x) := by
    funext x
    dsimp only [Q, packet7C3OccupiedHaarKinetic]
    rw [dite_eq_left hT, Complex.real_smul]
    push_cast
    ring
  rw [hEq]
  exact hRead.symm

end TiltedIsing.Impl.Reference
