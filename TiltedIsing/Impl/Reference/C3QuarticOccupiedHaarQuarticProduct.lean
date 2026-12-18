-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarQuarticLimit
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence

/-! # Restored coefficient products in the occupied quartic limit -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- With the pinned coefficient limits, a fixed four-slot row of
the occupied logarithm converges in its original finite-volume
quartic readout units. Its plane test is the pointwise limit of
the normalized Haar test computed on the coherent chart. -/
theorem packet7C3OccupiedRestoredQuartic_tendsto_of_variation
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 1/2) {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+4) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i))
    (μ : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (μ L i).variation]
    (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation]
    (hμ : ∀ i, Tendsto (fun L => (μ L i - ν i).variation univ) atTop (𝓝 0)) :
    let P := packet7C3Parameters G
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let M := ContinuousLinearMap.mul ℝ ℂ
    let Q L := packet7C3OccupiedHaarQuartic P s L j z e β H root
    let R (L : ℝ) := if h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
      let F := packet7C3OccupiedSignedRow P s L j z A (e.trans (jetKernelOneStepInputEnum f).symm)
        β (packet7C3OccupiedQuarticSupport (2*s) L h.2) H.1.val H.2.val
      (L : ℂ)^6 * ∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient (s*L) (μ L i))]
      else 0
    Tendsto R atTop (𝓝 ((s : ℂ)⁻¹^6 * ∫ᵛ x, limUnder atTop (fun L => Q L x)
      ∂[M; referenceUV_coefficientProduct ν])) := by
  intro P A M Q R
  have hc : 0 < 2*s := mul_pos zero_lt_two hs
  have hModes := eventually_minimalMode_mem (2*s) hc (Or.inl (show ((0,0) : ℤ × ℤ) = (0,0) from rfl))
  obtain ⟨L₀,h₀⟩ := hModes.exists
  obtain ⟨B,_,hB,hLim⟩ := packet7C3OccupiedHaarQuartic_tendsto G s hs j z hz e β H root hf L₀ h₀
  let Q₀ x := limUnder atTop (fun L => Q L x)
  have hQ (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
      Tendsto (fun L => Q L x) atTop (𝓝 (Q₀ x)) := by
    have h := hLim x
    rw [show Q₀ x = _ from h.limUnder_eq]
    exact h
  have hPair : Tendsto (fun L => ∫ᵛ x, Q L x ∂[M; referenceUV_coefficientProduct (μ L)])
      atTop (𝓝 (∫ᵛ x, Q₀ x ∂[M; referenceUV_coefficientProduct ν])) := by
    apply Filter.tendsto_of_seq_tendsto
    intro n hn
    let seqFinite (k : ℕ) (i : Fin (r+1)) : IsFiniteMeasure ((μ ∘ n) k i).variation :=
      inferInstanceAs (IsFiniteMeasure (μ (n k) i).variation)
    exact referencePlanar_historyProduct_pair_tendsto_of_variation (μ ∘ n) ν
      (fun i => (hμ i).comp hn) (Q ∘ n) Q₀
      (hn.eventually (hB.mono fun _ h => h.1)) B
      (hn.eventually (hB.mono fun _ h => h.2)) (fun x => (hQ x).comp hn)
  refine (hPair.const_mul ((s : ℂ)⁻¹^6)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hModes] with L hL hn
  rw [show R L = _ from dite_eq_left ⟨mul_pos hs hL,hn⟩]
  exact (packet7C3OccupiedHaarQuartic_pair_eq_restored P s L hs hL j z e β H root hf hn (μ L)).symm

end TiltedIsing.Impl.Reference
