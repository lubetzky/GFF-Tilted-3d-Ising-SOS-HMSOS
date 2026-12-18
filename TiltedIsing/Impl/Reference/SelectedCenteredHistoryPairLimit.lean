-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredHistoryLimit
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence
import Mathlib.Tactic

/-! # Signed pairing with moving incoming ordinary coefficients -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- An individual occupied history on the actual centered pencil
has a signed limit when the incoming coefficients converge in
variation at their fixed indices. The free Haar area cancels before
passing to the plane. -/
theorem tendsto_nativeCenteredOccupiedHistory_pair_of_variation
    {n m : ℕ} {f : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (H : JetKernelOneStepWickHistories (fun p => (pick (.inl p)).1)
      (fun q => (pick (.inr (.inl q))).1)) (root : Fin (n+1))
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)) :
    ∃ v : ℂ, Tendsto (fun L : ℝ =>
      let T := (packet7InitialRadius D/2)*L
      if hT : 0 < T then
        letI : Fact (0 < T) := ⟨hT⟩
        ∫ᵛ y, nativeCenteredOccupiedHistoryTest D g w L j x τ H.1.val H.2.val pick χ ψ β y
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
            (fun i => referenceUV_restoreCoefficient T (U L i))]
      else 0) atTop (𝓝 v) := by
  classical
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let s := packet7InitialRadius D/2
  let T (L : ℝ) := s*L
  let S := H.1.val
  let A := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let C := (wickSpanningTrees_isTree H.1.property).connected
  let I := {i : Fin (n+1) // i ≠ root}
  let p := renormalizedAnchorParent A C root
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
  let a (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
  let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (a i).1 (.inl (a i).2)
  let fwd (i : I) : Bool := decide ((b i).1 = i.val)
  let P (z : I → ℝ × ℝ) (v : Fin (n+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else 0
  let edge (y : Y) (z : I → ℝ × ℝ) (i : I) :=
    if fwd i then z i + (off y i - P z (p i)) else P z (p i) + (off y i - z i)
  let central (L : ℝ) (y : Y) := {z : I → ℝ × ℝ | ∀ i, ‖edge y z i‖ ≤ T L/2}
  let F (L : ℝ) := nativeCenteredOccupiedHistoryTest D g w L j x τ S H.2.val pick χ ψ β
  let J (L : ℝ) (y : Y) := ∫ z : I → ℝ × ℝ in central L y,
    (T L : ℂ)^2 * F L (fun i l => y i l + P z i) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  have h := nativeCenteredOccupiedHistory_centralIntegral_limit D g w j hz x τ pick χ ψ β H root
  obtain ⟨hJ, ⟨B, hB⟩, Jplane, hlim⟩ : (∀ L, Measurable (J L)) ∧
      (∃ B : ℝ, ∀ᶠ L in atTop, ∀ y, ‖J L y‖ ≤ B) ∧
      ∃ Jplane : Y → ℂ, ∀ y, Tendsto (fun L => J L y) atTop (𝓝 (Jplane y)) := h
  have hpair : Tendsto (fun L => ∫ᵛ y, J L y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct (U L)]) atTop
      (𝓝 (∫ᵛ y, Jplane y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V])) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro seq hseq
    exact referencePlanar_historyProduct_pair_tendsto_of_variation (fun k => U (seq k)) V
      (fun i => (hU i).comp hseq) (J ∘ seq) Jplane
      (Filter.Eventually.of_forall fun k => hJ (seq k)) B (hseq.eventually hB)
      (fun y => (hlim y).comp hseq)
  refine ⟨_, hpair.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
  have hT : 0 < T L := mul_pos (half_pos (packet7Radius_pos D)) hL
  letI : Fact (0 < T L) := ⟨hT⟩
  have hPin := nativeCenteredOccupiedHistory_pair_eq_pinned hEven D g w L hL j x τ hn
    S H.1.property H.2.val pick χ ψ β root (U L)
  have hCentral (y : Y) :=
    nativeCenteredOccupiedHistory_pinnedIntegral_eq_central hEven D g w L hL j x τ pick χ ψ β H root y
  dsimp only
  rw [dite_eq_left hT, hPin]
  exact congrArg (fun K : Y → ℂ => ∫ᵛ y, K y ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_coefficientProduct (U L)]) (funext fun y => (hCentral y).symm)

end TiltedIsing.Impl.Reference.Packet7R1
