-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarKinetic
import TiltedIsing.Impl.Reference.C3QuarticOccupiedIntegralBound
import TiltedIsing.Impl.Reference.C3QuarticOccupiedKineticIntegral
import Mathlib.Tactic

/-! # Plane limit and incoming moment bound for the kinetic Haar test -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The plane limit of a fixed kinetic row retains the signed first
displacement moment of its two surviving slots. The normalized tests
are dominated by one moment of the incoming position vectors. -/
theorem packet7C3OccupiedHaarKinetic_tendsto
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {r m : ℕ} {f : Fin (r+1) → ℕ}
    (e : Fin (m+m+2) ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)))
    (βIn : ∀ i, Fin (f i) → Bool × Bool)
    (H : let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (hf : ∀ i, Even (f i)) (d : Bool) :
    let P := packet7C3Parameters G
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let slots := e.trans (jetKernelOneStepInputEnum f).symm
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd 2 (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd 2 (Fin.natAdd m i)
    let χ i := (βIn (slots (b i)).1 (slots (b i)).2).1
    let ψ i := (βIn (slots (w i)).1 (slots (w i)).2).1
    let retained (i : Fin 2) := slots (Fin.natAdd (m+m) i)
    let β i := βIn (retained i).1 (retained i).2
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let R (L : ℝ) := packet7C3OccupiedHaarKinetic P s L j z e βIn H root d
    ∃ K ≥ 0, (∀ᶠ L in atTop, Measurable (R L) ∧
      ∀ input, ‖R L input‖ ≤ K * (1 + ∑ i, ‖input i‖)) ∧
    ∀ input : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ,
    let v i := input (slots i).1 (.inl (slots i).2)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (A.blackVertex (ib (k i)) = i.val)
    let extend (a : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then a ⟨i, hi⟩ else 0
    let D (a : I → ℝ × ℝ) (i : I) := if fwd i then a i + (offset i - extend a (p i))
      else extend a (p i) + (offset i - a i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let x (a : I → ℝ × ℝ) (i : Fin m) := v (b i) + extend a (A.blackVertex i)
    let y (a : I → ℝ × ℝ) (i : Fin m) := v (w i) + extend a (A.whiteVertex i)
    let C (L : ℝ) a := packet7C3OccupiedProbeMatrix P s L j z χ ψ (x a) (y a)
    let C₀ a : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i l =>
      if χ i = ψ l then -(P.sqrtDisc : ℂ) *
        shellInverseFourierInterpolation
          (packet7C3WardVacuumMultiplier P 2 j z (if χ i then 1 else -1)) (y a l - x a i)
      else 0
    let F (M : Matrix (Fin m) (Fin m) ℂ) :=
      (A.wickSign * (contractionHistorySign H.2.val : ℂ)) *
        contractionCovarianceProduct M H.2.val *
        ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex M u H.2.val).det
    let slow (u : I → ℝ × ℝ) (i : Fin 2) :=
      v (Fin.natAdd (m+m) i) + extend u (A.owner (Fin.natAdd (m+m) i))
    let E₀ u := a⁻¹^2 * (if β 0 = (true, true) ∧ β 1 = (true, false) then
        Complex.I * (crd d (slow u 1 - slow u 0) : ℂ)
      else if β 0 = (true, false) ∧ β 1 = (true, true) then
        -(Complex.I * (crd d (slow u 0 - slow u 1) : ℂ))
      else 0)
    Tendsto (fun L => R L input) atTop (𝓝 (∫ u, F (C₀ u) * E₀ u ∂ν)) := by
  classical
  intro P A slots S J I p k ib iw b w χ ψ retained β a R
  have hc : 0 < 2*s := by positivity
  have h₁ : gradMode₁ d = (0,0) ∨ gradMode₁ d = (-1,0) ∨
      gradMode₁ d = (0,-1) ∨ gradMode₁ d = (-1,-1) := by
    cases d <;> simp [gradMode₁]
  have h₂ : gradMode₂ d = (0,0) ∨ gradMode₂ d = (-1,0) ∨
      gradMode₂ d = (0,-1) ∨ gradMode₂ d = (-1,-1) := by
    cases d <;> simp [gradMode₂]
  have hModes : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 2 ≤ s*L ∧
      ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L ∧ gradMode₁ d ∈ irModes (2*s) L ∧
      gradMode₂ d ∈ irModes (2*s) L ∧ ((-1,-1) : ℤ × ℤ) ∈ irModes (2*s) L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2/s),
      eventually_minimalMode_mem (2*s) hc (Or.inl rfl),
      eventually_minimalMode_mem (2*s) hc h₁, eventually_minimalMode_mem (2*s) hc h₂,
      eventually_minimalMode_mem (2*s) hc (Or.inr (Or.inr (Or.inr rfl)))] with L hL hSide h0 h1 h2 h3
    exact ⟨hL,mul_comm L s ▸ (div_le_iff₀ hs).mp hSide,h0,h1,h2,h3⟩
  obtain ⟨B,hB,hBound⟩ := packet7C3OccupiedRow_integral_norm_le_of_slowFactor
    G s hs j z hz A H root χ ψ
  let rank (k : Fin (r+1)) := J.dist k root
  let i (k : Fin 2) := A.owner (Fin.natAdd (m+m) k)
  let rankSum := (rank (i 1) : ℝ) + (rank (i 0) : ℝ)
  let K := ‖a⁻¹‖^2 * (2 + rankSum * (1 + 2 * Fintype.card I))
  have hRankSum : 0 ≤ rankSum := by dsimp only [rankSum]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨B*K,mul_nonneg hB hK, ?_, ?_⟩
  · filter_upwards [hModes] with L hL
    obtain ⟨hL,hSide,h0,h1,h2,h3⟩ := hL
    refine ⟨packet7C3OccupiedHaarKinetic_measurable P s L j z e βIn H root d, ?_⟩
    intro input
    have hCentral : R L input = _ :=
      packet7C3OccupiedHaarKinetic_eq_central G s hs j z e βIn H root hf d input L hL
    rw [hCentral, mul_assoc]
    let v (k : Fin (m+m+2)) := input (slots k).1 (.inl (slots k).2)
    let W := ∑ i, ‖input i‖
    have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hV (k : Fin (m+m+2)) : ‖v k‖ ≤ W :=
      (norm_le_pi_norm (input (slots k).1) (.inl (slots k).2)).trans
        (Finset.single_le_sum (fun k _ => norm_nonneg (input k)) (Finset.mem_univ (slots k).1))
    refine hBound v L hL hSide _ (K * (1 + W)) (mul_nonneg hK (by linarith)) ?_
    intro u _
    let v' (k : Fin 2) := v (Fin.natAdd (m+m) k)
    let offset (q : I) := v (b (ib (k q))) - v (w (iw (k q)))
    let fwd (q : I) : Bool := decide (A.blackVertex (ib (k q)) = q.val)
    let extend (y : I → ℝ × ℝ) (k : Fin (r+1)) := if hk : k ≠ root then y ⟨k,hk⟩ else 0
    let D (q : I) := if fwd q then u q + (offset q - extend u (p q))
      else extend u (p q) + (offset q - u q)
    let slow (k : Fin 2) := v' k + extend u (i k)
    have hPosition := packet7C3CentralTree_relativePosition_norm_le root rank p
      (renormalizedAnchorParent_decreases J (wickSpanningTrees_isTree H.1.property).connected root)
      offset fwd u (i 1) (i 0) (v' 1) (v' 0)
    have hProbe := packet7C3OccupiedPairProbe_grad_norm_le (2*s) L (s*L)
      (mul_pos hs hL) a (β 0) (β 1) (slow 0) (slow 1) d h0 h1 h2 h3
    have hOffsets : ∑ q : I, ‖offset q‖ ≤ (2 * Fintype.card I) * W := by
      calc
        _ ≤ ∑ _q : I, (W + W) := Finset.sum_le_sum fun q _ =>
          (norm_sub_le _ _).trans (add_le_add (hV _) (hV _))
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    refine hProbe.trans ((mul_le_mul_of_nonneg_left hPosition (sq_nonneg _)).trans ?_)
    change ‖a⁻¹‖^2 * ((‖v' 1‖ + ‖v' 0‖ + rankSum * (1 + ∑ q : I, ‖offset q‖)) *
      ∏ q : I, (1 + ‖D q‖)) ≤ (K * (1 + W)) * ∏ q : I, (1 + ‖D q‖)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
    unfold K
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    calc
      _ ≤ W + W + rankSum * (1 + (2 * Fintype.card I) * W) :=
        add_le_add (add_le_add (hV _) (hV _))
          (mul_le_mul_of_nonneg_left (add_le_add_right hOffsets 1) hRankSum)
      _ ≤ _ := by
        have h := mul_nonneg hRankSum hW
        have h' := mul_nonneg hRankSum (show 0 ≤ (Fintype.card I : ℝ) by positivity)
        nlinarith only [h,h']
  · intro input
    have hLimit := packet7C3OccupiedKineticRow_integral_tendsto G s hs j z hz A H root
      (fun k => input (slots k).1 (.inl (slots k).2)) χ ψ a β d
    refine hLimit.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (packet7C3OccupiedHaarKinetic_eq_central G s hs j z e βIn H root hf d input L hL).symm

end TiltedIsing.Impl.Reference
