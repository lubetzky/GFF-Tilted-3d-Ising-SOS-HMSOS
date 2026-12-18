-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedIntegratedRow
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedLocalProbes
import TiltedIsing.Impl.Reference.C3QuarticOccupiedReadoutContinuity
import Mathlib.Tactic

/-! # Plane limit of the kinetic test on an occupied C.3 row -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- For two surviving slots, the actual signed four-mode test has a plane
limit on the coherent central chart. Both Wick signs are retained and
the linear moment uses the two incoming positions of the same history. -/
theorem packet7C3OccupiedKineticRow_integrable_and_integral_tendsto
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {r m : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+2))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (v : Fin (m+m+2) → ℝ × ℝ) (χ ψ : Fin m → Bool) :
    let P := packet7C3Parameters G
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd 2 (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd 2 (Fin.natAdd m i)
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
    ∀ (a : ℂ) (β : Fin 2 → Bool × Bool) (d : Bool),
      let slow (u : I → ℝ × ℝ) (i : Fin 2) :=
        v (Fin.natAdd (m+m) i) + extend u (A.owner (Fin.natAdd (m+m) i))
      let E (L : ℝ) u := (((s*L : ℝ) : ℂ) / (4 * Real.pi)) * gradCombo d
        (packet7C3OccupiedPairProbe (2*s) L (s*L) a (β 0) (β 1) (slow u 0) (slow u 1))
      let E₀ u := a⁻¹^2 * (if β 0 = (true, true) ∧ β 1 = (true, false) then
          Complex.I * (crd d (slow u 1 - slow u 0) : ℂ)
        else if β 0 = (true, false) ∧ β 1 = (true, true) then
          -(Complex.I * (crd d (slow u 0 - slow u 1) : ℂ))
        else 0)
      Integrable (fun u => F (C₀ u) * E₀ u) ν ∧
      Tendsto (fun L => ∫ u in Q L, F (C L u) * E L u ∂ν)
        atTop (𝓝 (∫ u, F (C₀ u) * E₀ u ∂ν)) := by
  classical
  intro P S J I p k ib iw b w offset fwd extend D Q ν x y C C₀ F a β d slow E E₀
  have hc : 0 < 2*s := by positivity
  have h₁ : gradMode₁ d = (0,0) ∨ gradMode₁ d = (-1,0) ∨
      gradMode₁ d = (0,-1) ∨ gradMode₁ d = (-1,-1) := by
    cases d <;> simp [gradMode₁]
  have h₂ : gradMode₂ d = (0,0) ∨ gradMode₂ d = (-1,0) ∨
      gradMode₂ d = (0,-1) ∨ gradMode₂ d = (-1,-1) := by
    cases d <;> simp [gradMode₂]
  have hModes : ∀ᶠ L : ℝ in atTop, 0 < L ∧
      ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L ∧ gradMode₁ d ∈ irModes (2*s) L ∧
      gradMode₂ d ∈ irModes (2*s) L ∧ ((-1,-1) : ℤ × ℤ) ∈ irModes (2*s) L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_minimalMode_mem (2*s) hc (Or.inl rfl),
      eventually_minimalMode_mem (2*s) hc h₁, eventually_minimalMode_mem (2*s) hc h₂,
      eventually_minimalMode_mem (2*s) hc (Or.inr (Or.inr (Or.inr rfl)))] with L hL h0 h1 h2 h3
    exact ⟨hL,h0,h1,h2,h3⟩
  let i (k : Fin 2) := A.owner (Fin.natAdd (m+m) k)
  let v' (k : Fin 2) := v (Fin.natAdd (m+m) k)
  let rank (k : Fin (r+1)) := J.dist k root
  let K := ‖v' 1‖ + ‖v' 0‖ + ((rank (i 1) : ℝ) + (rank (i 0) : ℝ)) *
    (1 + ∑ j : I, ‖offset j‖)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hJ : J.Connected := (wickSpanningTrees_isTree H.1.property).connected
  refine packet7C3OccupiedRow_integrable_and_integral_tendsto_of_slowFactor G s hs j z hz A H root v χ ψ
    E E₀ (‖a⁻¹‖^2 * K) (mul_nonneg (sq_nonneg _) hK) ?_ ?_ ?_
  · have hTranslate (u : Fin (r+1)) : Continuous (fun y : I → ℝ × ℝ => extend y u) :=
      packet7C3_pinnedTreePosition_continuous root u
    have hPositions₁ : Continuous (fun u : I → ℝ × ℝ => fun k => x u k) :=
      continuous_pi fun k => continuous_const.add (hTranslate _)
    have hPositions₂ : Continuous (fun u : I → ℝ × ℝ => fun k => y u k) :=
      continuous_pi fun k => continuous_const.add (hTranslate _)
    have hSlow (k : Fin 2) : Continuous (fun u => slow u k) :=
      continuous_const.add (hTranslate _)
    filter_upwards [hModes] with L hL
    obtain ⟨hL,h0,h1,h2,h3⟩ := hL
    have hFast : Continuous (fun u => F (C L u)) :=
      packet7C3OccupiedFastFactors_continuous P s L j z A S H.1.property H.2.val χ ψ
        x y hPositions₁ hPositions₂
    have hPhase : Continuous (gradPhaseC d (s*L)) := by
      have h (n : ℤ × ℤ) : Continuous (phaseExp (adaptedMode (s*L) n)) :=
        continuous_phaseExp.comp (continuous_const.prodMk continuous_id)
      unfold gradPhaseC gradCombo
      exact (((h _).sub (h _)).add (h _)).sub (h _) |>.const_mul _
    have hEq (u : I → ℝ × ℝ) := packet7C3OccupiedPairProbe_grad_eq (2*s) L (s*L)
      (mul_pos hs hL) a (β 0) (β 1) (slow u 0) (slow u 1) d h0 h1 h2 h3
    have hE : Continuous (E L) := by
      simp_rw [E, hEq]
      split_ifs
      · exact ((hPhase.comp ((hSlow 1).sub (hSlow 0))).const_mul _)
      · exact ((hPhase.comp ((hSlow 0).sub (hSlow 1))).neg.const_mul _)
      · exact continuous_const
    exact (hFast.mul hE).measurable
  · filter_upwards [hModes] with L hL u
    obtain ⟨hL,h0,h1,h2,h3⟩ := hL
    have hProbe := packet7C3OccupiedPairProbe_grad_norm_le (2*s) L (s*L) (mul_pos hs hL)
      a (β 0) (β 1) (slow u 0) (slow u 1) d h0 h1 h2 h3
    have hPosition : ‖slow u 1 - slow u 0‖ ≤ K * ∏ k : I, (1 + ‖D u k‖) :=
      packet7C3CentralTree_relativePosition_norm_le root rank p
        (renormalizedAnchorParent_decreases J hJ root) offset fwd u (i 1) (i 0) (v' 1) (v' 0)
    exact hProbe.trans ((mul_le_mul_of_nonneg_left hPosition (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  · intro u
    exact packet7C3OccupiedPairProbe_grad_tendsto (2*s) s hc hs a (β 0) (β 1) (slow u 0) (slow u 1) d

/-- The integral convergence of the dominated signed rows. -/
theorem packet7C3OccupiedKineticRow_integral_tendsto
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {r m : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+2))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (v : Fin (m+m+2) → ℝ × ℝ) (χ ψ : Fin m → Bool) :
    let P := packet7C3Parameters G
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd 2 (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd 2 (Fin.natAdd m i)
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
    ∀ (a : ℂ) (β : Fin 2 → Bool × Bool) (d : Bool),
      let slow (u : I → ℝ × ℝ) (i : Fin 2) :=
        v (Fin.natAdd (m+m) i) + extend u (A.owner (Fin.natAdd (m+m) i))
      let E (L : ℝ) u := (((s*L : ℝ) : ℂ) / (4 * Real.pi)) * gradCombo d
        (packet7C3OccupiedPairProbe (2*s) L (s*L) a (β 0) (β 1) (slow u 0) (slow u 1))
      let E₀ u := a⁻¹^2 * (if β 0 = (true, true) ∧ β 1 = (true, false) then
          Complex.I * (crd d (slow u 1 - slow u 0) : ℂ)
        else if β 0 = (true, false) ∧ β 1 = (true, true) then
          -(Complex.I * (crd d (slow u 0 - slow u 1) : ℂ))
        else 0)
      Tendsto (fun L => ∫ u in Q L, F (C L u) * E L u ∂ν)
        atTop (𝓝 (∫ u, F (C₀ u) * E₀ u ∂ν)) := by
  intro P S J I p k ib iw b w offset fwd extend D Q ν x y C C₀ F a β d slow E E₀
  exact (packet7C3OccupiedKineticRow_integrable_and_integral_tendsto
    G s hs j z hz A H root v χ ψ a β d).2

end TiltedIsing.Impl.Reference
