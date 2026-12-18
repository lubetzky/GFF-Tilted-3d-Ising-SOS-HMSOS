-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedIntegratedRow
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedLocalProbes
import TiltedIsing.Impl.Reference.C3QuarticOccupiedReadoutContinuity
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import Mathlib.Tactic

/-! # Plane limit of the quartic test on an occupied C.3 row -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The sign of the retained quartic allocation stays fixed and its four
Fourier phases converge to one on the same central chart as the fast row.
A reference carrier fixes the exterior sign, which is independent of
carrier by `packet7C3QuarticLabelSign_eq`. -/
theorem packet7C3OccupiedQuarticRow_integral_tendsto
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {r m : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+4))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (v : Fin (m+m+4) → ℝ × ℝ) (χ ψ : Fin m → Bool) :
    let P := packet7C3Parameters G
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd 4 (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd 4 (Fin.natAdd m i)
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
    ∀ (a : ℂ) (β : Fin 4 → Bool × Bool) (L₀ : ℝ)
      (h₀ : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L₀),
      let slow (u : I → ℝ × ℝ) (i : Fin 4 ⊕ Fin 0) := i.elim
        (fun k => v (Fin.natAdd (m+m) k) + extend u (A.owner (Fin.natAdd (m+m) k))) Fin.elim0
      let E (L : ℝ) u := if h : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L then
        let iPlus := irEquiv (2*s) L (⟨(0,0),h⟩,1)
        let iMinus := irEquiv (2*s) L (⟨(0,0),h⟩,-1)
        let probe k := phiGen (shiftGen
          (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β k) (slow u (.inl k))))
        (((s*L : ℝ) : ℂ)^2)^4 * (monomialBasis _).coord (quadSet iPlus iMinus)
          (ExteriorAlgebra.ιMulti ℂ 4 probe)
        else 0
      let E₀ := a⁻¹^4 * packet7C3QuarticLabelSign (2*s) L₀ (0,0) h₀ β
      Tendsto (fun L => ∫ u in Q L, F (C L u) * E L u ∂ν)
        atTop (𝓝 (∫ u, F (C₀ u) * E₀ ∂ν)) := by
  classical
  intro P S J I p k ib iw b w offset fwd extend D Q ν x y C C₀ F a β L₀ h₀ slow E E₀
  have hc : 0 < 2*s := by positivity
  have hModes : ∀ᶠ L : ℝ in atTop, 0 < L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L :=
    (eventually_gt_atTop (0 : ℝ)).and (eventually_minimalMode_mem (2*s) hc (Or.inl rfl))
  let phase (L : ℝ) u := packet7C3QuarticFourierPhase (s*L) (0,0) (fun k => (β k).2) (slow u)
  have hEq (L : ℝ) (hL : 0 < L) (h : ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L)
      (u : I → ℝ × ℝ) : E L u = E₀ * phase L u := by
    rw [show E L u = _ from dif_pos h,
      packet7C3OccupiedSlowWedge_quadSet (2*s) L (s*L) (mul_pos hs hL) a (0,0) h β (slow u),
      packet7C3QuarticLabelSign_eq (2*s) L (2*s) L₀ (0,0) (0,0) h h₀ β, ← mul_assoc]
  refine packet7C3OccupiedRow_integral_tendsto_of_slowFactor G s hs j z hz A H root v χ ψ
    E (fun _ => E₀) ‖E₀‖ (norm_nonneg _) ?_ ?_ ?_
  · have hTranslate (u : Fin (r+1)) : Continuous (fun y : I → ℝ × ℝ => extend y u) :=
      packet7C3_pinnedTreePosition_continuous root u
    have hPositions₁ : Continuous (fun u : I → ℝ × ℝ => fun k => x u k) :=
      continuous_pi fun k => continuous_const.add (hTranslate _)
    have hPositions₂ : Continuous (fun u : I → ℝ × ℝ => fun k => y u k) :=
      continuous_pi fun k => continuous_const.add (hTranslate _)
    have hSlow (k : Fin 4) : Continuous (fun u => slow u (.inl k)) :=
      continuous_const.add (hTranslate _)
    filter_upwards [hModes] with L hL
    have hFast : Continuous (fun u => F (C L u)) :=
      packet7C3OccupiedFastFactors_continuous P s L j z A S H.1.property H.2.val χ ψ
        x y hPositions₁ hPositions₂
    have hPhase : Continuous (phase L) := by
      unfold phase packet7C3QuarticFourierPhase
      apply continuous_finsetProd
      intro k _
      have hRaw : Continuous (fun x => Complex.exp (referenceDensityTorusRawFourierPhase (s*L) (0,0) x)) := by
        unfold referenceDensityTorusRawFourierPhase
        fun_prop
      by_cases hk : (β k).2
      · simp only [ite_eq_left hk]
        exact hRaw.comp (hSlow k)
      · simp only [ite_eq_right hk]
        exact hRaw.comp (hSlow k).neg
    have hE : Continuous (E L) := by
      rw [show E L = fun u => E₀ * phase L u from funext (hEq L hL.1 hL.2)]
      exact hPhase.const_mul _
    exact (hFast.mul hE).measurable
  · filter_upwards [hModes] with L hL u
    rw [hEq L hL.1 hL.2 u, norm_mul, show ‖phase L u‖ = 1 from
      packet7C3OccupiedQuarticPhase_norm _ _ _ _, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (Finset.one_le_prod₀ fun _ _ =>
      le_add_of_nonneg_right (norm_nonneg _))
  · intro u
    have hT : Tendsto (fun L : ℝ => s*L) atTop atTop := by
      apply tendsto_atTop.mpr
      intro R
      filter_upwards [eventually_ge_atTop (R/s)] with L hL
      exact mul_comm L s ▸ (div_le_iff₀ hs).mp hL
    have hPhase := (packet7C3OccupiedQuarticPhase_tendsto (0,0) (fun k => (β k).2) (slow u)).comp hT
    have hLimit : Tendsto (fun L => E₀ * phase L u) atTop (𝓝 E₀) := by
      simpa only [mul_one, Function.comp_apply, phase] using hPhase.const_mul E₀
    refine hLimit.congr' ?_
    filter_upwards [hModes] with L hL
    exact (hEq L hL.1 hL.2 u).symm

end TiltedIsing.Impl.Reference
