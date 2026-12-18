-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneDifferentiatedSlopeBound
public import TiltedIsing.Impl.Reference.PlaneDifferentiatedLeaf
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic

/-! # The first derivative of the differentiated quadratic label series -/

public section

open Filter MeasureTheory
open scoped Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The local Taylor terms of the positive-order quadratic labels are summable
and give the derivative of their signed symbol series at zero momentum. -/
theorem hasDerivAt_planeDifferentiatedLabel_sum
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (col : I → Fin 2 → Bool × Bool) (dirs : I → Fin 2 → List (Fin 2))
    (U : I → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (horder : ∀ l, 0 < ordinaryJetOrder (dirs l))
    (β : Fin 2 → Fin 4) (u : Fin 2 → ℝ × ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ i, momentumNorm (D.A (u i)) ≤ R)
    (hsize : PlaneLabelSizeData D (fun _ : I => 2) dirs U R) :
    let F (t : ℝ) (l : I) := planeLabelTerm D (fun _ : I => 2) col dirs U 2 l β
      (fun i => t • u i)
    let L := fun l => planeLabelLoc D (fun _ : I => 2) col dirs U 2 l β u
    Summable L ∧ HasDerivAt (fun t => ∑' l, F t l) (∑' l, L l) 0 := by
  classical
  intro F L
  let B (l : I) := (2 : ℝ) *
    ((planeSlotConst D * R) ^ ordinaryJetOrder (dirs l) * (U l).variation.real Set.univ)
  have hB : Summable B := by
    simpa [B, ordinaryJetOrder] using (hsize.2 2).mul_left (2 : ℝ)
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| ≤ 1 := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Metric.ball (0 : ℝ) 1 :=
      Metric.ball_mem_nhds 0 zero_lt_one
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun t ht => by
      simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le
  let G (t : ℝ) (l : I) := t⁻¹ • (F t l - F 0 l)
  have hG (l : I) : Tendsto (fun t : ℝ => G t l) (𝓝[≠] 0) (𝓝 (L l)) := by
    have hd := hasDerivAt_planeLabelTerm_of_positiveOrder D col dirs U l (horder l) β u
    simpa only [G, F, L, zero_add] using hd.tendsto_slope_zero
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ l, ‖G t l‖ ≤ B l := by
    refine hnear.mono fun t ht l => ?_
    simpa [G, F, B, slope_def_module] using
      norm_planeLabelTerm_slope_le_of_positiveOrder D (fun _ : I => 2) col dirs U l
        (horder l) 2 β u hR hu t ht
  refine ⟨(hB.of_norm_bounded fun l => le_of_tendsto (hG l).norm
    (hbound.mono fun _ h => h l)), ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_tsum_of_dominated_convergence hB hG hbound).congr' ?_
  filter_upwards [hbound, self_mem_nhdsWithin] with t htB ht
  have ht₀ : t ≠ 0 := ht
  have hGsum : Summable (G t) := hB.of_norm_bounded htB
  have hFsum : Summable (fun l => F t l - F 0 l) := by
    apply (hGsum.const_smul t).congr
    intro l
    simp [G, ht₀]
  have hzero (l : I) : F 0 l = 0 := by
    have hh := norm_planeLabelTerm_le D (fun _ : I => 2) col dirs U 2 l β
      (fun _ => 0) (R := 0) le_rfl (fun _ => by simp [momentumNorm])
    have hn : (∑ x, (dirs l x).length) ≠ 0 := (horder l).ne'
    simp only [ite_true, mul_zero, zero_pow hn, zero_mul, norm_le_zero_iff] at hh
    simpa only [F, zero_smul] using hh
  simp only [G, zero_add, hzero, sub_zero, tsum_zero] at hFsum ⊢
  exact hFsum.tsum_const_smul _

end TiltedIsing.Impl.Reference.Packet7R1
