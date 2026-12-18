-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLocalLift
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-! # Variation limits of the signed minimizing lift -/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The signed minimizing lift preserves a variation limit on a growing
period. Only the variation convergence of the already pinned input is
required, since the lift is the identity on every fixed box eventually. -/
theorem finiteWindowTreeLift_tendsto_etvDist_of_pinnedLimit
    {f m : ℕ} {I : Type*} {l : Filter I} (o : Slots f m)
    (L : I → ℝ) (hL : ∀ i, 0 < L i) (hLarge : Tendsto L l atTop)
    (U : I → VM f m) [∀ i, IsFiniteMeasure (U i).variation]
    (V : VM f m) [IsFiniteMeasure V.variation]
    (hV : Tendsto (fun i => VectorMeasure.etvDist (U i) V) l (𝓝 0)) :
    Tendsto (fun i =>
      let : Fact (0 < L i) := ⟨hL i⟩
      VectorMeasure.etvDist (treeLift (L i) o (U i)) V) l (𝓝 0) := by
  classical
  let S (b : ℝ) : Set (Pos f m) := {x | ¬ ∀ k, ‖x k‖ ≤ b}
  have hm (b : ℝ) : MeasurableSet (S b) := by
    rw [show S b = (⋂ k : Slots f m, {x : Pos f m | ‖x k‖ ≤ b})ᶜ by
      ext x
      simp only [S, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iInter]]
    exact (MeasurableSet.iInter fun k => measurableSet_le
      (measurable_pi_apply k).norm measurable_const).compl
  have hAnti : Antitone S := fun a b hab _ hx h =>
    hx (fun k => (h k).trans hab)
  have hEmpty : (⋂ b : ℝ, S b) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let a := ∑ k : Slots f m, ‖x k‖
    exact Set.mem_iInter.mp hx a
      (fun k => Finset.single_le_sum (f := fun k => ‖x k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ k))
  have hTail : Tendsto (fun b => V.variation (S b)) atTop (𝓝 0) := by
    have hh := tendsto_measure_iInter_atTop (μ := V.variation)
      (fun b => (hm b).nullMeasurableSet) hAnti
      ⟨0, (measure_lt_top V.variation (S 0)).ne⟩
    change Tendsto (V.variation ∘ S) atTop (𝓝 0)
    simpa only [hEmpty, measure_empty] using hh
  let C : ℝ := 4 * (f + m : ℝ)^2 + 2
  have hC : 0 < C := by dsimp [C]; positivity
  let b (i : I) := L i / (2*C)
  have hb : Tendsto b l atTop := hLarge.atTop_div_const (by positivity)
  let d (i : I) := VectorMeasure.etvDist (U i) V
  let e (i : I) := V.variation (S (b i))
  have hBound : ∀ i,
      let : Fact (0 < L i) := ⟨hL i⟩
      VectorMeasure.etvDist (treeLift (L i) o (U i)) V ≤ 2 * (d i + e i) + d i := by
    intro i hLi
    let : Fact (0 < L i) := hLi
    have hb₀ : 0 ≤ b i := div_nonneg (hL i).le (by positivity)
    have hGap : C * b i < L i := by
      have hEq : C * b i = L i / 2 := by
        dsimp only [b]
        field_simp
      rw [hEq]
      exact half_lt_self (hL i)
    have hU : (U i).variation (S (b i)) ≤ d i + e i := by
      have hh : U i = U i - V + V := by abel
      conv_lhs => rw [hh]
      refine (VectorMeasure.variation_add_le (S (b i))).trans ?_
      rw [Measure.add_apply]
      exact add_le_add (measure_mono (Set.subset_univ _)) le_rfl
    have hBox := finiteWindowTreeLift_etvDist_le_boxTail (L i) o (U i) (b i) hb₀ hGap
    exact (VectorMeasure.etvDist_triangle _ _ _).trans
      (add_le_add (hBox.trans (mul_le_mul' le_rfl hU)) le_rfl)
  have hR : Tendsto (fun i => 2 * (d i + e i) + d i) l (𝓝 0) := by
    have hde := hV.add (hTail.comp hb)
    simpa only [d, e, Function.comp_apply, two_mul, add_zero] using (hde.add hde).add hV
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ => zero_le) hBound

/-- Variation convergence of the projected torus coefficients at each
pin implies variation convergence of the actual signed, pin-averaged
plane lift. The limit uses the same reanchoring and factorial projection
as the finite-window construction. -/
theorem finiteWindowLift_plane_tendsto_etvDist_of_projectedLimits
    {f m : ℕ} {I : Type*} {l : Filter I} (w : I → Window) (r : ℕ)
    (hL : ∀ i, 1 ≤ (w i).L) (hLarge : Tendsto (fun i => (w i).L) l atTop)
    (η : Fin m → Bool) (β : Fin f → Bool × Bool) (o : Slots f m)
    (V : Slots f m → VM f m) [∀ k, IsFiniteMeasure (V k).variation]
    (hV : ∀ k, Tendsto (fun i => VectorMeasure.etvDist (lift (w i) r η β k).torus (V k)) l (𝓝 0)) :
    Tendsto (fun i => VectorMeasure.etvDist (lift (w i) r η β o).plane
      (((f+m : ℕ) : ℂ)⁻¹ • ∑ k, (V k).map (referenceUV_reanchor o))) l (𝓝 0) := by
  classical
  let U (i : I) (k : Slots f m) := (lift (w i) r η β k).torus
  let W (i : I) (k : Slots f m) := treeLift (w i).L k (U i k)
  let T (i : I) := (w i).L
  let a := (((f+m : ℕ) : ℂ)⁻¹)
  let R : Pos f m → Pos f m := referenceUV_reanchor o
  have hU (i : I) (k : Slots f m) : IsFiniteMeasure (U i k).variation := by
    let D (c : Fin m → Bool) (b : Fin f → Bool × Bool) (k : Slots f m) :=
      referenceUV_wrappedCoefficientReanchor (T i) k (ordered (w i) r c b k)
    have hD c b k : IsFiniteMeasure (D c b k).variation := by
      let : IsFiniteMeasure (ordered (w i) r c b k).variation := ordered_finiteVariation (w i) r c b k (hL i)
      exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le (T i) k _)
    exact referenceUV_symmetrizeCoefficient_finiteVariation D hD η β k
  have hW (k : Slots f m) : Tendsto (fun i => VectorMeasure.etvDist (W i k) (V k)) l (𝓝 0) := by
    letI (i : I) : IsFiniteMeasure (U i k).variation := hU i k
    exact finiteWindowTreeLift_tendsto_etvDist_of_pinnedLimit k T (fun i => (w i).pos)
      hLarge (fun i => U i k) (V k) (hV k)
  have hBound (i : I) : VectorMeasure.etvDist (lift (w i) r η β o).plane
      (a • ∑ k, (V k).map R) ≤ ‖a‖ₑ * ∑ k, VectorMeasure.etvDist (W i k) (V k) := by
    have hEq : (lift (w i) r η β o).plane = a • ∑ k, (W i k).map R :=
      finiteWindowLift_plane_eq_lift_wrapped (w i) r (hL i) η β o
    rw [hEq, VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply,
      ← Finset.sum_sub_distrib]
    apply mul_le_mul' le_rfl
    refine (VectorMeasure.variation_finsetSum_le _ _ Set.univ).trans ?_
    rw [Measure.finsetSum_apply]
    refine Finset.sum_le_sum fun k _ => ?_
    have he : (W i k - V k).map R = (W i k).map R - (V k).map R :=
      map_sub (VectorMeasure.mapGm R) _ _
    rw [← he]
    refine (VectorMeasure.variation_map_le (μ := W i k - V k) (φ := R) Set.univ).trans_eq ?_
    rw [Measure.map_apply (referenceUV_reanchor_measurable o) MeasurableSet.univ,
      Set.preimage_univ]
    rfl
  have hSum : Tendsto (fun i => ∑ k, VectorMeasure.etvDist (W i k) (V k)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hW k)
  have hMul : Tendsto (fun i => ‖a‖ₑ * ∑ k, VectorMeasure.etvDist (W i k) (V k)) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hSum
      (a := ‖a‖ₑ) (Or.inr (by simp))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMul (fun _ => zero_le) hBound

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
