-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowOrderedMajorant
public import TiltedIsing.Impl.RG.FiniteWindowLiftProofs
public import TiltedIsing.Impl.RG.ReferencePlanarCoefficientTransfer
import Mathlib.Tactic

/-! # Variation control through the finite-window lift

The minimizing-image lift is a probability-weighted signed pushforward. Its total variation is
bounded by that of its input, and the normalized anchor and permutation projections preserve a
uniform coefficient bound (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private noncomputable def packet9_liftWeight {f q : ℕ} (L : ℝ) (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) (x : Pos f q) : ℂ :=
  if a ∈ best L o x then referenceUV_liftSign a / ((best L o x).card : ℂ) else 0

private theorem packet9_liftWeight_enorm {f q : ℕ} (L : ℝ) (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) (x : Pos f q) :
    ‖packet9_liftWeight L o a x‖ₑ =
      if a ∈ best L o x then ((best L o x).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases ha : a ∈ best L o x
  · have hsign : ‖referenceUV_liftSign a‖₊ = 1 := by
      apply NNReal.coe_inj.mp
      have h := congrArg ENNReal.toReal (referenceUV_liftSign_enorm a)
      simpa using h
    have hcard : (best L o x).card ≠ 0 := by
      exact Nat.ne_of_gt (Finset.card_pos.mpr (best_nonempty L o x))
    have hcardNN : ((best L o x).card : ℝ≥0) ≠ 0 := by exact_mod_cast hcard
    simp only [packet9_liftWeight, if_pos ha, enorm_eq_nnnorm, nnnorm_div,
      hsign, Complex.nnnorm_natCast]
    rw [one_div, ENNReal.coe_inv hcardNN]
    simp
  · simp [packet9_liftWeight, ha]

private theorem packet9_liftWeight_measurable {f q : ℕ} (L : ℝ) (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) :
    Measurable (packet9_liftWeight L o a) := by
  classical
  have hc : Measurable (fun x : Pos f q => ((best L o x).card : ℂ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℂ))).comp (measurable_card_best L o)
  exact Measurable.ite (measurableSet_mem_best L o a)
    (measurable_const.div hc) measurable_const

private theorem treeLift_variation_univ_le {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (o : Slots f q) (μ : VectorMeasure (Pos f q) ℂ)
    [IsFiniteMeasure μ.variation] :
    (treeLift L o μ).variation Set.univ ≤ μ.variation Set.univ := by
  classical
  let wt := packet9_liftWeight L o
  let term (a : Slots f q → ℤ × ℤ) :=
    (μ.withDensity (wt a) (ContinuousLinearMap.mul ℝ ℂ)).map (moved L a)
  have hmove (a : Slots f q → ℤ × ℤ) : Measurable (moved L a) := by
    apply Measurable.of_eval
    intro i
    simp only [moved]
    exact (measurable_pi_apply i).add measurable_const
  have hwtInt (a : Slots f q → ℤ × ℤ) : μ.Integrable (wt a) := by
    exact best_density_integrable_of_finiteVariation L o a μ
  have htrans : (μ.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation = μ.variation :=
    VectorMeasure.variation_transpose_eq _ _ (by intro z c; simp [nnnorm_mul])
  have hterm (a : Slots f q → ℤ × ℤ) :
      (term a).variation Set.univ ≤ ∫⁻ x, ‖wt a x‖ₑ ∂μ.variation := by
    have hwith := VectorMeasure.variation_WithDensity_le
      (μ := μ) (f := wt a) (B := ContinuousLinearMap.mul ℝ ℂ)
    calc
      (term a).variation Set.univ ≤
          ((μ.withDensity (wt a) (ContinuousLinearMap.mul ℝ ℂ)).variation.map
            (moved L a)) Set.univ := VectorMeasure.variation_map_le Set.univ
      _ = (μ.withDensity (wt a) (ContinuousLinearMap.mul ℝ ℂ)).variation Set.univ := by
        rw [Measure.map_apply (hmove a) MeasurableSet.univ]
        simp
      _ ≤ ((μ.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation.withDensity
          (fun x => ‖wt a x‖ₑ)) Set.univ := hwith Set.univ
      _ = ∫⁻ x, ‖wt a x‖ₑ ∂(μ.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation := by
        rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = ∫⁻ x, ‖wt a x‖ₑ ∂μ.variation := by rw [htrans]
  have hweightSum (x : Pos f q) :
      (∑ a ∈ images o, ‖wt a x‖ₑ) = 1 := by
    have hsub : best L o x ⊆ images o := by
      intro a ha
      exact (Finset.mem_filter.mp ha).1
    have hfilter : (images o).filter (fun a => a ∈ best L o x) = best L o x := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · exact And.right
      · intro ha
        exact ⟨hsub ha, ha⟩
    calc
      _ = ∑ a ∈ images o, if a ∈ best L o x then
            ((best L o x).card : ℝ≥0∞)⁻¹ else 0 := by
              apply Finset.sum_congr rfl
              intro a ha
              exact packet9_liftWeight_enorm L o a x
      _ = 1 := by
        rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (best L o x).card ≠ 0 := by
          exact Nat.ne_of_gt (Finset.card_pos.mpr (best_nonempty L o x))
        have hcardE : ((best L o x).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcard
        have hcardTop : ((best L o x).card : ℝ≥0∞) ≠ ∞ := by simp
        rw [ENNReal.mul_inv_cancel hcardE hcardTop]
  have hmeas (a : Slots f q → ℤ × ℤ) : Measurable fun x => ‖wt a x‖ₑ :=
    measurable_enorm.comp (packet9_liftWeight_measurable L o a)
  have hsum :
      (∑ a ∈ images o, term a).variation Set.univ ≤
        ∑ a ∈ images o, ∫⁻ x, ‖wt a x‖ₑ ∂μ.variation := by
    calc
      _ ≤ ∑ a ∈ images o, (term a).variation Set.univ :=
        referencePlanar_variation_finsetSum_univ_le (images o) term
      _ ≤ ∑ a ∈ images o, ∫⁻ x, ‖wt a x‖ₑ ∂μ.variation := by
        apply Finset.sum_le_sum
        intro a ha
        exact hterm a
  rw [treeLift]
  calc
    (∑ a ∈ images o, term a).variation Set.univ ≤
        ∑ a ∈ images o, ∫⁻ x, ‖wt a x‖ₑ ∂μ.variation := hsum
    _ = ∫⁻ x, ∑ a ∈ images o, ‖wt a x‖ₑ ∂μ.variation := by
      symm
      exact lintegral_finsetSum' (images o) (fun a ha => (hmeas a).aemeasurable)
    _ = ∫⁻ x, (1 : ℝ≥0∞) ∂μ.variation := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun x => hweightSum x)
    _ = μ.variation Set.univ := by rw [lintegral_const]; simp

/-- The normalized deterministic lift preserves a uniform total-variation bound on the
source-free ordered coefficients (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeWindowLift_preserves_variation_bound (w : Window) (r f : ℕ)
    (m : ℝ≥0)
    (hordered : ∀ (β : Fin f → Bool × Bool) (o : Slots f 0),
      (ordered w r (Fin.elim0 : Fin 0 → Bool) β o).variation Set.univ ≤ (m : ℝ≥0∞)) :
    ∀ (β : Fin f → Bool × Bool) (o : Slots f 0),
      ((lift w r (Fin.elim0 : Fin 0 → Bool) β o).plane).variation Set.univ ≤
        (m : ℝ≥0∞) := by
  classical
  letI : Fact (0 < w.L) := ⟨w.pos⟩
  intro β o
  cases o with
  | inl oi =>
    have hpos : 0 < f := Nat.lt_of_le_of_lt (Nat.zero_le oi.val) oi.isLt
    let T (γ : Fin 0 → Bool) (δ : Fin f → Bool × Bool) (k : Slots f 0) :=
      referenceUV_wrappedCoefficientReanchor w.L k (ordered w r γ δ k)
    let W (γ : Fin 0 → Bool) (δ : Fin f → Bool × Bool) (j : Slots f 0) :=
      ((f + 0 : ℕ) : ℂ)⁻¹ •
        ∑ k : Slots f 0,
          (treeLift w.L k (T γ δ k)).map (referenceUV_reanchor j)
    have hOrderedGamma (γ : Fin 0 → Bool) (δ : Fin f → Bool × Bool)
        (k : Slots f 0) :
        (ordered w r γ δ k).variation Set.univ ≤ (m : ℝ≥0∞) := by
      have hγ : γ = (Fin.elim0 : Fin 0 → Bool) := Subsingleton.elim _ _
      subst γ
      exact hordered δ k
    have hT (γ : Fin 0 → Bool) (δ : Fin f → Bool × Bool)
        (k : Slots f 0) : (T γ δ k).variation Set.univ ≤ (m : ℝ≥0∞) := by
      have hwrap := referenceUV_wrappedCoefficientReanchor_variation_le w.L k
        (ordered w r γ δ k)
      have hmap :
          ((ordered w r γ δ k).variation.map (referenceUV_wrapReanchor w.L k)) Set.univ =
            (ordered w r γ δ k).variation Set.univ := by
        rw [Measure.map_apply (referenceUV_wrapReanchor_measurable w.L k) MeasurableSet.univ]
        simp
      have hfiniteOrd : IsFiniteMeasure (ordered w r γ δ k).variation := by
        refine ⟨?_⟩
        exact (hOrderedGamma γ δ k).trans_lt ENNReal.coe_lt_top
      letI : IsFiniteMeasure (ordered w r γ δ k).variation := hfiniteOrd
      have hfiniteT : IsFiniteMeasure (T γ δ k).variation :=
        isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le w.L k
          (ordered w r γ δ k))
      letI : IsFiniteMeasure (T γ δ k).variation := hfiniteT
      calc
        (T γ δ k).variation Set.univ ≤
            ((ordered w r γ δ k).variation.map (referenceUV_wrapReanchor w.L k)) Set.univ :=
          hwrap Set.univ
        _ = (ordered w r γ δ k).variation Set.univ := hmap
        _ ≤ (m : ℝ≥0∞) := hOrderedGamma γ δ k
    have hTree (γ : Fin 0 → Bool) (δ : Fin f → Bool × Bool)
        (k j : Slots f 0) :
        ((treeLift w.L k (T γ δ k)).map (referenceUV_reanchor j)).variation Set.univ ≤
          (m : ℝ≥0∞) := by
      have hfiniteT : IsFiniteMeasure (T γ δ k).variation := by
        refine ⟨?_⟩
        exact (hT γ δ k).trans_lt ENNReal.coe_lt_top
      letI : IsFiniteMeasure (T γ δ k).variation := hfiniteT
      calc
        _ ≤ (treeLift w.L k (T γ δ k)).variation Set.univ :=
          referencePlanar_variation_map_univ_le _ (referenceUV_reanchor_measurable j)
        _ ≤ (T γ δ k).variation Set.univ := treeLift_variation_univ_le w.L k (T γ δ k)
        _ ≤ (m : ℝ≥0∞) := hT γ δ k
    have hW (γ : Fin 0 → Bool) (δ : Fin f → Bool × Bool) (j : Slots f 0) :
        (W γ δ j).variation Set.univ ≤ (m : ℝ≥0∞) := by
      let V := fun k : Slots f 0 => (treeLift w.L k (T γ δ k)).map
        (referenceUV_reanchor j)
      have hsum : (∑ k : Slots f 0, V k).variation Set.univ ≤
          (f : ℝ≥0∞) * (m : ℝ≥0∞) := by
        calc
          _ ≤ ∑ k : Slots f 0, (V k).variation Set.univ :=
            referencePlanar_variation_finsetSum_univ_le Finset.univ V
          _ ≤ ∑ _k : Slots f 0, (m : ℝ≥0∞) := by
            apply Finset.sum_le_sum
            intro k hk
            exact hTree γ δ k j
          _ = (f : ℝ≥0∞) * (m : ℝ≥0∞) := by
            simp [Slots, Finset.sum_const, nsmul_eq_mul]
      have hfc : (f : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
      have hfnorm : ‖(f : ℂ)⁻¹‖ₑ = (f : ℝ≥0∞)⁻¹ := by
        simp [enorm_inv hfc, enorm_eq_nnnorm, Complex.nnnorm_natCast]
      have hfE : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
      have hfTop : (f : ℝ≥0∞) ≠ ∞ := by simp
      dsimp [W]
      calc
        _ ≤ ‖(f : ℂ)⁻¹‖ₑ * (∑ k : Slots f 0, V k).variation Set.univ :=
          by simpa [Nat.add_zero] using
            (referencePlanar_variation_smul_univ_le ((f : ℂ)⁻¹) (∑ k : Slots f 0, V k))
        _ ≤ (f : ℝ≥0∞)⁻¹ * ((f : ℝ≥0∞) * (m : ℝ≥0∞)) := by
          rw [hfnorm]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (m : ℝ≥0∞) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hfE hfTop, one_mul]
    have hperm :
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin 0),
          (W ((Fin.elim0 : Fin 0 → Bool) ∘ t.symm) (β ∘ p.symm)
            ((p.sumCongr t) (Sum.inl oi))).variation Set.univ ≤
          (f.factorial : ℝ≥0∞) * (m : ℝ≥0∞) := by
      calc
        _ ≤ ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin 0),
            (m : ℝ≥0∞) := by
              apply Finset.sum_le_sum
              intro p hp
              apply Finset.sum_le_sum
              intro t ht
              exact hW _ _ _
        _ = (f.factorial : ℝ≥0∞) * (m : ℝ≥0∞) := by
              simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm]
    have hfactor :
        ‖((f.factorial : ℂ) * (Nat.factorial 0 : ℂ))⁻¹‖ₑ =
          (f.factorial : ℝ≥0∞)⁻¹ := by
      have hfC : (f.factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero f
      have hprod : (f.factorial : ℂ) * (Nat.factorial 0 : ℂ) =
          (f.factorial : ℂ) := by simp
      rw [hprod]
      simp [enorm_inv hfC, enorm_eq_nnnorm, Complex.nnnorm_natCast]
    have hfac0 : (f.factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hfacTop : (f.factorial : ℝ≥0∞) ≠ ∞ := by simp
    change (referenceUV_symmetrizeCoefficient W (Fin.elim0 : Fin 0 → Bool)
      β (Sum.inl oi)).variation Set.univ ≤ (m : ℝ≥0∞)
    calc
      _ ≤ ‖((f.factorial : ℂ) * (Nat.factorial 0 : ℂ))⁻¹‖ₑ *
          ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin 0),
            (W ((Fin.elim0 : Fin 0 → Bool) ∘ t.symm) (β ∘ p.symm)
              ((p.sumCongr t) (Sum.inl oi))).variation Set.univ :=
        referencePlanar_symmetrize_variation_le W (Fin.elim0 : Fin 0 → Bool) β
          (Sum.inl oi)
      _ ≤ (f.factorial : ℝ≥0∞)⁻¹ *
          ((f.factorial : ℝ≥0∞) * (m : ℝ≥0∞)) := by
        rw [hfactor]
        exact mul_le_mul_of_nonneg_left hperm (by positivity)
      _ = (m : ℝ≥0∞) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hfac0 hfacTop, one_mul]
  | inr oi => exact Fin.elim0 oi

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
