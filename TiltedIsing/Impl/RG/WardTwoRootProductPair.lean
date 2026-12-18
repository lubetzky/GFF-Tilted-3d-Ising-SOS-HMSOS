-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardPinnedProductPair
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

private theorem wardPi_cons_dirac {n : ℕ} {G : Type*} [MeasurableSpace G]
    (x : G) (ν : Fin n → Measure G) [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (Fin.cons (α := fun _ => G) x) (Measure.pi ν)
      (Measure.pi (Fin.cons (α := fun _ => Measure G) (Measure.dirac x) ν)) := by
  let μ := Fin.cons (α := fun _ => Measure G) (Measure.dirac x) ν
  haveI (i : Fin (n+1)) : SigmaFinite (μ i) := by
    refine Fin.cases ?_ ?_ i
    · change SigmaFinite (Measure.dirac x)
      infer_instance
    · intro i
      change SigmaFinite (ν i)
      infer_instance
  have hm : Measurable (Fin.cons (α := fun _ => G) x : (Fin n → G) → Fin (n+1) → G) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa only [Fin.cons_zero] using measurable_const (a := x)
    · simpa only [Fin.cons_succ] using measurable_pi_apply l
  refine ⟨hm, (Measure.pi_eq (μ := μ) fun A hA => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.pi Set.countable_univ (fun i _ => hA i)),
    Fin.prod_univ_succ]
  by_cases hx : x ∈ A 0
  · have hpre :
        Fin.cons (α := fun _ => G) x ⁻¹' Set.pi Set.univ A = Set.pi Set.univ (fun i => A i.succ) := by
      ext y
      exact ⟨fun h i _ => h i.succ (Set.mem_univ _), fun h i _ =>
        Fin.cases (motive := fun i => Fin.cons (α := fun _ => G) x y i ∈ A i)
          hx (fun i => h i (Set.mem_univ _)) i⟩
    rw [hpre, Measure.pi_pi]
    simp only [μ, Fin.cons_succ, Fin.cons_zero, Measure.dirac_apply' _ (hA 0),
      Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  · have hpre :
        Fin.cons (α := fun _ => G) x ⁻¹' Set.pi Set.univ A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun y h => hx (h 0 (Set.mem_univ _))
    rw [hpre, measure_empty]
    simp only [μ, Fin.cons_zero, Measure.dirac_apply' _ (hA 0), Set.indicator_of_notMem hx, zero_mul]

/-- In a tuple with two prescribed marks the signed readout integrates
only the ordinary translations. Both marked coefficient measures stay
at their original positions. -/
theorem wardCoefficientProduct_pair_of_twoRootHaar
    {n : ℕ} (T : ℝ) [Fact (0 < T)] {f src : Fin (n+2) → ℕ}
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) :
    let fixed (i : Fin (n+2)) := i.val < 2
    let V i := if fixed i then U i else referenceUV_restoreCoefficient T (U i)
    let G := ReferenceUVSquareTorus T
    let tr (z : Fin n → G) := Fin.cons (α := fun _ => G) 0 (Fin.cons (α := fun _ => G) 0 z)
    let lift (z : Fin n → G) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) i :=
      if fixed i then y i else referenceUV_restoreLift T (tr z i,y i)
    let sign (z : Fin n → G) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
      ∏ i : Fin n, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i.succ.succ))
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      ∫ᵛ y, (∫ z, F (lift z y) * sign z y ∂Measure.pi (fun _ : Fin n => (volume : Measure G)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  classical
  intro fixed V G tr lift sign
  let Y i := (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let R (i : Fin (n+2)) (p : G × Y i) := if fixed i then p.2 else referenceUV_restoreLift T p
  let s (i : Fin (n+2)) (p : G × Y i) :=
    if fixed i then (1 : ℂ) else referenceUV_liftSign (referenceUV_restoreLiftImages T p)
  let μ (i : Fin (n+2)) : Measure G := if fixed i then Measure.dirac 0 else volume
  haveI (i : Fin (n+2)) : IsFiniteMeasure (μ i) := by
    by_cases hi : fixed i <;> simp only [μ, hi, ite_true, ite_false] <;> infer_instance
  haveI (i : Fin (n+2)) : IsFiniteMeasure (V i).variation := by
    by_cases hi : fixed i
    · simpa only [V, hi, ite_true] using (inferInstance : IsFiniteMeasure (U i).variation)
    · simpa only [V, hi, ite_false] using
        (isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i)))
  have hR (i : Fin (n+2)) : Measurable (R i) := by
    by_cases hi : fixed i
    · simpa only [R, hi, ite_true] using (measurable_snd : Measurable (Prod.snd : G × Y i → Y i))
    · simpa only [R, hi, ite_false] using (referenceUV_restoreLift_measurable (I := Fin (f i) ⊕ Fin (src i)) T)
  have hs (i : Fin (n+2)) : Measurable (s i) := by
    by_cases hi : fixed i
    · simp only [s, hi, ite_true, measurable_const]
    · simpa only [s, hi, ite_false, Function.comp_def] using
        ((measurable_of_countable referenceUV_liftSign).comp
          (referenceUV_restoreLiftImages_measurable (I := Fin (f i) ⊕ Fin (src i)) T))
  have hsn (i : Fin (n+2)) (p : G × Y i) : ‖s i p‖ = 1 := by
    by_cases hi : fixed i
    · simp only [s, hi, ite_true, norm_one]
    · simpa only [s, hi, ite_false, toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages T p))
  have hPair (i : Fin (n+2)) (a : Y i → ℂ) (ha : Measurable a) (ha₁ : ∀ y, ‖a y‖ ≤ 1) :
      (∫ᵛ y, a y ∂[ContinuousLinearMap.mul ℝ ℂ; V i]) =
        ∫ᵛ y, (∫ z : G, a (R i (z,y)) * s i (z,y) ∂μ i) ∂[ContinuousLinearMap.mul ℝ ℂ; U i] := by
    by_cases hi : fixed i
    · simp only [V, R, s, μ, hi, ite_true, mul_one, integral_dirac]
    · simpa only [V, R, s, μ, hi, ite_false] using
        referenceUV_restoreCoefficient_complexPair T (U i) a ha 1 ha₁
  have h := wardCoefficientProduct_pair_of_slotMeasures μ U V R hR s hs hsn hPair F hF B hB
  dsimp only at h
  rw [h]
  let ν : Fin n → Measure G := fun _ => volume
  have hμ : μ = Fin.cons (α := fun _ => Measure G) (Measure.dirac 0)
      (Fin.cons (α := fun _ => Measure G) (Measure.dirac 0) ν) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · have hi : ¬fixed i.succ.succ := by
          dsimp only [fixed, Fin.val_succ]
          omega
        simp only [μ, hi, ite_false, Fin.cons_succ, ν]
  have htr : MeasurePreserving tr (Measure.pi ν) (Measure.pi μ) := by
    rw [hμ]
    haveI (i : Fin (n+1)) : SigmaFinite (Fin.cons (α := fun _ => Measure G) (Measure.dirac 0) ν i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · change SigmaFinite (Measure.dirac (0 : G))
        infer_instance
      · change SigmaFinite (volume : Measure G)
        infer_instance
    exact (wardPi_cons_dirac 0 (Fin.cons (α := fun _ => Measure G) (Measure.dirac 0) ν)).comp
      (wardPi_cons_dirac 0 ν)
  congr 1
  funext y
  have hInner : Measurable (fun z : Fin (n+2) → G =>
      F (fun i => R i (z i,y i)) * ∏ i, s i (z i,y i)) :=
    (hF.comp (Measurable.of_eval fun i => (hR i).comp
      ((measurable_pi_apply i).prodMk measurable_const))).mul
      (Finset.measurable_prod _ fun i _ => (hs i).comp ((measurable_pi_apply i).prodMk measurable_const))
  rw [← htr.map_eq, integral_map htr.measurable.aemeasurable hInner.aestronglyMeasurable]
  change (∫ z : Fin n → G, F (lift z y) * ∏ i, s i (tr z i,y i) ∂Measure.pi ν) = _
  have hSign (z : Fin n → G) : (∏ i, s i (tr z i,y i)) = sign z y := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h₀ : fixed 0 := by norm_num [fixed]
    have h₁ : fixed (0 : Fin (n+1)).succ := by norm_num [fixed]
    have h₂ (i : Fin n) : ¬fixed i.succ.succ := by
      dsimp only [fixed, Fin.val_succ]
      omega
    simp only [s, h₀, h₁, h₂, ite_true, ite_false, one_mul, tr, Fin.cons_succ, sign]
  simp only [hSign, ν]

end TiltedIsing.Impl.RG.Weak51.WardMerger
