-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryUnfold
public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellPlanarHistoryShift
import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryUniformMass
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence

/-! # Convergence of the rooted native history against the actual child products -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-history limit also holds against varying products of child
coefficients converging in total variation, with a fixed signed output test. -/
theorem nativeUVC3ShellHistoryProduct_tendsto_plane
    {b q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L₀ : ℝ) [Fact (0 < L₀)] (L : ℕ → ℝ) (hside : ∀ k, 1 ≤ L k)
    (hL : Tendsto L atTop atTop) (M h : ℕ) (hM : h+1 ≤ M) (root : Fin (b+1))
    (χ ψ : Fin q → Bool) (f g : Fin (b+1) → ℕ)
    (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)) (owner_place : ∀ k, a.owner k = (pick k).1)
    (j : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : ∀ u, ‖F u‖ ≤ K)
    (μ : ℕ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ k i, IsFiniteMeasure (μ k i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (hv : ∀ i, Tendsto (fun k => (μ k i - ν i).variation univ) atTop (𝓝 0)) :
    let hpos (k : ℕ) := zero_lt_one.trans_le (hside k)
    letI (k : ℕ) : Fact (0 < L k) := ⟨hpos k⟩
    let I := {i : Fin (b+1) // i ≠ root}
    let G y := referenceUV_liftSign (referenceUV_wrapImages L₀ j y) * F (referenceUV_wrapReanchor L₀ j y)
    let ZT (k : ℕ) (z : I → ReferenceUVSquareTorus (L k)) (i : Fin (b+1)) :=
      referenceUV_squareCellLift (L k) (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let ZP (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let mul := ContinuousLinearMap.mul ℝ ℂ
    let S := H.1.val
    let hist := H.2.val
    let s := (a.wickSign * (contractionHistorySign hist : ℂ)) *
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)
    let T k (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      ∫ z, nativeUVC3ShellHistoryTest a e u S hist (L k) (hpos k) M (h+1 : ℕ)
        χ ψ f g pick Fin.elim0 j G (fun i l => v i l + ZT k z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus (L k))))
    let B (v : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
      ∫ z : I → ℝ × ℝ, nativeUVC3ShellPlanarHistoryTest a e u S hist L₀ (h+1 : ℕ) χ ψ
        f g pick j F (fun i l => v i l + ZP z i)
    Tendsto (fun k => ∫ᵛ v, T k v ∂[mul; referenceUV_coefficientProduct (μ k)])
      atTop (𝓝 (∫ᵛ v, B v ∂[mul; referenceUV_coefficientProduct ν])) := by
  classical
  intro hpos I G ZT ZP mul S hist s T B
  letI (k : ℕ) : Fact (0 < L k) := ⟨hpos k⟩
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  have hG : Measurable G :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable L₀ j)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable L₀ j))
  have hGb (y) : ‖G y‖ ≤ K := by
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages L₀ j y)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
        (referenceUV_liftSign_enorm (referenceUV_wrapImages L₀ j y))
    simpa only [G, norm_mul, hsign, one_mul] using hK (referenceUV_wrapReanchor L₀ j y)
  have hmeas (k : ℕ) : Measurable (T k) := by
    let Y := I → ReferenceUVSquareTorus (L k)
    have hZ (i : Fin (b+1)) : Measurable (fun z : Y => ZT k z i) := by
      refine (referenceUV_squareCellLift_measurable (L k)).comp ?_
      by_cases hi : i ≠ root
      · simpa only [dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : I))
      · simpa only [dite_eq_right hi] using
          (measurable_const (a := (0 : ReferenceUVSquareTorus (L k))))
    have hshift : Measurable (fun p : X × Y => fun i l => p.1 i l + ZT k p.2 i) :=
      Measurable.of_eval fun i => Measurable.of_eval fun l => by
        have hp : Measurable (fun x : X => x i l) := (measurable_pi_apply l).comp (measurable_pi_apply i)
        exact (hp.comp measurable_fst).add ((hZ i).comp measurable_snd)
    have h := ((nativeUVC3ShellHistoryTest_measurable_bounded a e u S hist (L k) (hpos k)
      M (h+1 : ℕ) χ ψ f g pick Fin.elim0 j G H.1.property hG K hGb).1).comp hshift
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C, hC, HC⟩ := nativeUVC3MixedHistory_integral_norm_le_uniform
  let cap := (2700 * (2 : ℝ)^(h+1))^(q-S.toList.length)
  have hbound (k : ℕ) (v : X) : ‖T k v‖ ≤ ‖s‖ * (K * cap *
      (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^S.toList.length) := by
    have ht := nativeUVC3ShellHistoryTest_rooted_unfold a ha hn e u H (L k) (hpos k) (hside k)
      M h hM root χ ψ f g pick owner_place j G hG K hGb v
    dsimp only at ht
    change T k v = _ at ht
    rw [ht, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let p (i : Fin (q+q+n)) := v (pick i).1 (.inl (pick i).2)
    exact HC a H (L k) (hpos k) (hside k) M h hM root χ ψ
      (fun i => p (Fin.castAdd n (Fin.castAdd q i))) (fun i => p (Fin.castAdd n (Fin.natAdd q i)))
      j G hG K hGb (Sum.elim (fun i => p (Fin.natAdd (q+q) i)) Fin.elim0)
  have hlim (v : X) : Tendsto (fun k => T k v) atTop (𝓝 (B v)) := by
    let p (i : Fin (q+q+n)) := v (pick i).1 (.inl (pick i).2)
    let x (i : Fin q) := p (Fin.castAdd n (Fin.castAdd q i))
    let y (i : Fin q) := p (Fin.castAdd n (Fin.natAdd q i))
    let o : (Fin n ⊕ Fin 0) → ℝ × ℝ := Sum.elim (fun i => p (Fin.natAdd (q+q) i)) Fin.elim0
    have H₀ := (nativeUVC3MixedHistory_doubleWrap_tendsto_plane a H L₀ L hside hL M h hM
      root χ ψ x y j F hF K hK o).const_mul s
    have hB : B v = s * ∫ z : I → ℝ × ℝ,
        (let X i := x i + ZP z (a.blackVertex i)
         let Y i := y i + ZP z (a.whiteVertex i)
         let O i := o i + ZP z ((Sum.elim
           (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0) i)
         let P := referenceUV_bandOccurrenceCovariance (fun ω u =>
           shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) ω) (-u)) χ ψ X Y
         nativeUVC3TestedMixedHistory a S hist L₀ j F O P P) := by
      unfold B
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      have hs := nativeUVC3ShellPlanarHistoryTest_shift a e u S hist L₀ (h+1 : ℕ) χ ψ
        f g pick owner_place j F v (ZP z)
      have he :
          (Sum.elim (fun i : Fin n => p (Fin.natAdd (q+q) i) + ZP z (a.owner (Fin.natAdd (q+q) i)))
            Fin.elim0 : (Fin n ⊕ Fin 0) → ℝ × ℝ) =
          fun i => o i + ZP z ((Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) Fin.elim0) i) := by
        funext i
        cases i with
        | inl i => rfl
        | inr i => exact Fin.elim0 i
      simpa only [p, he, x, y, s, GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex]
        using hs
    rw [hB]
    refine H₀.congr' (.of_forall fun k => ?_)
    exact (nativeUVC3ShellHistoryTest_rooted_unfold a ha hn e u H (L k) (hpos k) (hside k)
        M h hM root χ ψ f g pick owner_place j G hG K hGb v).symm
  exact referencePlanar_historyProduct_pair_tendsto_of_variation μ ν hv T B
    (.of_forall hmeas) _ (.of_forall hbound) hlim

end TiltedIsing.Impl.Reference
