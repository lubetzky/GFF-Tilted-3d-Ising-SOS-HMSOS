-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPinnedHistoryLimit
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Planar limits of BBF histories against varying coefficient products -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- A fixed shell history tested on a fixed signed chart converges
under variation convergence of all the incoming pinned coefficients.
The uniform torus history mass lets the incoming measures vary with
the side before taking the planar limit. -/
theorem referencePlanar_integratedShellHistory_tendsto_of_variation
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (M : ℕ) (h : ℤ) (hh : h ≤ M) (χ ψ : Fin q → Bool)
    (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i))
    (hOwner : ∀ i, a.owner i = (pick i).1)
    (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
    (L₀ : ℝ) [Fact (0 < L₀)] (L : ℕ → ℝ) [hPos : ∀ k, Fact (0 < L k)]
    (hL : Tendsto L atTop atTop)
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K) (root : Fin (r+1))
    (μ : ℕ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ k i, IsFiniteMeasure (μ k i).variation]
    (ν : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation]
    (hvar : ∀ i, Tendsto (fun k => (μ k i - ν i).variation univ) atTop (𝓝 0)) :
    let I := {i : Fin (r+1) // i ≠ root}
    let G y := referenceUV_liftSign (referenceUV_wrapImages L₀ j y) * F (referenceUV_wrapReanchor L₀ j y)
    let ZT (k : ℕ) (z : I → ReferenceUVSquareTorus (L k)) (i : Fin (r+1)) :=
      referenceUV_squareCellLift (L k) (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let ZP (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun k => ∫ᵛ x, (∫ z, referencePlanar_torusHistoryTest a e u H.1.val H.2.val
      (L k) (hPos k).out M (h-1) 1 χ ψ f g pick src j G (fun i l => x i l + ZT k z i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus (L k)))))
      ∂[mul; referenceUV_coefficientProduct (μ k)]) atTop
      (𝓝 (∫ᵛ x, (∫ z, referencePlanar_planarHistoryTest a e u H.1.val H.2.val L₀ h χ ψ f g pick src j F
        (fun i l => x i l + ZP z i) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
        ∂[mul; referenceUV_coefficientProduct ν])) := by
  classical
  intro I G ZT ZP mul
  let X := ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ
  let S (k : ℕ) := I → ReferenceUVSquareTorus (L k)
  let D (k : ℕ) (p : X × S k) :=
    referencePlanar_torusHistoryTest a e u H.1.val H.2.val (L k) (hPos k).out M (h-1) 1
      χ ψ f g pick src j G (fun i l => p.1 i l + ZT k p.2 i)
  let T (k : ℕ) (x : X) := ∫ z, D k (x,z) ∂Measure.pi
    (fun _ : I => (volume : Measure (ReferenceUVSquareTorus (L k))))
  let P (x : X) := ∫ z, referencePlanar_planarHistoryTest a e u H.1.val H.2.val
    L₀ h χ ψ f g pick src j F (fun i l => x i l + ZP z i)
    ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  have hl (x : X) : Tendsto (fun k => T k x) atTop (𝓝 (P x)) :=
    referencePlanar_torusHistory_pinned_tendsto a ha hn e u H M h hh χ ψ f g pick hOwner
      src j L₀ L hL F hF K hK hFb x root
  have hG : Measurable G :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable L₀ j)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable L₀ j))
  have hGb (x : (Fin n ⊕ Fin q') → ℝ × ℝ) : ‖G x‖ ≤ K := by
    have hs : ‖referenceUV_liftSign (referenceUV_wrapImages L₀ j x)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
        (referenceUV_liftSign_enorm (referenceUV_wrapImages L₀ j x))
    dsimp only [G]
    rw [norm_mul, hs, one_mul]
    exact hFb _
  have hTm : ∀ᶠ k in atTop, Measurable (T k) := by
    filter_upwards [hL.eventually_ge_atTop 1] with k hk
    have hZ (i : Fin (r+1)) : Measurable (fun z : S k => ZT k z i) := by
      refine (referenceUV_squareCellLift_measurable (L k)).comp ?_
      by_cases hi : i ≠ root
      · simpa only [dite_eq_left hi] using (measurable_pi_apply (⟨i, hi⟩ : I))
      · simpa only [dite_eq_right hi] using (measurable_const (a := (0 : ReferenceUVSquareTorus (L k))))
    have hshift : Measurable (fun p : X × S k => fun i j => p.1 i j + ZT k p.2 i) :=
      Measurable.of_eval fun i => Measurable.of_eval fun j => by
        have hi : Measurable (fun x : X => x i) := measurable_pi_apply i
        have hj : Measurable (fun x : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ => x j) :=
          measurable_pi_apply j
        have hpos : Measurable (fun p : X × S k => p.1 i j) :=
          (hj.comp hi).comp measurable_fst
        exact hpos.add ((hZ i).comp measurable_snd)
    have hD : Measurable (D k) :=
      (referencePlanar_torusHistoryTest_measurable_bounded a e u H.1.val H.2.val (L k)
        (hPos k).out M (h-1) 1 χ ψ f g pick src j G H.1.property hk hG K hGb).1.comp hshift
    exact hD.stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C, B, _, _, hmass⟩ := referencePlanar_torusHistory_pinned_absMass_le 1 zero_lt_one
  let s := (2 : ℝ)^h
  have hs : 0 < s := by unfold s; positivity
  let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
  let R := ENNReal.ofReal (K * ((C*s)^(q-H.1.val.toList.length) * A)) *
    ∏ _ : I, ENNReal.ofReal (B * (2 : ℝ)^(-h))
  have hR : R ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top))
  have hTb : ∀ᶠ k in atTop, ∀ x, ‖T k x‖ ≤ R.toReal := by
    filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (1/s)] with k hk₁ hk₂
    intro x
    have hstop : 1 ≤ L k * s := (div_le_iff₀ hs).mp hk₂
    have hb := hmass a e u H (L k) (hPos k).out M h hk₁ hh hstop χ ψ f g pick hOwner src j G
      K hK hGb x root 0
    have hi : ‖T k x‖ₑ ≤ R := (enorm_integral_le_lintegral_enorm _).trans hb
    simpa only [toReal_enorm] using ENNReal.toReal_mono hR hi
  exact referencePlanar_historyProduct_pair_tendsto_of_variation μ ν hvar T P hTm R.toReal hTb hl

end TiltedIsing.Impl.RG
