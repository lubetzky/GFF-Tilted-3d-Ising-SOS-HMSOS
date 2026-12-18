-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryDefect
public import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Tested planar history outside the central tree chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- An actual planar history paired with a test bounded by the edge
weights pays one planar shell tail outside the central square.
Chirality restrictions are retained before taking absolute values.
The bound is uniform in the incoming positions and root translation. -/
theorem referencePlanar_testedShellHistory_integrable_tailMass_of_weightScale :
    ∃ C B c κ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧ 0 < κ₀ ∧
    ∀ (h : ℤ) (κ L σw : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < σw → σw ≤ (2 : ℝ)^h →
    ∀ {r q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
      (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
      (χ ψ : Fin q → Bool) (v : Fin (q+q+n) → ℝ × ℝ)
      (root : Fin (r+1)) (z₀ : ℝ × ℝ)
      (F : (Fin (r+1) → ℝ × ℝ) → ℂ) (_hFm : Measurable F) (A : ℝ), 0 ≤ A →
    let S := H.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hc := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent G hc root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (a.blackVertex (ib (k i)) = i.val)
    let extend (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else z₀
    let D (z : I → ℝ × ℝ) (i : I) := if fwd i then z i + (offset i - extend z (p i))
      else extend z (p i) + (offset i - z i)
    let central := D ⁻¹' (Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2)))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let s := (2 : ℝ)^h
    let wt (x : ℝ × ℝ) := referenceUV_steinerEdgeWeight κ (σw • x) 0
    let bx (z : Fin (r+1) → ℝ × ℝ) (i : Fin q) := v (b i) + z (a.blackVertex i)
    let wy (z : Fin (r+1) → ℝ × ℝ) (i : Fin q) := v (w i) + z (a.whiteVertex i)
    let P z : Matrix (Fin q) (Fin q) ℂ := fun i l => if χ i = ψ l then
      -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
        (-(bx z i - wy z l)) else 0
    (∀ z, ‖F (extend z)‖ ≤ A * ∏ i, wt (D z i)) →
    Integrable (fun z => F (extend z) *
      referenceUV_markedDensity a id id e (P (extend z)) u S H.2.val) ν ∧
    (∫⁻ z in centralᶜ, ‖F (extend z) *
      referenceUV_markedDensity a id id e (P (extend z)) u S H.2.val‖ₑ ∂ν) ≤
      ENNReal.ofReal (A * (B*s)^(q-S.toList.length) *
        ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖) *
      ∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C * (2 : ℝ)^(-h) * Real.exp (-c * √(s * (L/2))))
        else ENNReal.ofReal (C * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨C, c, κ₀, hC, hc, hk, htail⟩ := referencePlanar_shell_noncentralTranslationMass
  obtain ⟨B, hB, hgram⟩ := referencePlanar_shellMarkedDensity_le
  obtain ⟨C', c', κ', _, _, hκ', hlineMass⟩ := referencePlanar_shell_weightedTailMass
  refine ⟨C, B, c, min κ₀ κ', hC, hB, hc, lt_min hk hκ', ?_⟩
  intro h κ L σw hκ hκ₀ hσw hσws r q n d a H e u χ ψ v root z₀ F hFm A hA S G hcG I p k ib iw b w
    offset fwd extend D central ν s wt bx wy P hF
  let ω (i : I) := χ (ib (k i))
  let K (i : I) (x : ℝ × ℝ) :=
    shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (ω i)) (-x)
  let U (x : I → ℝ × ℝ) := ∏ i, ENNReal.ofReal (wt (x i)) * ‖K i (x i)‖ₑ
  let J (z : I → ℝ × ℝ) := U (D z)
  let gram := (B*s)^(q-S.toList.length)
  let coord := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
  have hw (x : ℝ × ℝ) : 0 ≤ wt x := by unfold wt referenceUV_steinerEdgeWeight; positivity
  have hg : 0 ≤ gram := by unfold gram; positivity
  have hmin (i : Fin (r+1)) (hi : i ≠ root) : G.dist root root < G.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hcG.pos_dist_of_ne hi
  have hparent := renormalizedAnchorParent_decreases G hcG root
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
    exact (hneg.prod hneg).map_eq
  have hD : MeasurePreserving D ν ν :=
    referencePlanar_measurePreserving_orientedTreeCoordinates (volume : Measure (ℝ × ℝ))
      root z₀ (fun i => G.dist i root) hmin p hparent offset fwd
  have hwt : Continuous wt := by
    simp only [wt, referenceUV_steinerEdgeWeight, dist_zero_right]
    fun_prop
  have hK (i : I) : Continuous (K i) :=
    (Reference.continuous_shellInverseFourierInterpolation
      (referenceDensityShellProfilePropagator_contDiff h (ω i)).continuous
      (referenceDensityShellProfilePropagator_hasCompactSupport h (ω i))).comp continuous_neg
  have hU (i : I) : Measurable (fun x => ENNReal.ofReal (wt x) * ‖K i x‖ₑ) :=
    hwt.measurable.ennreal_ofReal.mul (hK i).measurable.enorm
  have hUm : Measurable U :=
    Finset.measurable_prod _ fun i _ => (hU i).comp (measurable_pi_apply i)
  have hJ : Measurable J := hUm.comp hD.measurable
  let f (z : I → ℝ × ℝ) := F (extend z) *
    referenceUV_markedDensity a id id e (P (extend z)) u S H.2.val
  have hpointwise (z : I → ℝ × ℝ) : ‖f z‖ₑ ≤ ENNReal.ofReal (A*gram*coord) * J z := by
    let y := extend z
    have hline : contractionCovarianceProduct (P y) H.2.val =
        ∏ i : I, if χ (ib (k i)) = ψ (iw (k i)) then -K i (D z i) else 0 :=
      by
        have he := referencePlanar_historyLine_covarianceProduct a H root v y
          (fun i l x => if χ i = ψ l then
            -shellInverseFourierInterpolation
              (referenceDensityShellProfilePropagator h (χ i)) (-x) else 0)
        refine he.trans (Finset.prod_congr rfl fun i _ => ?_)
        have hy : y i.val = z i := by simp [y, extend, i.property]
        simp only [D, fwd, decide_eq_true_eq, offset, hy, y, K, ω, ib, iw, k, b, w, p, G, S]
    have hn : ‖contractionCovarianceProduct (P y) H.2.val‖ ≤ ∏ i : I, ‖K i (D z i)‖ := by
      rw [hline, norm_prod]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
      split_ifs <;> simp
    have hpoint := hgram h a e u S H.2.val χ ψ (bx y) (wy y)
    change ‖referenceUV_markedDensity a id id e (P y) u S H.2.val‖ ≤
      (‖contractionCovarianceProduct (P y) H.2.val‖ * gram) * coord at hpoint
    change ‖F y * referenceUV_markedDensity a id id e (P y) u S H.2.val‖ₑ ≤
      ENNReal.ofReal (A*gram*coord) * J z
    rw [← ofReal_norm]
    simp only [J, U, Finset.prod_mul_distrib, ← ofReal_norm,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hw (D z i)),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg (K i (D z i))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ A*gram*coord),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hw (D z i))]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_mul]
    calc
      _ ≤ (A * ∏ i, wt (D z i)) * (((∏ i, ‖K i (D z i)‖) * gram) * coord) :=
        mul_le_mul (hF z)
          (hpoint.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hg)
            (norm_nonneg _))) (norm_nonneg _) (mul_nonneg hA (Finset.prod_nonneg fun i _ => hw _))
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous extend := continuous_pi fun i => by
      by_cases hi : i ≠ root
      · simpa only [extend, dite_eq_left hi] using (continuous_apply (⟨i, hi⟩ : I))
      · simpa only [extend, dite_eq_right hi] using continuous_const
    have hPm (i l : Fin q) : Continuous (fun y => P y i l) := by
      by_cases hχ : χ i = ψ l
      · simp only [P, ite_eq_left hχ]
        have hK' := Reference.continuous_shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator_contDiff h (χ i)).continuous
          (referenceDensityShellProfilePropagator_hasCompactSupport h (χ i))
        exact (hK'.neg.comp (by dsimp only [bx, wy]; fun_prop))
      · simp only [P, ite_eq_right hχ]
        exact continuous_const
    have hf : Measurable f := (hFm.comp hcont.measurable).mul
      ((referenceUV_markedDensity_continuous a e u P hPm S H.1.property H.2.val).measurable.comp
        hcont.measurable)
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    have hmaster : (∫⁻ z, J z ∂ν) < ⊤ := by
      have hEQ : (∫⁻ z, J z ∂ν) =
          ∏ i, ∫⁻ x, ENNReal.ofReal (wt x) * ‖K i x‖ₑ ∂volume := by
        change (∫⁻ z, U (D z) ∂ν) = _
        rw [hD.lintegral_comp hUm]
        exact referencePlanar_lintegral_pi_prod _ _ hU
      rw [hEQ]
      apply ENNReal.prod_lt_top
      intro i _
      have hm := hlineMass h (ω i) κ σw 0 hκ (hκ₀.trans (min_le_right _ _)) hσw.le hσws
      have hset : {x : ℝ × ℝ | 0 ≤ ‖x‖} = Set.univ :=
        Set.eq_univ_of_forall (fun _ => norm_nonneg _)
      simp only [hset, Measure.restrict_univ] at hm
      exact hm.trans_lt ENNReal.ofReal_lt_top
    refine (lintegral_mono hpointwise).trans_lt ?_
    rw [lintegral_const_mul _ hJ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmaster
  calc
    _ ≤ ∫⁻ z in centralᶜ, ENNReal.ofReal (A*gram*coord) * J z ∂ν :=
      lintegral_mono hpointwise
    _ = ENNReal.ofReal (A*gram*coord) * (∫⁻ z in centralᶜ, J z ∂ν) :=
      lintegral_const_mul _ hJ
    _ ≤ _ := by
      refine mul_le_mul' le_rfl ?_
      exact htail h κ σw L hκ (hκ₀.trans (min_le_left _ _)) hσw.le hσws
        root z₀ (fun i => G.dist i root) hmin p hparent offset fwd ω

end TiltedIsing.Impl.RG
