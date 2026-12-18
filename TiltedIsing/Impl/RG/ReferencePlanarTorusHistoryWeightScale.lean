-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTorusHistoryMass
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestWeight
import all TiltedIsing.Impl.RG.ReferencePlanarTorusHistoryMass
import TiltedIsing.Impl.RG.ReferencePlanarHistorySigns
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTorusInputWeight
import Mathlib.Tactic

/-! # Weighted Haar mass with a separate spatial scale -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- A pinned torus history pays the product of incoming Steiner weights,
one scaled weighted Haar mass per selected line, and the remaining Gram
factor. The spatial weight scale can be smaller than the shell scale, so a
fixed-scale spatial weight can be used throughout the ultraviolet band. -/
theorem referencePlanar_torusHistory_pinned_absMass_le_of_weightScale
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C B κ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < κ₀ ∧
      ∀ {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
      (ha : ∀ i, Even (a.words i).length) (hn : Even n)
      (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
      (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (σ : ℝ) [Fact (0 < σ * L)],
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σ → σ ≤ (2 : ℝ)^h →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ (χ ψ : Fin q → Bool)
      (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)),
      (∀ k, a.owner k = (pick k).1) →
      ∀ (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
      (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (K : ℝ), 0 ≤ K →
      (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K *
        referenceUV_torusSteinerWeight (σ * L) κ (fun i => σ • x i)) →
      ∀ (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
      (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L),
      let I := {i : Fin (r+1) // i ≠ root}
      let extend (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1)) :=
        if hi : i ≠ root then z ⟨i, hi⟩ else z₀
      let shifted (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1))
          (k : Fin (f i) ⊕ Fin (g i)) := pos i k + referenceUV_squareCellLift L (extend z i)
      let Ctest := K * ∏ i, referenceUV_steinerWeight κ
        (Finset.univ.image fun k => referenceUV_toSquareTorus (σ * L) (σ • pos i k))
      let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
      (∫⁻ z, ‖referencePlanar_torusHistoryTest a e u H.1.val H.2.val L hL M (h-1) 1
        χ ψ f g pick src j F (shifted z)‖ₑ
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))) ≤
        ENNReal.ofReal (Ctest * ((C*(2 : ℝ)^h)^(q-H.1.val.toList.length) * A)) *
          ∏ _ : I, ENNReal.ofReal (B * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨C, hC, hgram⟩ := torusMarkedDensity_gram_le
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := referencePlanar_finiteShell_scaledHaarMass cstar hcstar
  refine ⟨C, B, κ₀, hC, hB, hκ₀, ?_⟩
  intro r q n q' d a ha hn e u H L _ hL M h σ _ hL₁ hh hstop hσ hσs κ hκ hκ₀ χ ψ f g pick hOwner src j F K hK hF
    pos root z₀ I extend shifted Ctest A
  let X := ReferenceUVSquareTorus L
  let μ := Measure.pi (fun _ : I => (volume : Measure X))
  let S := H.1.val
  let G := forestEdgeSetGraph (fun edge : ForestPair (Fin (r+1)) => edge.1.1) (fun edge => edge.1.2) S
  let hc := (wickSpanningTrees_isTree H.1.property).connected
  let p := renormalizedAnchorParent G hc root
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
  let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let v (i : Fin (q+q+n)) := pos (pick i).1 (.inl (pick i).2)
  let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
  let Q (i : I) := referenceUV_toSquareTorus L (offset i)
  let fwd (i : I) : Bool := decide (a.blackVertex (ib (k i)) = i.val)
  let δ (z : I → X) (i : I) :=
    if fwd i then z i + (Q i - extend z (p i)) else extend z (p i) + (Q i - z i)
  let wt (x : X) := ENNReal.ofReal
    (referenceUV_steinerEdgeWeight κ (σ • referenceUV_squareCellLift L x) 0)
  let V (i : I) (x : X) :=
    wt x * ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i))) (referenceUV_squareCellLift L x)‖ₑ
  have hV (i : I) : Measurable (V i) := by
    have hcont : Continuous (referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i)))) := by
      unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
      fun_prop
    have hw : Continuous (fun y : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (σ • y) 0) := by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop
    exact (hw.measurable.ennreal_ofReal.comp (referenceUV_squareCellLift_measurable L)).mul
      (hcont.measurable.enorm.comp (referenceUV_squareCellLift_measurable L))
  have : (volume : Measure X).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have : (volume : Measure X).IsNegInvariant := by
    constructor
    have hn := Measure.measurePreserving_neg (volume : Measure (AddCircle L))
    exact (hn.prod hn).map_eq
  have hr (i : Fin (r+1)) (hi : i ≠ root) : G.dist root root < G.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hc.pos_dist_of_ne hi
  have hδ : MeasurePreserving δ μ μ :=
    referencePlanar_measurePreserving_orientedTreeCoordinates (volume : Measure X) root z₀
      (fun i => G.dist i root) hr p (renormalizedAnchorParent_decreases G hc root) Q fwd
  let C₀ := ENNReal.ofReal (Ctest * ((C*(2 : ℝ)^h)^(q-S.toList.length) * A))
  let Vprod (z : I → X) := ∏ i, V i (z i)
  have hVp : Measurable Vprod :=
    Finset.measurable_prod Finset.univ (fun i _ => (hV i).comp (measurable_pi_apply i))
  calc
    _ ≤ ∫⁻ z, C₀ * Vprod (δ z) ∂μ := by
      apply lintegral_mono
      intro z
      let lift (i : Fin (r+1)) := referencePlanar_coherentTreeLift L root
        (fun i => G.dist i root) p (renormalizedAnchorParent_decreases G hc root) fwd (extend z) offset i
      let original (i : Fin (r+1)) := referenceUV_squareCellLift L (extend z i)
      let out := Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i))
        (fun i => pos (src i).1 (.inr (src i).2))
      let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) (fun i => (src i).1)
      let field (i : Fin (q+q+n)) := v i + lift (a.owner i)
      let T := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ
        (fun i => field (b i)) (fun i => field (w i))
      let test := referenceUV_liftSign (referenceUV_wrapImages L j (fun i => out i + lift (owner i))) *
        F (referenceUV_wrapReanchor L j (fun i => out i + lift (owner i)))
      have hquot (i : Fin (r+1)) : referenceUV_toSquareTorus L (lift i) =
          referenceUV_toSquareTorus L (original i) := by
        rw [referenceUV_squareCellLift_quotient, referencePlanar_coherentTreeLift_quotient]
      have heq := referencePlanar_torusHistory_wrappedTest_eq_of_quotientTranslations a ha hn e u S
        H.2.val L hL M (h-1) 1 χ ψ (fun i => v (b i)) (fun i => v (w i))
        j out (fun i => (src i).1) F original lift hquot
      have hcanon : referencePlanar_torusHistoryTest a e u S H.2.val L hL M (h-1) 1
          χ ψ f g pick src j F (shifted z) = test * referenceUV_markedDensity a id id e T u S H.2.val := by
        refine Eq.trans ?_ heq.symm
        have hf (i : Fin (q+q+n)) : shifted z (pick i).1 (.inl (pick i).2) = v i + original (a.owner i) := by
          simp only [shifted, v, original, hOwner]
        simp only [referencePlanar_torusHistoryTest, hf]
        have hout :
            Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i) + original (a.owner (Fin.natAdd (q+q) i)))
              (fun i : Fin q' => shifted z (src i).1 (.inr (src i).2)) =
              (fun i => out i + original (owner i)) := by
          funext i
          cases i <;> rfl
        rw [hout]
        rfl
      change ‖referencePlanar_torusHistoryTest a e u S H.2.val L hL M (h-1) 1
        χ ψ f g pick src j F (shifted z)‖ₑ ≤ C₀ * Vprod (δ z)
      rw [hcanon, enorm_mul]
      let D (i : I) := if fwd i then lift i.val + (offset i - lift (p i))
        else lift (p i) + (offset i - lift i.val)
      have hline (i : I) : D i = referenceUV_squareCellLift L (δ z i) := by
        have hz : extend z i.val = z i := by simp [extend, i.property]
        simpa only [hz] using referencePlanar_coherentTreeLift_line L root (fun i => G.dist i root)
          p (renormalizedAnchorParent_decreases G hc root) fwd (extend z) offset i
      have htest : ‖test‖ ≤ Ctest * ∏ i, referenceUV_steinerEdgeWeight κ (σ • D i) 0 := by
        have hb := referencePlanar_historyTest_weight_le_placedTree_of_torusInputs a H root f g pick hOwner
          src pos lift L σ κ hκ j F K hK hF
        dsimp only at hb
        have hout :
            Sum.elim (fun i : Fin n => v (Fin.natAdd (q+q) i) + lift (a.owner (Fin.natAdd (q+q) i)))
              (fun i : Fin q' => pos (src i).1 (.inr (src i).2) + lift (src i).1) =
              (fun i => out i + lift (owner i)) := by
          funext i
          cases i <;> rfl
        rw [hout] at hb
        simpa only [test, D, fwd, offset, p, k, ib, iw, G, S, b, w, v, Ctest, decide_eq_true_eq] using hb
      have hD := hgram L hL hL₁ M h a e u S H.2.val χ ψ
        (fun i => field (b i)) (fun i => field (w i))
      let Wprod := ∏ i, wt (δ z i)
      have hwt : ‖test‖ₑ ≤ ENNReal.ofReal Ctest * Wprod := by
        simp_rw [hline] at htest
        have hCtest : 0 ≤ Ctest := mul_nonneg hK (Finset.prod_nonneg fun _ _ => by
          unfold referenceUV_steinerWeight
          positivity)
        have he := ENNReal.ofReal_le_ofReal htest
        rw [ENNReal.ofReal_mul hCtest,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => by unfold referenceUV_steinerEdgeWeight; positivity)] at he
        rw [← ofReal_norm]
        exact he
      have hprod : Wprod * ‖contractionCovarianceProduct T H.2.val‖ₑ ≤ Vprod (δ z) := by
        have hcov : contractionCovarianceProduct T H.2.val =
            ∏ i : I, if χ (ib (k i)) = ψ (iw (k i)) then
              -referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i))) (D i) else 0 := by
          unfold T
          rw [referencePlanar_torusOccurrenceCovariance_singleShell]
          simpa only [D, field, b, w, S, G, p, k, ib, iw, offset, fwd, decide_eq_true_eq,
            GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex] using
            referencePlanar_historyLine_covarianceProduct a H root v lift (fun i l x =>
              if χ i = ψ l then -referenceDensityFiniteTorusShellKernel L hL M h (χ i) x else 0)
        rw [hcov, ← ofReal_norm, norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
        unfold Wprod Vprod
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod (fun i _ => mul_le_mul' le_rfl ?_)
        split_ifs
        · rw [norm_neg, ofReal_norm, hline]
        · simp only [norm_zero, ENNReal.ofReal_zero, zero_le]
      have hgram' : ‖referenceUV_markedDensity a id id e T u S H.2.val‖ₑ ≤
          ‖contractionCovarianceProduct T H.2.val‖ₑ *
            ENNReal.ofReal ((C*(2 : ℝ)^h)^(q-S.toList.length) * A) := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hD.trans_eq (mul_assoc _ _ _))
      refine (mul_le_mul' hwt hgram').trans ?_
      have hCtest : 0 ≤ Ctest := mul_nonneg hK (Finset.prod_nonneg fun _ _ => by
        unfold referenceUV_steinerWeight
        positivity)
      rw [show C₀ = ENNReal.ofReal Ctest *
          ENNReal.ofReal ((C*(2 : ℝ)^h)^(q-S.toList.length) * A) from ENNReal.ofReal_mul hCtest]
      calc
        _ = (ENNReal.ofReal Ctest * ENNReal.ofReal ((C*(2 : ℝ)^h)^(q-S.toList.length) * A)) *
            (Wprod * ‖contractionCovarianceProduct T H.2.val‖ₑ) := by ring
        _ ≤ _ := mul_le_mul' le_rfl hprod
    _ ≤ _ := by
      change (∫⁻ z, C₀ * (Vprod ∘ δ) z ∂μ) ≤ _
      rw [lintegral_const_mul _ (hVp.comp hδ.measurable)]
      simp only [Function.comp_apply]
      rw [hδ.lintegral_comp hVp]
      change C₀ * (∫⁻ z, ∏ i, V i (z i) ∂μ) ≤ _
      rw [referencePlanar_lintegral_pi_prod _ _ hV]
      apply mul_le_mul' le_rfl
      apply Finset.prod_le_prod
      intro i _
      exact hmass L hL M h (χ (ib (k i))) κ σ hh hstop hκ hκ₀ hσ.le hσs

end TiltedIsing.Impl.RG
