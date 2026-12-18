-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarRestoredHistoryPair
public import TiltedIsing.Impl.RG.ReferencePlanarScaledShellMass
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import TiltedIsing.Impl.RG.ReferencePlanarTreeCoordinates
import TiltedIsing.Impl.RG.ReferencePlanarCommonGram
import TiltedIsing.Impl.RG.ReferencePlanarResidualScale
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-! # Uniform mass of pinned torus shell histories

For the local-part comparison, the BBF history readout
on the antiperiodic reference torus has a bound independent of the
incoming positions and of the torus side above the stopping scale.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem shellKernel_enorm_eq_of_quotient
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool)
    (x y : ℝ × ℝ) (hy : referenceUV_toSquareTorus L y = referenceUV_toSquareTorus L x) :
    ‖referenceDensityFiniteTorusShellKernel L hL M h ω y‖ₑ =
      ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ₑ := by
  rw [referenceUV_add_image_of_quotient_eq L x y hy]
  change ‖referenceDensityFiniteTorusShellKernel L hL M h ω
    (x + (L * _, L * _))‖ₑ = _
  rw [referenceTorus_finiteShell_add_image, enorm_mul]
  unfold referenceDensityTorusImageSign
  split <;> simp

private theorem torusMarkedDensity_gram_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (M : ℕ) (h : ℤ) {r q n d : ℕ}
      (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
      (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
      (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
      (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ),
      let T := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ x y
      ‖referenceUV_markedDensity a id id e T u S H‖ ≤
        ‖contractionCovarianceProduct T H‖ * (C * (2 : ℝ)^h)^(q-S.toList.length) *
          ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ := by
  obtain ⟨C, hC, hgram⟩ := referencePlanar_torus_common_unit_gram
  refine ⟨C, hC, ?_⟩
  intro L hL hL₁ M h r q n d a e u S H χ ψ x y T
  obtain ⟨U, V, _, _, hU, hV, _, _, hT, _⟩ := hgram L hL hL₁ M h q χ ψ x y
  let D : Matrix (Fin q) (Fin q) ℂ := fun i k => ⟪U i, V k⟫_ℂ
  let γ := C * (2 : ℝ)^h
  let J (A : Matrix (Fin q) (Fin q) ℂ) :=
    ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex A t H).det
  have hTD : (γ : ℂ) • D = T := Matrix.ext fun i k => (hT i k).symm
  have hJ : ‖J D‖ ≤ 1 := by
    refine (firstTreeResidualIntegral_le S a.blackVertex a.whiteVertex U V H).trans ?_
    unfold firstTreeResidualGramWeight
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hU _))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hV _))
  have hγ : 0 ≤ γ := mul_nonneg hC.le (by positivity)
  have hres : ‖J T‖ ≤ γ ^ (q-S.toList.length) := by
    rw [← hTD]
    change ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex ((γ : ℂ) • D) t H).det‖ ≤ _
    rw [referencePlanar_residualIntegral_smul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hγ]
    exact mul_le_of_le_one_right (pow_nonneg hγ _) hJ
  have hwick : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε, firstTree_unitSign_norm]
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
    norm_mul, hwick, firstTree_unitSign_norm, mul_one, one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hres (norm_nonneg _)) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- With a bounded output test, the integral of the absolute pinned BBF
density pays the shell mass for every tree edge and the Gram scale for
every uncontracted pair. The incoming positions are arbitrary lifts. -/
theorem referencePlanar_torusHistory_pinned_absMass_le
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
      (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
      (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ),
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h →
      ∀ (χ ψ : Fin q → Bool)
      (f g : Fin (r+1) → ℕ) (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)),
      (∀ k, a.owner k = (pick k).1) →
      ∀ (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
      (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (K : ℝ), 0 ≤ K →
      (∀ x, ‖F x‖ ≤ K) →
      ∀ (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
      (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L),
      let I := {i : Fin (r+1) // i ≠ root}
      let extend (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1)) :=
        if hi : i ≠ root then z ⟨i, hi⟩ else z₀
      let shifted (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1))
          (k : Fin (f i) ⊕ Fin (g i)) := pos i k + referenceUV_squareCellLift L (extend z i)
      let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
      (∫⁻ z, ‖referencePlanar_torusHistoryTest a e u H.1.val H.2.val L hL M (h-1) 1
        χ ψ f g pick src j F (shifted z)‖ₑ
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))) ≤
        ENNReal.ofReal (K * ((C*(2 : ℝ)^h)^(q-H.1.val.toList.length) * A)) *
          ∏ _ : I, ENNReal.ofReal (B * (2 : ℝ)^(-h)) := by
  classical
  obtain ⟨C, hC, hgram⟩ := torusMarkedDensity_gram_le
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := referencePlanar_finiteShell_scaledHaarMass cstar hcstar
  refine ⟨C, B, hC, hB, ?_⟩
  intro r q n q' d a e u H L _ hL M h hL₁ hh hstop χ ψ f g pick hOwner src j F K hK hF
    pos root z₀ I extend shifted A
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
  let V (i : I) (x : X) :=
    ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i))) (referenceUV_squareCellLift L x)‖ₑ
  have hV (i : I) : Measurable (V i) := by
    have hcont : Continuous (referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i)))) := by
      unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
      fun_prop
    exact hcont.measurable.enorm.comp (referenceUV_squareCellLift_measurable L)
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
  let C₀ := ENNReal.ofReal (K * ((C*(2 : ℝ)^h)^(q-S.toList.length) * A))
  let Vprod (z : I → X) := ∏ i, V i (z i)
  have hVp : Measurable Vprod :=
    Finset.measurable_prod Finset.univ (fun i _ => (hV i).comp (measurable_pi_apply i))
  calc
    _ ≤ ∫⁻ z, C₀ * Vprod (δ z) ∂μ := by
      apply lintegral_mono
      intro z
      let lift (i : Fin (r+1)) := referenceUV_squareCellLift L (extend z i)
      let field (i : Fin (q+q+n)) := v i + lift (a.owner i)
      let out := Sum.elim (fun i : Fin n => field (Fin.natAdd (q+q) i))
        (fun i => shifted z (src i).1 (.inr (src i).2))
      let T := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ
        (fun i => field (b i)) (fun i => field (w i))
      have hf (i : Fin (q+q+n)) : shifted z (pick i).1 (.inl (pick i).2) = field i := by
        simp only [shifted, field, v, lift, hOwner]
      simp only [referencePlanar_torusHistoryTest, hf]
      change ‖(referenceUV_liftSign (referenceUV_wrapImages L j out) *
          F (referenceUV_wrapReanchor L j out)) * referenceUV_markedDensity a id id e T u S H.2.val‖ₑ ≤ _
      rw [enorm_mul, enorm_mul, referenceUV_liftSign_enorm, one_mul]
      have hD := hgram L hL hL₁ M h a e u S H.2.val χ ψ
        (fun i => field (b i)) (fun i => field (w i))
      have hprod : ‖contractionCovarianceProduct T H.2.val‖ₑ ≤ Vprod (δ z) := by
        let D (i : I) := if fwd i then lift i.val + (offset i - lift (p i))
          else lift (p i) + (offset i - lift i.val)
        have he (i : I) : referenceUV_toSquareTorus L (D i) = δ z i := by
          have hi : extend z i.val = z i := by simp [extend, i.property]
          have hadd (x y : ℝ × ℝ) : referenceUV_toSquareTorus L (x+y) =
              referenceUV_toSquareTorus L x + referenceUV_toSquareTorus L y := rfl
          have hsub (x y : ℝ × ℝ) : referenceUV_toSquareTorus L (x-y) =
              referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y := rfl
          cases hfwd : fwd i <;>
            simp [D, δ, hfwd, lift, Q, hadd, hsub, referenceUV_squareCellLift_quotient, hi]
        have hline : contractionCovarianceProduct T H.2.val =
            ∏ i : I, if χ (ib (k i)) = ψ (iw (k i)) then
              -referenceDensityFiniteTorusShellKernel L hL M h (χ (ib (k i))) (D i) else 0 := by
          unfold T
          rw [referencePlanar_torusOccurrenceCovariance_singleShell]
          simpa only [D, field, b, w, S, G, p, k, ib, iw, offset, fwd, decide_eq_true_eq,
            GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex] using
            referencePlanar_historyLine_covarianceProduct a H root v lift (fun i l x =>
              if χ i = ψ l then -referenceDensityFiniteTorusShellKernel L hL M h (χ i) x else 0)
        rw [hline, ← ofReal_norm, norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
        apply Finset.prod_le_prod
        intro i _
        split_ifs
        · rw [norm_neg, ofReal_norm]
          exact (shellKernel_enorm_eq_of_quotient L hL M h _ _ _
            ((he i).trans (referenceUV_squareCellLift_quotient L (δ z i)).symm)).le
        · simpa only [norm_zero, ENNReal.ofReal_zero] using (zero_le : 0 ≤ V i (δ z i))
      calc
        _ ≤ ENNReal.ofReal K * (‖contractionCovarianceProduct T H.2.val‖ₑ *
              ENNReal.ofReal ((C*(2 : ℝ)^h)^(q-S.toList.length) * A)) := by
          apply mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hF _))
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hD.trans_eq (mul_assoc _ _ _))
        _ ≤ _ := by
          dsimp only [C₀]
          rw [ENNReal.ofReal_mul hK, mul_comm ‖contractionCovarianceProduct T H.2.val‖ₑ, ← mul_assoc]
          exact mul_le_mul' le_rfl hprod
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
      simpa [V, referenceUV_steinerEdgeWeight] using
        hmass L hL M h (χ (ib (k i))) 0 0 hh hstop le_rfl hκ₀.le le_rfl (by positivity)

end TiltedIsing.Impl.RG
