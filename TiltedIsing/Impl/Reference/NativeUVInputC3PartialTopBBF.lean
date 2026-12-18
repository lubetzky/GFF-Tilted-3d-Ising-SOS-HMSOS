-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PartialTopTree
import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubble
import Mathlib.Tactic

/-! # Integrated labelled BBF histories of the C.3 partial top shell -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem partialTop_norm_neg (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    ‖nativeUVC3TopShellKernel L hL top M ω (-x)‖ =
      ‖nativeUVC3TopShellKernel L hL top M ω x‖ := by
  rw [← nativeUVC3TopSpatialBand_top_eq_shell, ← nativeUVC3TopSpatialBand_top_eq_shell]
  have h₀ := nativeUVC3TopSpatialBand_quarterTurn L hL top M M ω x
  have h₁ := nativeUVC3TopSpatialBand_quarterTurn L hL top M M ω (x.2,-x.1)
  have he : (-x.1,-x.2) = -x := rfl
  rw [he] at h₁
  rw [h₁, ← mul_assoc] at h₀
  have hi : -(if ω then Complex.I else -Complex.I) * -(if ω then Complex.I else -Complex.I) =
      (-1 : ℂ) := by cases ω <;> simp [Complex.I_mul_I]
  rw [hi, neg_one_mul] at h₀
  rw [← norm_neg (nativeUVC3TopSpatialBand L hL top M M ω (-x)), h₀]

/-- The partial top shell pays one weighted Haar edge for every selected
line of a compatible labelled history, with all source and field slots
kept in the same pinned geometry. -/
theorem nativeUVC3TopShellHistory_integral_le
    {n m : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (B W : Fin m → Σ i, I i) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun j => (B j).1) (fun j => (W j).1))
    (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    let C := fun c => nativeUVC3TopOccurrenceCovariance L hL top M M χ ψ
      (fun j => R c (B j).1 (B j).2) (fun j => R c (W j).1 (W j).2)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        ‖contractionCovarianceProduct (C c) H.val‖ₑ
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ *
          ∏ k : Fin S.toList.length, ∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M
            (χ (jetKernelOneStepHistoryBlackEmbedding H.val k)) κ z ∂volume) := by
  classical
  intro G R C
  let V := {v : Fin (n+1) // v ≠ root}
  let T := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let hT : T.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent T hT root
  let e := jetKernelOneStepParentLineIndex S hS root
  let A (i : V) := jetKernelOneStepHistoryBlackEmbedding H.val (e i)
  let D (i : V) := jetKernelOneStepHistoryWhiteEmbedding H.val (e i)
  have hr (i : Fin (n+1)) (hi : i ≠ root) : T.dist root root < T.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hT.pos_dist_of_ne hi
  have hk (i : V) : ∃ (a : I (p i)) (b : I i.val), ∀ c,
      ‖(C c) (A i) (D i)‖ₑ ≤
        ‖nativeUVC3TopShellKernel L hL top M (χ (A i))
          (R c i.val b - R c (p i) a)‖ₑ := by
    have hv : s((B (A i)).1, (W (D i)).1) = s(i.val, p i) :=
      jetKernelOneStep_parent_line_endpoints S hS root _ _ H i
    have hc (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) :
        ‖(C c) (A i) (D i)‖ₑ ≤
          ‖nativeUVC3TopShellKernel L hL top M (χ (A i))
            (R c (B (A i)).1 (B (A i)).2 - R c (W (D i)).1 (W (D i)).2)‖ₑ := by
      unfold C nativeUVC3TopOccurrenceCovariance
      simp only [Matrix.of_apply, nativeUVC3TopSpatialBand_top_eq_shell]
      split
      · simp only [enorm_neg, le_refl]
      · simp
    rcases Sym2.eq_iff.mp hv with ⟨hb,hw⟩ | ⟨hb,hw⟩
    · refine ⟨hw ▸ (W (D i)).2, hb ▸ (B (A i)).2, fun c => (hc c).trans_eq ?_⟩
      generalize heB : B (A i) = B0 at hb ⊢
      generalize heW : W (D i) = W0 at hw ⊢
      rcases B0 with ⟨v,b⟩
      rcases W0 with ⟨u,a⟩
      dsimp only at hb hw
      subst v
      subst u
      rfl
    · refine ⟨hb ▸ (B (A i)).2, hw ▸ (W (D i)).2, fun c => (hc c).trans_eq ?_⟩
      generalize heB : B (A i) = B0 at hb ⊢
      generalize heW : W (D i) = W0 at hw ⊢
      rcases B0 with ⟨u,a⟩
      rcases W0 with ⟨v,b⟩
      dsimp only at hb hw
      subst v
      subst u
      simp only [← ofReal_norm]
      congr 1
      rw [← neg_sub, partialTop_norm_neg L hL top M]
  choose a b hab using hk
  have ht := nativeUVC3TopShellTree_integral_le L hL top M κ hκ root (fun i => T.dist i root)
    hr p (renormalizedAnchorParent_decreases T hT root) a b (fun i => χ (A i)) keep μ
  rw [Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M (χ (jetKernelOneStepHistoryBlackEmbedding H.val k)) κ z ∂volume)] at ht
  refine le_trans ?_ ht
  apply lintegral_mono
  intro c
  refine mul_le_mul' le_rfl ?_
  rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [← Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ENNReal.ofReal ‖C c (jetKernelOneStepHistoryBlackEmbedding H.val k)
      (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖)]
  exact Finset.prod_le_prod fun i _ => by simpa only [A, D, ofReal_norm] using hab i c

/-- The absolute integrated marked coefficient of the partial top shell
is bounded by the compatible histories with a Haar line mass per tree
edge and a Gram factor per residual pair. -/
theorem nativeUVC3TopShellBBF_integral_le
    {n m d t : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J] [Nonempty J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M : ℕ) (κ : ℝ) (hκ : 0 ≤ κ)
    (root : Fin (n+1)) (B W : Fin m → Σ i, I i) (χ ψ : Fin m → Bool)
    (A : GaussianOccurrenceFamily (Fin (n+1)) (m+m+t))
    (hB : A.blackVertex = fun j => (B j).1) (hW : A.whiteVertex = fun j => (W j).1)
    (E : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (keep : J → Σ i, I i) (μ : ∀ i, Measure (I i → ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)] (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ η) :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    let C := fun c => nativeUVC3TopOccurrenceCovariance L hL top M M χ ψ
      (fun j => R c (B j).1 (B j).2) (fun j => R c (W j).1 (W j).2)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ₑ
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList
        A.blackVertex A.whiteVertex,
        ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
          ((volume : Measure G) Set.univ * η^n)) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^(M+1))^(m-n) *
            ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t E)‖) := by
  classical
  intro G R C
  let X := (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)
  let ν := (Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)
  let g := fun (c : X) => referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2)
  let AΓ := fun (k : ℕ) => (1000 * (2 : ℝ)^(M+1))^(m-k) *
    ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t E)‖
  have hn (k : ℕ) : 0 ≤ AΓ k := by unfold AΓ; positivity
  have hR (i : Fin (n+1)) : Measurable (fun c : X => R c i) :=
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hg : Measurable g := (referenceUV_torusSteinerWeight_measurable L κ).comp
    (Measurable.of_eval fun j => (measurable_pi_apply (keep j).2).comp (hR (keep j).1))
  have hC (i j : Fin m) : Measurable (fun c : X => C c i j) := by
    unfold C nativeUVC3TopOccurrenceCovariance
    simp only [Matrix.of_apply, nativeUVC3TopSpatialBand_top_eq_shell]
    split
    · have hk : Continuous (nativeUVC3TopShellKernel L hL top M (χ i)) := by
        unfold nativeUVC3TopShellKernel referenceDensityTorusRawFourierPhase
        fun_prop
      exact (hk.measurable.comp (((measurable_pi_apply (B i).2).comp (hR (B i).1)).sub
        ((measurable_pi_apply (W j).2).comp (hR (W j).1)))).neg
    · exact measurable_const
  let Q (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
      (c : X) := g c * ‖contractionCovarianceProduct (C c) H‖ₑ
  have hQ (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length) :
      Measurable (Q S H) := by
    unfold Q
    simp_rw [jetKernelOneStep_history_covariance_prod]
    exact hg.mul ((Finset.measurable_prod _ fun k _ => hC _ _).enorm)
  have hdom (c : X) : g c * ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ₑ ≤
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        Q S H c * ENNReal.ofReal (AΓ S.toList.length) := by
    have hp := nativeUVC3TopShellMarkedCoefficient_le L hL hL₁ top M χ ψ
      (fun j => R c (B j).1 (B j).2) (fun j => R c (W j).1 (W j).2) A E u
    change ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ ≤ _ at hp
    have hnon (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length) :
        0 ≤ ‖contractionCovarianceProduct (C c) H‖ * AΓ S.toList.length :=
      mul_nonneg (norm_nonneg _) (hn _)
    have hZ : ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ ≤
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
          ‖contractionCovarianceProduct (C c) H‖ * AΓ S.toList.length := by
      simpa only [mul_assoc, AΓ] using hp
    have he := ENNReal.ofReal_le_ofReal hZ
    rw [ofReal_norm, ENNReal.ofReal_sum_of_nonneg
      (fun S _ => Finset.sum_nonneg fun H _ => hnon S H)] at he
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun H _ => hnon _ H),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] at he
    calc
      _ ≤ g c * ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex, ‖contractionCovarianceProduct (C c) H‖ₑ *
            ENNReal.ofReal (AΓ S.toList.length) := mul_le_mul' le_rfl he
      _ = _ := by simp only [Finset.mul_sum, Q, mul_assoc]
  let P (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
      (c : X) := Q S H c * ENNReal.ofReal (AΓ S.toList.length)
  let hP (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length) :
      Measurable (P S H) := (hQ S H).mul measurable_const
  let Wt (S : Finset (ForestPair (Fin (n+1)))) (c : X) :=
    ∑ H ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex, P S H c
  have hWt (S : Finset (ForestPair (Fin (n+1)))) : Measurable (Wt S) :=
    Finset.measurable_sum _ (fun H _ => hP S H)
  refine (lintegral_mono hdom).trans ?_
  change (∫⁻ c, ∑ S ∈ wickSpanningTrees, Wt S c ∂ν) ≤ _
  rw [lintegral_finsetSum _ (fun S _ => hWt S)]
  refine Finset.sum_le_sum fun S hS => ?_
  unfold Wt
  rw [lintegral_finsetSum _ (fun H _ => hP S H)]
  refine Finset.sum_le_sum fun H hH => ?_
  have hc : S.toList.length = n := by
    have hs := wickSpanningTrees_card hS
    simpa using hs
  unfold P
  rw [lintegral_mul_const _ (hQ S H)]
  refine mul_le_mul' ?_ (le_of_eq (congrArg (ENNReal.ofReal ∘ AΓ) hc))
  have hH' : H ∈ compatibleContractionHistories S.toList (fun j => (B j).1) (fun j => (W j).1) := by
    rwa [← hB, ← hW]
  let H' : JetKernelOneStepCompatibleHistories S.toList (fun j => (B j).1) (fun j => (W j).1) :=
    ⟨H,hH'⟩
  apply (nativeUVC3TopShellHistory_integral_le L hL top M κ hκ root S hS B W χ ψ H' keep μ).trans
  have hm : (∏ k : Fin S.toList.length, ∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M
      (χ (jetKernelOneStepHistoryBlackEmbedding H k)) κ z ∂volume) ≤ η^n := by
    refine (Finset.prod_le_prod fun _ _ => hη _).trans_eq ?_
    simp [hc]
  gcongr

end TiltedIsing.Impl.Reference
