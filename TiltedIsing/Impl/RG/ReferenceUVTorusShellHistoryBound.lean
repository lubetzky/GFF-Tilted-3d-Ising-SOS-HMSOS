-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusBBFPushforward
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import Mathlib.Tactic

/-! # The spatial bound of one compatible contraction history -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The BBF history joins specified slots of its parent and child blocks.
After Haar restoration and the test, its spatial cost is one shell
mass per tree edge and one pinned variation per incoming block. -/
theorem referenceUV_torusShellHistory_integral_le
    {n m : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (hM : h ≤ M)
    (κ : ℝ) (hκ : 0 ≤ κ) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (B W : Fin m → Σ i, I i) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun j => (B j).1) (fun j => (W j).1))
    (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    let C := fun c => referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ
      (fun j => R c (B j).1 (B j).2) (fun j => R c (W j).1 (W j).2)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        ‖contractionCovarianceProduct (C c) H.val‖ₑ
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ *
          ∏ k : Fin S.toList.length, ∫⁻ z, referenceUV_torusShellEdgeMass L hL M h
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
        ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (A i))
          (R c i.val b - R c (p i) a)‖ₑ := by
    have hv : s((B (A i)).1, (W (D i)).1) = s(i.val, p i) :=
      jetKernelOneStep_parent_line_endpoints S hS root _ _ H i
    have hc (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) :
        ‖(C c) (A i) (D i)‖ₑ ≤
          ‖referenceDensityFiniteTorusShellKernel L hL M h (χ (A i))
            (R c (B (A i)).1 (B (A i)).2 - R c (W (D i)).1 (W (D i)).2)‖ₑ := by
      unfold C referenceUV_torusOccurrenceCovariance
      simp only [Matrix.of_apply]
      split
      · have hs : h - 1 + 1 = h := by omega
        simp [referenceUV_spatialBand, hs, enorm_neg]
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
      rw [← neg_sub, referenceUV_finiteShell_norm_neg L hL M h hM]
  choose a b hab using hk
  have ht := referenceUV_torusShellTree_integral_le L hL M h κ hκ root (fun i => T.dist i root)
    hr p (renormalizedAnchorParent_decreases T hT root) a b (fun i => χ (A i)) keep μ
  rw [Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ∫⁻ z, referenceUV_torusShellEdgeMass L hL M h (χ (jetKernelOneStepHistoryBlackEmbedding H.val k)) κ z ∂volume)] at ht
  refine le_trans ?_ ht
  apply lintegral_mono
  intro c
  refine mul_le_mul' le_rfl ?_
  rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [← Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ENNReal.ofReal ‖C c (jetKernelOneStepHistoryBlackEmbedding H.val k)
      (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖)]
  exact Finset.prod_le_prod' fun i _ => by simpa only [A, D, ofReal_norm] using hab i c

end TiltedIsing.Impl.RG
