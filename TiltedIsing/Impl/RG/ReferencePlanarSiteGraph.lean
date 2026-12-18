-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLineValues
public import TiltedIsing.Impl.RG.ReferencePlanarCoefficientTransfer
public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryAssignmentCount
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
public import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import Mathlib.Tactic

/-! # The crude marked-tree bound and the site graph of a retained selection

This module works at fixed order and cutoff. Two combinatorial inputs of the
all-site torus density bound:

* `referencePlanar_markedTree_enorm_le`: each marked BBF term is bounded by its tree
 covariances times a constant: the two signs are units, the interpolation weights lie in
 `[0, 1]`, and the residual determinant is bounded by Leibniz's formula
 (`Matrix.det_le`). No Gram–Hadamard bound is needed at fixed order.
* `referencePlanar_lineEnds_connected`: the potential lines (joining the two sites of each
 coupling insertion) together with the tree lines of a compatible history (joining a site
 of each endpoint block of each BBF tree edge) form a connected graph on the sites.
-/

public section

open MeasureTheory Filter Topology Set Function
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem unitSign_enorm (ε : ℤˣ) : ‖((ε : ℤ) : ℂ)‖ₑ = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- Forest interpolation weights lie in `[0, 1]`. -/
theorem referencePlanar_forestInterpolation_norm_le {V : Type*} (G : SimpleGraph V)
    (hs : Sym2 V → ℝ) (i j : V) : ‖forestInterpolation G hs i j‖ ≤ 1 := by
  classical
  unfold forestInterpolation
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
    (f := fun t => forestThresholdMatrix G hs t i j) (fun t _ => by
      unfold forestThresholdMatrix; split_ifs <;> simp)
  simpa using h

/-- **The crude marked-tree bound.** If every covariance entry is at most `β`, each marked
BBF term is at most its probe coordinate times `k'! β^{k'}` (`k'` the residual size) times
the product of its tree covariances. -/
theorem referencePlanar_markedTree_enorm_le {V : Type*} [Fintype V] [LinearOrder V] {k d t : ℕ}
    (a : GaussianOccurrenceFamily V (k + k + t)) (e : Fin t → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (C : Matrix (Fin k) (Fin k) ℂ) (β : ℝ)
    (hβ : ∀ i j, ‖C i j‖ ≤ β) :
    ‖gaussianMarkedTreeCoefficient a id id e C u‖ₑ ≤
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
            ENNReal.ofReal ((k - S.toList.length).factorial * β ^ (k - S.toList.length)) *
            ∏ l, ‖C (jetKernelOneStepHistoryBlackEmbedding h l)
              (jetKernelOneStepHistoryWhiteEmbedding h l)‖ₑ := by
  unfold gaussianMarkedTreeCoefficient
  simp only [Matrix.submatrix_id_id]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => (enorm_sum_le _ _).trans
    (Finset.sum_le_sum fun h _ => ?_))
  set k' := k - S.toList.length
  have hdet : ∀ s' : S → ℝ, ‖(wickResidualMatrix S a.blackVertex a.whiteVertex C s' h).det‖ ≤
      k'.factorial * β ^ k' := by
    intro s'
    have hx := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
      (A := wickResidualMatrix S a.blackVertex a.whiteVertex C s' h) (x := β) (fun i j => by
        simp only [NormedField.toAbsoluteValue_apply, wickResidualMatrix]
        rw [norm_mul, Complex.norm_real]
        calc _ ≤ 1 * β := mul_le_mul (referencePlanar_forestInterpolation_norm_le _ _ _ _)
              (hβ _ _) (norm_nonneg _) zero_le_one
          _ = β := one_mul β)
    simp only [NormedField.toAbsoluteValue_apply, Fintype.card_fin, nsmul_eq_mul] at hx
    exact hx
  have hI : ‖∫ s' in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s' h).det‖ ≤ k'.factorial * β ^ k' := by
    have hvol : (volume : Measure (S → ℝ)) (Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1)) = 1 := by
      rw [Real.volume_Icc_pi]; simp
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) (by rw [hvol]; exact ENNReal.one_lt_top)
      (fun s' _ => hdet s')
    rwa [Measure.real, hvol, ENNReal.toReal_one, mul_one] at h1
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  rw [LinearMap.map_smul, smul_eq_mul, enorm_mul, enorm_mul, enorm_mul, enorm_mul, hε,
    unitSign_enorm, unitSign_enorm, jetKernelOneStep_history_covariance_prod, one_mul, one_mul]
  have hprod : ‖∏ l, C (jetKernelOneStepHistoryBlackEmbedding h l)
      (jetKernelOneStepHistoryWhiteEmbedding h l)‖ₑ =
      ∏ l, ‖C (jetKernelOneStepHistoryBlackEmbedding h l)
        (jetKernelOneStepHistoryWhiteEmbedding h l)‖ₑ := by
    simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
  rw [hprod, ← ofReal_norm (∫ _ in _, _)]
  calc _ ≤ (∏ l, ‖C (jetKernelOneStepHistoryBlackEmbedding h l)
          (jetKernelOneStepHistoryWhiteEmbedding h l)‖ₑ) *
            ENNReal.ofReal (k'.factorial * β ^ k') *
          ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ := by
        gcongr
    _ = _ := by ring

/-! ### Sites, blocks and lines -/

/-- The block of a site: coupling insertion `c` owns the sites `2c, 2c+1`, the source `i`
owns the site `2r+i` (block `r+i`). -/
@[expose] def referencePlanar_siteBlock {r q : ℕ} (σ : Fin (2*r+q)) : Fin (r+q) :=
  if h : σ.val < 2*r then ⟨σ.val / 2, by omega⟩ else ⟨σ.val - r, by have := σ.isLt; omega⟩

theorem referencePlanar_siteBlock_bareSite {r q : ℕ}
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) :
    referencePlanar_siteBlock (referenceUV_bareSite z) = z.1 := by
  obtain ⟨i, j⟩ := z
  have hj := j.isLt
  have hi := i.isLt
  apply Fin.ext
  by_cases h : i.val < r
  · have hs : (referenceUV_bareSite
        (⟨i, j⟩ : JetKernelOneStepInputSlots (referenceUV_bareDegree r q))).val =
        2 * i.val + j.val / 2 := by simp [referenceUV_bareSite, h]
    have hj4 : j.val < 4 := by simpa [referenceUV_bareDegree, h] using hj
    simp only [referencePlanar_siteBlock, hs]
    split_ifs <;> dsimp only <;> omega
  · have hs : (referenceUV_bareSite
        (⟨i, j⟩ : JetKernelOneStepInputSlots (referenceUV_bareDegree r q))).val =
        r + i.val := by simp [referenceUV_bareSite, h]
    simp only [referencePlanar_siteBlock, hs]
    split_ifs <;> dsimp only <;> omega

/-- The lines of a selection term: the potential line of each coupling insertion, then the
tree lines of a contraction history, each joining the sites of its two occurrences. -/
@[expose] def referencePlanar_lineEnds {r q k m : ℕ} (bs ws : Fin k → Fin (2*r+q))
    (hb hw : Fin m → Fin k) : Fin r ⊕ Fin m → Fin (2*r+q) × Fin (2*r+q) :=
  Sum.elim (fun c => (referenceUV_barePair c 0, referenceUV_barePair c 1))
    (fun l => (bs (hb l), ws (hw l)))

/-- **The site graph is connected.** The potential lines join the two sites of each
coupling block; a compatible history over a spanning tree of the blocks joins, for each
tree edge, a site of each endpoint block. -/
theorem referencePlanar_lineEnds_connected {r q k : ℕ} [Nonempty (Fin (r+q))]
    (bv wv : Fin k → Fin (r+q)) (bs ws : Fin k → Fin (2*r+q))
    (hbs : ∀ i, referencePlanar_siteBlock (bs i) = bv i)
    (hws : ∀ i, referencePlanar_siteBlock (ws i) = wv i)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory k S.toList.length)
    (hh : ContractionHistoryCompatible S.toList bv wv h) :
    (SimpleGraph.fromRel fun σ τ => ∃ l, referencePlanar_lineEnds bs ws
      (jetKernelOneStepHistoryBlackEmbedding h) (jetKernelOneStepHistoryWhiteEmbedding h) l =
        (σ, τ)).Connected := by
  classical
  set Γ := SimpleGraph.fromRel fun σ τ => ∃ l, referencePlanar_lineEnds bs ws
      (jetKernelOneStepHistoryBlackEmbedding h) (jetKernelOneStepHistoryWhiteEmbedding h) l =
        (σ, τ) with hΓ
  have hadjL : ∀ l σ τ, referencePlanar_lineEnds bs ws (jetKernelOneStepHistoryBlackEmbedding h)
      (jetKernelOneStepHistoryWhiteEmbedding h) l = (σ, τ) → σ ≠ τ → Γ.Adj σ τ :=
    fun l σ τ hl hne => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨l, hl⟩⟩
  have hint : ∀ σ τ : Fin (2*r+q),
      referencePlanar_siteBlock σ = referencePlanar_siteBlock τ → Γ.Reachable σ τ := by
    intro σ τ hb
    by_cases hst : σ = τ
    · exact hst ▸ SimpleGraph.Reachable.refl _
    have hσ := σ.isLt
    have hτ := τ.isLt
    have hne : σ.val ≠ τ.val := fun h => hst (Fin.ext h)
    unfold referencePlanar_siteBlock at hb
    split_ifs at hb with h1 h2 h2
    · have hv : σ.val / 2 = τ.val / 2 := by simpa using congrArg Fin.val hb
      let c : Fin r := ⟨σ.val / 2, by omega⟩
      by_cases hσe : σ.val % 2 = 0
      · have e1 : referenceUV_barePair (q := q) c 0 = σ :=
          Fin.ext (by simp [referenceUV_barePair, c]; omega)
        have e2 : referenceUV_barePair (q := q) c 1 = τ :=
          Fin.ext (by simp [referenceUV_barePair, c]; omega)
        exact (hadjL (Sum.inl c) σ τ (by simp [referencePlanar_lineEnds, e1, e2]) hst).reachable
      · have e1 : referenceUV_barePair (q := q) c 0 = τ :=
          Fin.ext (by simp [referenceUV_barePair, c]; omega)
        have e2 : referenceUV_barePair (q := q) c 1 = σ :=
          Fin.ext (by simp [referenceUV_barePair, c]; omega)
        exact (hadjL (Sum.inl c) τ σ (by simp [referencePlanar_lineEnds, e1, e2])
          (Ne.symm hst)).reachable.symm
    · have := congrArg Fin.val hb; simp at this; omega
    · have := congrArg Fin.val hb; simp at this; omega
    · have := congrArg Fin.val hb; simp at this; omega
  have hT := (wickSpanningTrees_isTree hS).connected
  set T := forestEdgeSetGraph (fun e : ForestPair (Fin (r+q)) => e.1.1) (fun e => e.1.2) S
  have hedge : ∀ u v, T.Adj u v → ∃ l : Fin S.toList.length,
      s(bv (jetKernelOneStepHistoryBlackEmbedding h l),
        wv (jetKernelOneStepHistoryWhiteEmbedding h l)) = s(u, v) := by
    intro u v huv
    have he : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    rw [forestEdgeSetGraph_edgeFinset] at he
    obtain ⟨e, heS, hee⟩ := Finset.mem_image.mp he
    obtain ⟨l, hl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr heS)
    refine ⟨l, ?_⟩
    rw [jetKernelOneStep_history_embedding_endpoints S.toList bv wv h hh l, hl]
    exact hee
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have hpos : 0 < 2*r+q := by have := v₀.isLt; omega
  let σ₀ : Fin (2*r+q) := ⟨0, hpos⟩
  let P : Fin (r+q) → Prop := fun v => ∀ σ, referencePlanar_siteBlock σ = v → Γ.Reachable σ σ₀
  have hP0 : P (referencePlanar_siteBlock σ₀) := fun σ hσ => hint σ σ₀ hσ
  have hstep : ∀ u v, T.Adj u v → P v → P u := by
    intro u v huv hv σ hσ
    obtain ⟨l, hl⟩ := hedge u v huv
    have hl' : referencePlanar_lineEnds bs ws (jetKernelOneStepHistoryBlackEmbedding h)
        (jetKernelOneStepHistoryWhiteEmbedding h) (Sum.inr l) =
          (bs (jetKernelOneStepHistoryBlackEmbedding h l),
            ws (jetKernelOneStepHistoryWhiteEmbedding h l)) := rfl
    rcases Sym2.eq_iff.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hbσ := (hbs (jetKernelOneStepHistoryBlackEmbedding h l)).trans h1
      have hwτ := (hws (jetKernelOneStepHistoryWhiteEmbedding h l)).trans h2
      have hne : bs (jetKernelOneStepHistoryBlackEmbedding h l) ≠
          ws (jetKernelOneStepHistoryWhiteEmbedding h l) := fun he =>
        huv.ne (hbσ.symm.trans (he ▸ hwτ))
      exact (hint σ _ (hσ.trans hbσ.symm)).trans
        ((hadjL _ _ _ hl' hne).reachable.trans (hv _ hwτ))
    · have hbσ := (hbs (jetKernelOneStepHistoryBlackEmbedding h l)).trans h1
      have hwτ := (hws (jetKernelOneStepHistoryWhiteEmbedding h l)).trans h2
      have hne : bs (jetKernelOneStepHistoryBlackEmbedding h l) ≠
          ws (jetKernelOneStepHistoryWhiteEmbedding h l) := fun he =>
        huv.ne (hwτ.symm.trans (he ▸ hbσ))
      exact (hint σ _ (hσ.trans hwτ.symm)).trans
        ((hadjL _ _ _ hl' hne).reachable.symm.trans (hv _ hbσ))
  have hwalk : ∀ u w (p : T.Walk u w), P w → P u := by
    intro u w p
    induction p with
    | nil => exact id
    | cons huv _ ih => exact fun hw => hstep _ _ huv (ih hw)
  have hreach : ∀ σ, Γ.Reachable σ σ₀ := fun σ => by
    obtain ⟨p⟩ := hT.preconnected (referencePlanar_siteBlock σ) (referencePlanar_siteBlock σ₀)
    exact hwalk _ _ p hP0 σ rfl
  have : Nonempty (Fin (2*r+q)) := ⟨σ₀⟩
  exact ⟨fun σ τ => (hreach σ).trans (hreach τ).symm⟩

end TiltedIsing.Impl.RG
