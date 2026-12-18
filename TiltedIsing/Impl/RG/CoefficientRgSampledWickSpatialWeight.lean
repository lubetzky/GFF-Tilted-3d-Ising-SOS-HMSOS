-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveData
public import TiltedIsing.Impl.RG.JetKernelOneStepMajorant
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import TiltedIsing.Impl.RG.JetKernelTruncation
import TiltedIsing.Impl.RG.TruncatedExpectationPhysical
import Mathlib.Tactic

/-! # Spatial control of internal positions in sampled Wick terms -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- In the actual connected Wick history, the product of endpoint and
tree-line weights controls the diameter of all occurrences, including
the summed internal slots. With an external leg pinned this gives a
spatial weight in every internal coordinate (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgSampledWick_allPositions_weight_le {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s z ≤
      (∏ i, jetPositionWeight κ s (fun j => z ((a.words i).get j))) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
            z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))) := by
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let I := {v : Fin (r + 1) // v ≠ root}
  let k (v : I) := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
  let b (v : I) := Fin.castAdd n (Fin.castAdd q
    (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)))
  let w (v : I) := Fin.castAdd n (Fin.natAdd q
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v)))
  have he (v : I) :
      (a.owner (b v) = v.val ∧ a.owner (w v) = renormalizedAnchorParent G hc root v) ∨
      (a.owner (b v) = renormalizedAnchorParent G hc root v ∧ a.owner (w v) = v.val) := by
    exact Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property
      root a.blackVertex a.whiteVertex h.2 v)
  let X (i : Fin (r + 1)) := Set.range (fun j : Fin (a.words i).length =>
    rgIntegerDisplacement (z ((a.words i).get j)))
  let A (v : I) := if a.owner (b v) = v.val then
    rgIntegerDisplacement (z (w v)) else rgIntegerDisplacement (z (b v))
  let B (v : I) := if a.owner (b v) = v.val then
    rgIntegerDisplacement (z (b v)) else rgIntegerDisplacement (z (w v))
  have hA (v : I) : A v ∈ X (renormalizedAnchorParent G hc root v) := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [A]
      rw [if_pos hb]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [A]
      rw [if_neg hne]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
  have hB (v : I) : B v ∈ X v.val := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [B]
      rw [if_pos hb]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [B]
      rw [if_neg hne]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
  have hsub : Set.range (fun j => rgIntegerDisplacement (z j)) ⊆
      ⋃ i, X i := by
    rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.mpr ⟨a.owner _, jetKernelOneStep_occurrence_mem_cluster a z _⟩
  have hd := Metric.diam_mono hsub
    (Set.finite_iUnion (fun i => Set.finite_range _)).isBounded
  rw [← jetKernelOneStep_diameter_eq_range] at hd
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  apply hm.trans
  have ht := jetKernelOneStep_weight_connected_tree G hc root X A B hA hB κ s hκ hs
  have hdist (v : I) : dist (A v) (B v) =
      ‖rgIntegerDisplacement (z (b v) - z (w v))‖ := by
    have hdif (x y : ℤ × ℤ) : rgIntegerDisplacement (x - y) =
        rgIntegerDisplacement x - rgIntegerDisplacement y := by
      ext <;> simp [rgIntegerDisplacement]
    dsimp only [A, B]
    split_ifs
    · rw [dist_comm, dist_eq_norm, hdif]
    · rw [dist_eq_norm, hdif]
  dsimp only [X] at ht
  simp_rw [← jetKernelOneStep_diameter_eq_range, hdist] at ht
  convert ht using 1
  congr 1
  exact (Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
    (fun j => jetKernelOneStepLineWeight κ s
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
        z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))).symm


open scoped InnerProductSpace

/-- A fixed complete Wick summand has a pointwise majorant with the spatial
weight on the entire configuration. Uniform input-row and covariance-row
bounds therefore give one spatial majorant as the chart varies. The
contraction still uses the signed Gaussian cumulant (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgSampledWick_complete_norm_mul_weight_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (κ s G R : ℝ) (M : Fin (r + 1) → ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hG : 0 ≤ G) (hR : 0 ≤ R) (hM : ∀ i, 0 ≤ M i)
    (hKernel : ∀ i l z, ‖K i l z‖ * jetPositionWeight κ s z ≤ M i)
    (hLine : ∀ l m, ‖g l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ G)
    (u v : Fin q → E)
    (hGram : ∀ i j, jetKernelOneStepCovariance g (fun i => y (Fin.castAdd n i)) i j =
      ⟪u i, v j⟫_ℂ)
    (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ j, ‖v j‖ ≤ R) :
    let C := jetKernelOneStepCovariance g (fun i => y (Fin.castAdd n i))
    ‖jetKernelOneStepInputProduct a K y * renormalizedVertexCumulant a C‖ *
      jetPositionWeight κ s (fun i => (y i).2) ≤
      (∏ i, M i) * ∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
        ∑ _c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          G ^ S.toList.length * R ^ (2 * (q - S.toList.length)) := by
  classical
  intro C
  let z := fun i => (y i).2
  let W := fun i : Fin (r + 1) => jetPositionWeight κ s (fun j => z ((a.words i).get j))
  let B := jetKernelOneStepInputProduct a K y
  have hW (i : Fin (r + 1)) : 0 ≤ W i := (Real.exp_pos _).le
  have hweight : 0 ≤ jetPositionWeight κ s z := (Real.exp_pos _).le
  have hIn : ‖B‖ * (∏ i, W i) ≤ ∏ i, M i := by
    unfold B jetKernelOneStepInputProduct
    rw [norm_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (hW i))
      (fun i _ => hKernel i _ _)
  have hCum := jetKernelOneStep_cumulant_le_majorant a heven C u v R hR hGram hu hv
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCum (norm_nonneg _)) hweight).trans ?_
  unfold jetKernelOneStepWickMajorant
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun c hc => ?_
  let h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex := ⟨⟨S, hS⟩, ⟨c, hc⟩⟩
  let line (i : Fin S.toList.length) := jetKernelOneStepLineWeight κ s
    (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding c i))) -
      z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding c i))))
  have wAll : jetPositionWeight κ s z ≤ (∏ i, W i) * ∏ i, line i :=
    coefficientRgSampledWick_allPositions_weight_le a h 0 z κ s hκ hs
  have hLine' : ‖contractionCovarianceProduct C c‖ * (∏ i, line i) ≤ G ^ S.toList.length := by
    rw [jetKernelOneStep_history_row_product, ← show
      (∏ _ : Fin S.toList.length, G) = G ^ S.toList.length from by simp]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) ?_
    intro i _
    exact hLine _ _
  calc
    _ ≤ ‖B‖ * (‖contractionCovarianceProduct C c‖ * R ^ (2 * (q - S.toList.length))) *
        ((∏ i, W i) * ∏ i, line i) :=
      mul_le_mul_of_nonneg_left wAll (by positivity)
    _ = (‖B‖ * ∏ i, W i) * (‖contractionCovarianceProduct C c‖ * ∏ i, line i) *
        R ^ (2 * (q - S.toList.length)) := by ring
    _ ≤ (∏ i, M i) * G ^ S.toList.length * R ^ (2 * (q - S.toList.length)) := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR _)
      exact mul_le_mul hIn hLine'
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le))
        (Finset.prod_nonneg fun i _ => hM i)
    _ = _ := mul_assoc _ _ _

private theorem sampledWick_inverseWeight_summable {q n : ℕ}
    (α : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ)
    (pin : Fin (n + 1)) (hx : x pin = 0)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    Summable (fun v : Fin (q + q) → JetLeg × (ℤ × ℤ) =>
      (jetPositionWeight κ s (fun i => (jetKernelOneStepOccurrences v α x i).2))⁻¹) := by
  let τ : Equiv.Perm (Fin (q + q + (n + 1))) := Equiv.swap 0 (Fin.natAdd (q + q) pin)
  let anchor (v : Fin (q + q) → ℤ × ℤ) : RGAnchoredPositionTuple (q + q + n) :=
    ⟨Fin.append v x ∘ τ, by simp [τ, hx]; rfl⟩
  have hinj : Function.Injective anchor := by
    intro u v huv
    funext i
    have h := congrFun (congrArg Subtype.val huv) (τ.symm (Fin.castAdd (n + 1) i))
    simpa only [anchor, Function.comp_apply, Equiv.apply_symm_apply, Fin.append_left] using h
  have hPos := (coefficientRgSampledReadout_inverseWeight_summable hκ hs
    (q + q + n)).comp_injective hinj
  have hRows (u : Fin (q + q) → ℤ × ℤ) :
      (jetPositionWeight κ s (anchor u).val)⁻¹ =
        (jetPositionWeight κ s (Fin.append u x))⁻¹ := by
    simp only [anchor, jetPositionWeight, jetPositionDiameter_permute]
  have hPos' : Summable (fun u : Fin (q + q) → ℤ × ℤ =>
      (jetPositionWeight κ s (Fin.append u x))⁻¹) :=
    hPos.congr hRows
  have hLab : Summable (fun _ : Fin (q + q) → JetLeg => (1 : ℝ)) := Summable.of_finite
  have hProd := hLab.mul_of_nonneg hPos' (fun _ => zero_le_one)
    (fun _ => inv_nonneg.mpr (Real.exp_nonneg _))
  refine (Equiv.arrowProdEquivProdArrow _ _ _).symm.summable_iff.mp ?_
  refine hProd.congr (fun v => ?_)
  change 1 * (jetPositionWeight κ s (Fin.append v.2 x))⁻¹ =
    (jetPositionWeight κ s (fun i => (jetKernelOneStepOccurrences
      (fun j => (v.1 j, v.2 j)) α x i).2))⁻¹
  rw [one_mul]
  congr 2
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [jetKernelOneStepOccurrences]

private theorem sampledWick_cumulant_continuous
    {X : Type*} [TopologicalSpace X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : X → Matrix (Fin q) (Fin q) ℂ)
    (hC : ∀ i j, Continuous fun x => C x i j) :
    Continuous (fun x => renormalizedVertexCumulant a (C x)) := by
  classical
  have he (A : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a A =
        a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex A := by
    rw [renormalizedVertexCumulant, a.physical_cumulant id id (renormalizedExternalVectors n) A heven,
      Matrix.submatrix_id_id, renormalizedExternalVectors_monomial, map_smul]
    change (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex A) *
      (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
        (Grassmann.monomialBasis n (renormalizedExternalMonomial n)) = _
    simp [Module.Basis.coord_apply]
  simp_rw [he, gaussianReplicaConnectedMoment, Complex.real_smul, Matrix.det_apply']
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro P _
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro σ _
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i _
  by_cases h : P (a.blackVertex (σ i)) (a.whiteVertex i)
  · simpa only [gaussianReplicaMatrix, if_pos h] using hC (σ i) i
  · simpa only [gaussianReplicaMatrix, if_neg h] using
      (continuous_const : Continuous (fun _ : X => (0 : ℂ)))

/-- The complete signed spatial sum for a fixed Wick datum is jointly
continuous once the incoming rows and the shell pairing are continuous.
The absolute bound is on all internal positions with the external leg
pinned (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgSampledWick_contraction_continuous_of_weightedBound
    {X : Type*} [TopologicalSpace X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (heven : ∀ i, Even (a.words i).length)
    (g : X → (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : X → (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (α : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ) (pin : Fin (n + 1))
    (hp : x pin = 0) {κ s B : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hg : ∀ i j, Continuous fun t => g t i j)
    (hK : ∀ i l z, Continuous fun t => K t i l z) :
    let y v := jetKernelOneStepOccurrences v α x
    let term v t := jetKernelOneStepInputProduct a (K t) (y v) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (g t) v)
    (∀ v t, ‖term v t‖ * jetPositionWeight κ s (fun i => (y v i).2) ≤ B) →
    Continuous (fun t => jetKernelOneStepContraction a (g t) (K t) α x) := by
  intro y term hb
  refine continuous_tsum (fun v => ?_) ((sampledWick_inverseWeight_summable α x pin hp hκ hs).mul_left B)
    (fun v t => ?_)
  · exact (continuous_finsetProd _ fun i _ => hK i _ _).mul
      (sampledWick_cumulant_continuous a heven _ (fun i j => hg _ _))
  · have hpos : 0 < jetPositionWeight κ s (fun i => (y v i).2) := Real.exp_pos _
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hpos).mpr (hb v t)

end TiltedIsing.Impl.RG
