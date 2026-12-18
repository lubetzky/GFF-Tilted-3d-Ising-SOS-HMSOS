-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
public import TiltedIsing.Impl.RG.TorusFirstStepImageLineKernel
public import TiltedIsing.Impl.RG.FirstTreesSupportProducts
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchBudget

/-! # Image-summed costs of selected fast tree lines

Use the actual displacement of each term of the black column stencil
to compare its lifted line weight with the periodized planar kernel
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical ENNReal

/-- Site gauges and the period character preserve the modulus of a
physical fast line image. -/
theorem torusFirstStep_fastPairImage_norm (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (b w : HexCoord) (γ : torusFirstStepModePeriodLattice T) :
    ‖torusFirstStepFastPairImage T D y b w γ‖ =
      ‖firstIntegrationFastKernel D.cutoff (torusFirstStepModeCoordinates (w - b) + γ.val)‖ := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hτ : ‖(torusFirstStepOrientationCharacter y)⁻¹ γ.val‖ = 1 :=
    torusFirstStepOrientationCharacter_norm y (-γ.val)
  simp only [torusFirstStepFastPairImage, torusFirstTreesWhiteSiteGauge,
    torusFirstTreesBlackSiteGauge, norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm,
    hg, hτ, inv_one, one_mul]

/-- A weighted selected fast line is bounded by the column's absolute
coefficients times the image-summed kernel at its original black sites. -/
theorem torusFirstStep_selectedFastImage_sum_le (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (c : ℝ) (hc : 0 ≤ c)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let i := firstTreePatchEnum n a
    let j := firstTreePatchEnum n b
    let S v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let f (z : HexCoord) := ENNReal.ofReal
      (firstIntegrationSpatialWeight c z * ‖firstIntegrationFastKernel D.cutoff z‖)
    (∑' γ : torusFirstStepModePeriodLattice T, ENNReal.ofReal
      (Real.exp (c * Real.sqrt (torusFirstStepPatternDist L M p i.1 j.1 γ.val)) *
        ‖torusFirstStepProjectedFastImage T L M D y p hi 0 a b γ‖)) ≤
      ∑ l, ENNReal.ofReal ‖K j.1 l j.2‖ *
        torusFirstStepImageLineKernel T f
          (quotientHex (rgPeriodLattice T.basis) (blackVertex ((S j.1).black l)))
          (quotientHex (rgPeriodLattice T.basis) (whiteVertex ((S i.1).white i.2))) := by
  intro n i j S K f
  let w := (S i.1).white i.2
  let b' (l : Fin (n j.1)) := (S j.1).black l
  let α (l : Fin (n j.1)) := ‖K j.1 l j.2‖
  let d (l : Fin (n j.1)) (γ : torusFirstStepModePeriodLattice T) :=
    torusFirstStepModeCoordinates (w - b' l) + γ.val
  have hentry (γ : torusFirstStepModePeriodLattice T) :
      torusFirstStepProjectedFastImage T L M D y p hi 0 a b γ =
        ∑ l, K j.1 l j.2 * torusFirstStepFastPairImage T D y (b' l) w γ := by
    simp [torusFirstStepProjectedFastImage, SelectedPatchSupport.translate, n, i, j, K, w, b', S]
  have hdist (l : Fin (n j.1)) (γ : torusFirstStepModePeriodLattice T) :
      torusFirstStepPatternDist L M p i.1 j.1 γ.val ≤ torusFirstStepHexNorm (d l γ) := by
    simpa only [d, w, b', S, torusFirstStepPatternDist, map_sub] using
      finsetPairDist_le torusFirstStepHexNorm γ.val
        (torusFirstStep_white_mem_patternSites L M p i.1 i.2)
        (torusFirstStep_black_mem_patternSites L M p j.1 l)
  calc
    _ ≤ ∑' γ : torusFirstStepModePeriodLattice T, ∑ l, ENNReal.ofReal (α l) * f (d l γ) := by
      apply ENNReal.tsum_le_tsum
      intro γ
      let wt := Real.exp (c * Real.sqrt (torusFirstStepPatternDist L M p i.1 j.1 γ.val))
      let g (l : Fin (n j.1)) := torusFirstStepFastPairImage T D y (b' l) w γ
      have hp (l : Fin (n j.1)) :
          wt ≤ firstIntegrationSpatialWeight c (d l γ) := by
        rw [firstIntegrationSpatialWeight_eq_exp_hexNorm]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hdist l γ)) hc)
      change ENNReal.ofReal (wt * ‖torusFirstStepProjectedFastImage T L M D y p hi 0 a b γ‖) ≤ _
      rw [hentry]
      calc
        _ ≤ ENNReal.ofReal (wt * ∑ l, α l * ‖g l‖) := by
          apply ENNReal.ofReal_le_ofReal
          refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _) ?_) (Real.exp_nonneg _)
          simp only [g, α, norm_mul]
          exact le_rfl
        _ = ∑ l, ENNReal.ofReal (wt * (α l * ‖g l‖)) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
          intro l _
          exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro l _
          rw [show ‖g l‖ = ‖firstIntegrationFastKernel D.cutoff (d l γ)‖ from
            torusFirstStep_fastPairImage_norm T D y (b' l) w γ]
          unfold f
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          rw [mul_left_comm wt]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hp l) (norm_nonneg _)) (norm_nonneg _)
    _ = ∑ l, ENNReal.ofReal (α l) * ∑' γ : torusFirstStepModePeriodLattice T, f (d l γ) := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      simp only [ENNReal.tsum_mul_left]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro l _
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact torusFirstStep_imageSum_le_lineKernel T f (b' l) w true false

/-- The sum of weighted selected fast images over all slots of an
oriented edge is bounded by the corresponding pair of supports. -/
theorem torusFirstStep_selectedFastImage_slotSum_le_supportEdge
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (c : ℝ) (hc : 0 ≤ c) (u v : Fin (r + 1))
    (U V : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) :
    let n w := (firstTreeCanonicalInputData L M (p w)).1
    let S w := torusFirstStepCanonicalProjectedPatch T L M (p w) (hi w)
    let f (z : HexCoord) := ENNReal.ofReal
      (firstIntegrationSpatialWeight c z * ‖firstIntegrationFastKernel D.cutoff z‖)
    (∀ i, ((S u).white i).val ∈ U) → (∀ j, ((S v).black j).val ∈ V) →
    (∑ i : Fin (n u), ∑ j : Fin (n v), ∑' γ : torusFirstStepModePeriodLattice T,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (torusFirstStepPatternDist L M p u v γ.val)) *
        ‖torusFirstStepProjectedFastImage T L M D y p hi 0
          ((firstTreePatchEnum n).symm ⟨u, i⟩) ((firstTreePatchEnum n).symm ⟨v, j⟩) γ‖)) ≤
      3 * ∑ x ∈ U, ∑ z ∈ V, torusFirstStepImageLineKernel T f x z := by
  intro n S f hU hV
  let K := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
  let k := torusFirstStepImageLineKernel T f
  have hpoint (i : Fin (n u)) (j : Fin (n v)) :
      (∑' γ : torusFirstStepModePeriodLattice T,
        ENNReal.ofReal (Real.exp (c * Real.sqrt (torusFirstStepPatternDist L M p u v γ.val)) *
          ‖torusFirstStepProjectedFastImage T L M D y p hi 0
            ((firstTreePatchEnum n).symm ⟨u, i⟩) ((firstTreePatchEnum n).symm ⟨v, j⟩) γ‖)) ≤
        ∑ l, ENNReal.ofReal ‖K l j‖ * k ((S u).white i).val ((S v).black l).val := by
    have h := torusFirstStep_selectedFastImage_sum_le T L M D y p hi c hc
      ((firstTreePatchEnum n).symm ⟨u, i⟩) ((firstTreePatchEnum n).symm ⟨v, j⟩)
    dsimp only at h
    rw [(firstTreePatchEnum n).apply_symm_apply, (firstTreePatchEnum n).apply_symm_apply] at h
    have hW : ((S u).white i).val = quotientHex (rgPeriodLattice T.basis)
        (whiteVertex ((firstTreeCanonicalInputData L M (p u)).2.2.white i)) := rfl
    have hB (l : Fin (n v)) : ((S v).black l).val = quotientHex (rgPeriodLattice T.basis)
        (blackVertex ((firstTreeCanonicalInputData L M (p v)).2.2.black l)) := rfl
    simpa only [K, k, f, hW, hB, S, torusFirstStepImageLineKernel_comm] using h
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j).trans
    (torusFirstStep_patchSlotPairs_le_supportEdge (S u) (S v) D.cutoff.weights y hy k U V hU hV)

private theorem selectedSlotFibre_sum_le
    {V : Type*} [DecidableEq V] {q : ℕ} {n : V → ℕ}
    (e : Fin q ↪ (Σ v, Fin (n v))) (v : V) (f : (Σ v, Fin (n v)) → ℝ≥0∞) :
    (∑ i, if (e i).1 = v then f (e i) else 0) ≤ ∑ j : Fin (n v), f ⟨v, j⟩ := by
  let slot (w : V) (i : Fin (n w)) : Σ v, Fin (n v) := ⟨w, i⟩
  let S (w : V) := Finset.univ.image (slot w)
  have he : Function.Injective (fun i => ((e i).1, e i)) :=
    fun _ _ h => e.injective (congrArg Prod.snd h)
  have hm (i : Fin q) : e i ∈ S (e i).1 :=
    Finset.mem_image.mpr ⟨(e i).2, Finset.mem_univ _, rfl⟩
  have hSlot : Function.Injective (slot v) := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj h).2
  calc
    _ ≤ ∑ x ∈ S v, f x := firstTreeSlotFibre_sum_le _ e S he hm v f
    _ = _ := Finset.sum_image hSlot.injOn

/-- The oriented endpoint sum for a fast-slot choice is bounded by
the complete slot sum on those two inputs. The two embeddings suppress
repeated slots within each colour. -/
theorem torusFirstStep_orientedEndpointWeight_le_completeSlots
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} {n : V → ℕ}
    (row col : Fin q ↪ (Σ v, Fin (n v))) (C : Matrix (Fin q) (Fin q) ℂ)
    (line : (Σ v, Fin (n v)) → (Σ v, Fin (n v)) → ℝ≥0∞)
    (hC : ∀ i j, ENNReal.ofReal ‖C i j‖ ≤ line (row i) (col j)) (u v : V) :
    firstTreeOrientedEndpointWeight (fun i => (row i).1) (fun j => (col j).1) C u v ≤
      ∑ i : Fin (n u), ∑ j : Fin (n v), line ⟨u, i⟩ ⟨v, j⟩ := by
  unfold firstTreeOrientedEndpointWeight
  calc
    _ ≤ ∑ i, if (row i).1 = u then ∑ j : Fin (n v), line (row i) ⟨v, j⟩ else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · apply le_trans _ (selectedSlotFibre_sum_le col v (line (row i)))
        apply Finset.sum_le_sum
        intro j _
        split_ifs
        · exact hC i j
        · exact le_rfl
      · exact le_rfl
    _ ≤ _ := selectedSlotFibre_sum_le row u (fun x => ∑ j : Fin (n v), line x ⟨v, j⟩)

/-- Oriented endpoint sums suffice for relaxing all the history lines
to support edges. Each unoriented edge has two possible orientations. -/
theorem torusFirstStep_endpointSum_le_supportProducts_of_orientedBound
    {X : Type*} {r q : ℕ} (b w : Fin q → Fin (r + 1)) (C : Matrix (Fin q) (Fin q) ℂ)
    (support : Fin (r + 1) → Finset X) (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (hbound : ∀ u v, firstTreeOrientedEndpointWeight b w C u v ≤
      firstTreeSupportEdge k (support u) (support v)) :
    ENNReal.ofReal (firstTreeEndpointSum b w C) ≤
      ∑ S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2 * k x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  unfold firstTreeEndpointSum
  simp only [Finset.prod_map_toList]
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ =>
    Finset.prod_nonneg (fun e _ => firstTreeEdgeWeight_nonneg e b w C)),
    ← Finset.sum_coe_sort]
  apply Finset.sum_le_sum
  intro S _
  rw [← firstTreeWick_support_product S (fun x y => 2 * k x y)
    (fun x y => by rw [hk x y]) support]
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => firstTreeEdgeWeight_nonneg e b w C)]
  apply Finset.prod_le_prod
  intro e _
  rw [firstTreeSupportEdge_smul, firstTreeEdgeWeight_ofReal, two_mul]
  exact add_le_add (hbound _ _)
    ((hbound _ _).trans_eq (firstTreeSupportEdge_symm k hk _ _))

end TiltedIsing.Impl.RG
