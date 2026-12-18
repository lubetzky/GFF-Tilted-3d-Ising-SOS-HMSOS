-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSampledKernel
public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointReconstruction
public import TiltedIsing.Impl.RG.ReferenceUVSteinerTuples
import Mathlib.Tactic

/-! # The weighted planar sampled row

The planar analogue of the torus row bound
`referenceTorus_twistedMarkRow_weighted_le`: for a pinned complex measure
`μ` on continuum leg positions, the Steiner-weighted sum over anchored
lattice tuples of the planar sampled value is at most `C ^ (n + 1)` times
the Steiner-weighted variation of `μ`, where `C` bounds the weighted
sampling row of `k`. The root integral over the plane is bounded by the
same row constant (`referencePlanar_rootIntegral_le`), by unfolding the
plane into unit lattice cells (`referencePlanar_lintegral_eq_cells`).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Every point of the plane lies in exactly one lattice translate of the
half-open unit square. -/
theorem referencePlanar_cell_tsum_indicator (x : ℝ × ℝ) :
    ∑' z : ℤ × ℤ, (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
      (x - rgIntegerDisplacement z) = 1 := by
  let Q := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  let z₀ : ℤ × ℤ := (⌊x.1⌋, ⌊x.2⌋)
  have hmem (z : ℤ × ℤ) : x - rgIntegerDisplacement z ∈ Q ↔ z = z₀ := by
    have h1 : ⌊x.1⌋ = z.1 ↔ (z.1 : ℝ) ≤ x.1 ∧ x.1 < z.1 + 1 := Int.floor_eq_iff
    have h2 : ⌊x.2⌋ = z.2 ↔ (z.2 : ℝ) ≤ x.2 ∧ x.2 < z.2 + 1 := Int.floor_eq_iff
    simp only [Q, Set.mem_prod, Set.mem_Ico, Prod.fst_sub, Prod.snd_sub, rgIntegerDisplacement,
      Prod.ext_iff, z₀]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨(h1.mpr ⟨by linarith, by linarith⟩).symm, (h2.mpr ⟨by linarith, by linarith⟩).symm⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨a, b⟩ := h1.mp ha.symm
      obtain ⟨c, d⟩ := h2.mp hb.symm
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [tsum_eq_single z₀]
  · exact Set.indicator_of_mem ((hmem z₀).mpr rfl) _
  · intro z hz
    exact Set.indicator_of_notMem (fun h => hz ((hmem z).mp h)) _

/-- Unfolding the plane into lattice translates of the unit square. -/
theorem referencePlanar_lintegral_eq_cells (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x = ∫⁻ t in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
      ∑' z : ℤ × ℤ, g (t + rgIntegerDisplacement z) := by
  let Q := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  have hQ : MeasurableSet Q := measurableSet_Ico.prod measurableSet_Ico
  let I : ℝ × ℝ → ℝ≥0∞ := Q.indicator (fun _ => 1)
  have hI : Measurable I := measurable_const.indicator hQ
  calc ∫⁻ x, g x = ∫⁻ x, ∑' z : ℤ × ℤ, I (x - rgIntegerDisplacement z) * g x := by
        congr 1
        funext x
        rw [ENNReal.tsum_mul_right, referencePlanar_cell_tsum_indicator, one_mul]
    _ = ∑' z : ℤ × ℤ, ∫⁻ x, I (x - rgIntegerDisplacement z) * g x :=
        lintegral_tsum fun z => ((hI.comp (measurable_id.sub_const _)).mul hg).aemeasurable
    _ = ∑' z : ℤ × ℤ, ∫⁻ t, I t * g (t + rgIntegerDisplacement z) := by
        congr 1
        funext z
        rw [← lintegral_add_right_eq_self (fun x => I (x - rgIntegerDisplacement z) * g x)
          (rgIntegerDisplacement z)]
        simp only [add_sub_cancel_right]
    _ = ∑' z : ℤ × ℤ, ∫⁻ t in Q, g (t + rgIntegerDisplacement z) := by
        congr 1
        funext z
        rw [← lintegral_indicator hQ]
        congr 1
        funext t
        by_cases ht : t ∈ Q
        · simp [I, Set.indicator_of_mem ht]
        · simp [I, Set.indicator_of_notMem ht]
    _ = ∫⁻ t in Q, ∑' z : ℤ × ℤ, g (t + rgIntegerDisplacement z) :=
        (lintegral_tsum fun z => (hg.comp (measurable_id.add_const _)).aemeasurable).symm

/-- The planar root integral of a sampling kernel is bounded by its
weighted row constant. -/
theorem referencePlanar_rootIntegral_le (κ : ℝ) (k : ℝ × ℝ → ℂ) (hk : Measurable k)
    (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C) :
    ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ w 0) * ‖k w‖ₑ ≤ C := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ w 0) * ‖k w‖ₑ
  have he : Continuous (fun w : ℝ × ℝ => referenceUV_steinerEdgeWeight κ w 0) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp he.measurable).mul hk.enorm
  rw [referencePlanar_lintegral_eq_cells g hg]
  have hpt (t : ℝ × ℝ) : ∑' z : ℤ × ℤ, g (t + rgIntegerDisplacement z) ≤ C := by
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    refine le_trans (le_of_eq ?_) (hrow t)
    congr 1
    funext z
    have hZ : rgIntegerDisplacement (-z) = -rgIntegerDisplacement z := by
      ext <;> simp [rgIntegerDisplacement]
    simp only [g, Equiv.neg_apply, hZ, ← sub_eq_add_neg, referenceUV_steinerEdgeWeight,
      dist_eq_norm, sub_zero]
  have hvol : (volume : Measure (ℝ × ℝ)) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    simp
  calc (∫⁻ t in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
        ∑' z : ℤ × ℤ, g (t + rgIntegerDisplacement z))
      ≤ ∫⁻ _ in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, C := lintegral_mono fun t => hpt t
    _ = C := by rw [setLIntegral_const, hvol, mul_one]

/-- A sum over tuples of a product is at most the product of the bounds of
the coordinate sums. -/
theorem referencePlanar_tsum_pi_prod_le {α : Type*} :
    ∀ (n : ℕ) (f : Fin n → α → ℝ≥0∞) (C : Fin n → ℝ≥0∞), (∀ i, ∑' a, f i a ≤ C i) →
      ∑' y : Fin n → α, ∏ i, f i (y i) ≤ ∏ i, C i
  | 0, f, C, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (tsum_eq_single (f := fun _ : Fin 0 → α => (1 : ℝ≥0∞)) default
      (fun b hb => absurd (Subsingleton.elim b default) hb)).le
  | n + 1, f, C, hf => by
    have hsplit : ∑' y : Fin (n + 1) → α, ∏ i, f i (y i) =
        ∑' p : α × (Fin n → α), f 0 p.1 * ∏ j, f j.succ (p.2 j) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq]
      refine tsum_congr fun p => ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [hsplit, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' (hf 0) (referencePlanar_tsum_pi_prod_le n (fun j => f j.succ)
      (fun j => C j.succ) (fun j => hf j.succ))

/-- Steiner tuple weights are invariant under a common translation. -/
theorem referencePlanar_steinerTupleWeight_translate {I : Type*} [Fintype I] (κ : ℝ)
    (w : ℝ × ℝ) (u : I → ℝ × ℝ) :
    letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
    referenceUV_steinerTupleWeight κ (fun i => w + u i) = referenceUV_steinerTupleWeight κ u := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  unfold referenceUV_steinerTupleWeight
  have h : (Finset.univ.image fun i => w + u i) =
      (Finset.univ.image u).map (Equiv.addLeft w).toEmbedding := by
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  rw [h]
  refine referenceUV_steinerWeight_map (Equiv.addLeft w) ?_ κ _
  exact Isometry.of_dist_eq fun a b => by
    simp only [Equiv.coe_addLeft, dist_eq_norm, add_sub_add_left_eq_sub]

/-- Anchored lattice tuples are the tuples of their non-root positions. -/
@[expose] def referencePlanar_anchoredEquiv (n : ℕ) :
    (Fin n → ℤ × ℤ) ≃ RGAnchoredPositionTuple n where
  toFun y := ⟨Fin.cons 0 y, rfl⟩
  invFun y := fun i => y.val i.succ
  left_inv y := by
    funext i
    simp
  right_inv y := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact y.property.symm
    · simp

/-- The planar sampled value is bounded by the iterated integral of the
product of the sampled legs against the variation. -/
theorem referencePlanar_sampledValue_enorm_le (k : ℝ × ℝ → ℂ) {m : ℕ}
    (μ : VectorMeasure (Fin m → ℝ × ℝ) ℂ) (y : Fin m → ℤ × ℤ) :
    ‖referencePlanar_sampledValue k μ y‖ₑ ≤
      ∫⁻ w, ∫⁻ u, ∏ i, ‖k (w + u i - rgIntegerDisplacement (y i))‖ₑ ∂μ.variation := by
  have hB : ‖(ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  unfold referencePlanar_sampledValue
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  refine (mul_le_mul' hB le_rfl).trans_eq ?_
  rw [one_mul]
  refine lintegral_congr fun u => ?_
  simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]

/-- Gluing the Steiner weights: the weight of the lattice sites is at most
the weight of the continuum positions times the edge weights of the legs. -/
theorem referencePlanar_steiner_glue (κ : ℝ) (hκ : 0 ≤ κ) {m : ℕ} [Nonempty (Fin m)]
    (w : ℝ × ℝ) (u Y : Fin m → ℝ × ℝ) :
    letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ Y) ≤
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ u) *
        ∏ i, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (w + u i) (Y i)) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  have hr := referenceUV_steinerTupleWeight_reconstruction_le κ hκ (fun i => w + u i) Y
  rw [referencePlanar_steinerTupleWeight_translate] at hr
  refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
  rw [ENNReal.ofReal_mul (by
      unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight; positivity),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      unfold referenceUV_steinerEdgeWeight; positivity)]

/-- The sum over anchored lattice tuples of the weighted sampled legs, at
fixed continuum positions pinned at the root: the root leg contributes its
own factor, every other leg at most the row constant. -/
theorem referencePlanar_anchored_rowSum_le (κ : ℝ) (k : ℝ × ℝ → ℂ) (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (n : ℕ) (w : ℝ × ℝ) (u : Fin (n + 1) → ℝ × ℝ) (hu : u 0 = 0) :
    ∑' y : RGAnchoredPositionTuple n, ∏ i,
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (w + u i)
          (rgIntegerDisplacement (y.val i))) *
          ‖k (w + u i - rgIntegerDisplacement (y.val i))‖ₑ ≤
      (ENNReal.ofReal (referenceUV_steinerEdgeWeight κ w 0) * ‖k w‖ₑ) * C ^ n := by
  rw [← (referencePlanar_anchoredEquiv n).tsum_eq]
  have hZ0 : rgIntegerDisplacement 0 = 0 := by ext <;> simp [rgIntegerDisplacement]
  have hy (y : Fin n → ℤ × ℤ) :
      (∏ i, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (w + u i)
          (rgIntegerDisplacement (((referencePlanar_anchoredEquiv n) y).val i))) *
        ‖k (w + u i - rgIntegerDisplacement (((referencePlanar_anchoredEquiv n) y).val i))‖ₑ) =
        (ENNReal.ofReal (referenceUV_steinerEdgeWeight κ w 0) * ‖k w‖ₑ) *
          ∏ j : Fin n, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (w + u j.succ)
            (rgIntegerDisplacement (y j))) * ‖k (w + u j.succ - rgIntegerDisplacement (y j))‖ₑ := by
    rw [Fin.prod_univ_succ]
    change ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (w + u 0) (rgIntegerDisplacement 0)) *
        ‖k (w + u 0 - rgIntegerDisplacement 0)‖ₑ * _ = _
    rw [hu, hZ0, add_zero, sub_zero]
    rfl
  simp only [hy, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  have hp := referencePlanar_tsum_pi_prod_le n (fun j c => ENNReal.ofReal
    (referenceUV_steinerEdgeWeight κ (w + u j.succ) (rgIntegerDisplacement c)) *
      ‖k (w + u j.succ - rgIntegerDisplacement c)‖ₑ) (fun _ => C) (fun j => hrow (w + u j.succ))
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp

/-- The glued integrand: the Steiner weight of the continuum positions
times the weighted sampled legs at the lattice tuple `y`. -/
@[expose] noncomputable def referencePlanar_gluedIntegrand (κ : ℝ) (k : ℝ × ℝ → ℂ) {n : ℕ}
    (y : Fin (n + 1) → ℤ × ℤ) (p : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ)) : ℝ≥0∞ :=
  letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
  ENNReal.ofReal (referenceUV_steinerTupleWeight κ p.2) * ∏ i,
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (p.1 + p.2 i) (rgIntegerDisplacement (y i))) *
      ‖k (p.1 + p.2 i - rgIntegerDisplacement (y i))‖ₑ

theorem referencePlanar_gluedIntegrand_measurable (κ : ℝ) (k : ℝ × ℝ → ℂ) (hk : Measurable k)
    {n : ℕ} (y : Fin (n + 1) → ℤ × ℤ) :
    Measurable (referencePlanar_gluedIntegrand κ k y) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  have hecont : Continuous
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) => referenceUV_steinerEdgeWeight κ q.1 q.2) := by
    unfold referenceUV_steinerEdgeWeight
    fun_prop
  have hW : Measurable (fun u : Fin (n + 1) → ℝ × ℝ =>
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ u)) :=
    ENNReal.measurable_ofReal.comp (referenceUV_steinerTupleWeight_continuous κ).measurable
  unfold referencePlanar_gluedIntegrand
  refine (hW.comp measurable_snd).mul (Finset.measurable_prod _ fun i _ => ?_)
  have hpos : Measurable (fun p : (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) => p.1 + p.2 i) :=
    measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)
  exact (ENNReal.measurable_ofReal.comp (hecont.measurable.comp
    (hpos.prodMk measurable_const))).mul (hk.comp (hpos.sub_const _)).enorm

/-- One anchored tuple: the weighted sampled value is at most the iterated
integral of the glued integrand. -/
theorem referencePlanar_sampledValue_glued_le (κ : ℝ) (hκ : 0 ≤ κ) (k : ℝ × ℝ → ℂ) {n : ℕ}
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) (y : Fin (n + 1) → ℤ × ℤ) :
    letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => rgIntegerDisplacement (y i))) *
        ‖referencePlanar_sampledValue k μ y‖ₑ ≤
      ∫⁻ w, ∫⁻ u, referencePlanar_gluedIntegrand κ k y (w, u) ∂μ.variation := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  refine (mul_le_mul' le_rfl (referencePlanar_sampledValue_enorm_le k μ y)).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  refine (mul_le_mul' (referencePlanar_steiner_glue κ hκ w u
    (fun i => rgIntegerDisplacement (y i))) le_rfl).trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  rfl

/-- On the pinned set, the sum of the glued integrand over anchored tuples
is the root factor times `C ^ n` times the Steiner weight. -/
theorem referencePlanar_gluedIntegrand_tsum_le (κ : ℝ) (k : ℝ × ℝ → ℂ) (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (n : ℕ) (w : ℝ × ℝ) (u : Fin (n + 1) → ℝ × ℝ) (hu : u 0 = 0) :
    ∑' y : RGAnchoredPositionTuple n, referencePlanar_gluedIntegrand κ k y.val (w, u) ≤
      (ENNReal.ofReal (referenceUV_steinerEdgeWeight κ w 0) * ‖k w‖ₑ) *
        (C ^ n * ENNReal.ofReal
          (letI : DecidableEq (ℝ × ℝ) := Classical.decEq _;
            referenceUV_steinerTupleWeight κ u)) := by
  unfold referencePlanar_gluedIntegrand
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (referencePlanar_anchored_rowSum_le κ k C hrow n w u hu)).trans_eq ?_
  ring

/-- Exchanging a countable sum with two iterated lower integrals. -/
theorem referencePlanar_tsum_iterated_lintegral {Y X : Type*} [Countable Y]
    [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (F : Y → (ℝ × ℝ) × X → ℝ≥0∞) (hF : ∀ y, Measurable (F y)) :
    ∑' y, ∫⁻ w, ∫⁻ u, F y (w, u) ∂ν = ∫⁻ w, ∫⁻ u, ∑' y, F y (w, u) ∂ν := by
  rw [← lintegral_tsum fun y => (hF y).lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun w =>
    (lintegral_tsum fun y => ((hF y).comp measurable_prodMk_left).aemeasurable).symm

/-- **The weighted planar sampled row.** For a pinned complex measure of
finite variation, the Steiner-weighted sum over anchored lattice tuples of
the planar sampled value is at most `C ^ (n + 1)` times the
Steiner-weighted variation, where `C` bounds the weighted sampling row. -/
theorem referencePlanar_sampledValue_weighted_le (κ : ℝ) (hκ : 0 ≤ κ)
    (k : ℝ × ℝ → ℂ) (hk : Measurable k) (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (n : ℕ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
    ∑' y : RGAnchoredPositionTuple n,
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => rgIntegerDisplacement (y.val i))) *
        ‖referencePlanar_sampledValue k μ y.val‖ₑ ≤
      C ^ (n + 1) * ∫⁻ u, ENNReal.ofReal (referenceUV_steinerTupleWeight κ u) ∂μ.variation := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  let G : RGAnchoredPositionTuple n → (ℝ × ℝ) × (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞ :=
    fun y => referencePlanar_gluedIntegrand κ k y.val
  let r : ℝ × ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ w 0) * ‖k w‖ₑ
  let W : (Fin (n + 1) → ℝ × ℝ) → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ u)
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (referenceUV_steinerTupleWeight_continuous κ).measurable
  have hr : Measurable r := by
    have hecont : Continuous (fun w : ℝ × ℝ => referenceUV_steinerEdgeWeight κ w 0) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    exact (ENNReal.measurable_ofReal.comp hecont.measurable).mul hk.enorm
  have h1 : ∑' y : RGAnchoredPositionTuple n,
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun i => rgIntegerDisplacement (y.val i))) *
        ‖referencePlanar_sampledValue k μ y.val‖ₑ ≤
      ∑' y : RGAnchoredPositionTuple n, ∫⁻ w, ∫⁻ u, G y (w, u) ∂μ.variation :=
    ENNReal.tsum_le_tsum fun y => referencePlanar_sampledValue_glued_le κ hκ k μ y.val
  have h2 := referencePlanar_tsum_iterated_lintegral μ.variation G
    (fun y => referencePlanar_gluedIntegrand_measurable κ k hk y.val)
  have h3 : ∫⁻ w, ∫⁻ u, ∑' y, G y (w, u) ∂μ.variation ≤
      ∫⁻ w, ∫⁻ u, r w * (C ^ n * W u) ∂μ.variation :=
    lintegral_mono fun w => lintegral_mono_ae (hpin.mono fun u hu =>
      referencePlanar_gluedIntegrand_tsum_le κ k C hrow n w u hu)
  have h4 : ∫⁻ w, ∫⁻ u, r w * (C ^ n * W u) ∂μ.variation =
      (∫⁻ w, r w) * (C ^ n * ∫⁻ u, W u ∂μ.variation) := by
    rw [← lintegral_mul_const _ hr]
    refine lintegral_congr fun w => ?_
    rw [lintegral_const_mul _ (hW.const_mul _), lintegral_const_mul _ hW]
  have h5 : (∫⁻ w, r w) ≤ C := referencePlanar_rootIntegral_le κ k hk C hrow
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ C * (C ^ n * ∫⁻ u, W u ∂μ.variation) := mul_le_mul' h5 le_rfl
    _ = C ^ (n + 1) * ∫⁻ u, W u ∂μ.variation := by ring

/-! ## Statement

* Source: (§5.7.3 [`sec:height-gaussianity`]); the planar analogue
 of `referenceTorus_twistedMarkRow_weighted_le` (the torus version is
 stated on a finite quotient and does not apply on the plane).
* Lean: `referencePlanar_sampledValue_weighted_le`; helpers
 `referencePlanar_cell_tsum_indicator`, `referencePlanar_lintegral_eq_cells`,
 `referencePlanar_rootIntegral_le`, `referencePlanar_tsum_pi_prod_le`,
 `referencePlanar_steinerTupleWeight_translate`.
* Quantifier order: `∀ κ ≥ 0, k measurable, C` with the weighted row bound
 of `k`, `∀ n μ` (finite variation, pinned at the root).
* Constants: `C ^ (n + 1)`, the same row constant on every leg and on the
 root integral; nothing depends on the lattice tuple or on `μ` beyond its
 weighted variation.
* Premises: the row bound `hrow` (discharged for the sampler by
 `referenceTorus_sampler_steinerRow_le`), measurability of `k`, finiteness
 and pinning of `μ`.
-/

end TiltedIsing.Impl.RG
