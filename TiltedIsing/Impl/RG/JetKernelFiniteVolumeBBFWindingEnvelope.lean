-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLifts
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShortImage
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDefectSum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingGraph
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import TiltedIsing.Impl.RG.JetKernelOneStepDatumSpatial
import TiltedIsing.Impl.RG.ShortMemoryVertexAmplitudes
import TiltedIsing.Impl.RG.TruncatedExpectationGramInterpolation
import Mathlib.Tactic

/-! # Winding differences before summing signed quotient rows

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Estimate the residual block by its Gram minors and
mark the tree lines separately. A positive envelope can be shared even
when the signed unmarked row vanishes by cancellation.
-/

public section
open Classical MeasureTheory
open scoped InnerProductSpace TensorProduct
namespace TiltedIsing.Impl.RG

private theorem norm_prod_sub_le_marked
    {ι : Type*} (S : Finset ι) (t p : ι → ℂ) (A : ι → ℝ) (e : ℝ)
    (he : 0 ≤ e) (ht : ∀ i ∈ S, ‖t i‖ ≤ A i) (hp : ∀ i ∈ S, ‖p i‖ ≤ A i)
    (hd : ∀ i ∈ S, ‖t i - p i‖ ≤ e * A i) :
    ‖(∏ i ∈ S, t i) - (∏ i ∈ S, p i)‖ ≤
      (S.card : ℝ) * e * ∏ i ∈ S, A i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hAt : 0 ≤ A i := (norm_nonneg _).trans (ht i (Finset.mem_insert_self _ _))
    have hrest j (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert.mpr (Or.inr hj)
    have hprod : ‖∏ j ∈ S, t j‖ ≤ ∏ j ∈ S, A j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ht j (hrest j hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hsplit :
        t i * (∏ j ∈ S, t j) - p i * (∏ j ∈ S, p j) =
          (t i - p i) * (∏ j ∈ S, t j) +
          p i * ((∏ j ∈ S, t j) - (∏ j ∈ S, p j)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ (e * A i) * (∏ j ∈ S, A j) +
          A i * ((S.card : ℝ) * e * (∏ j ∈ S, A j)) :=
        add_le_add
          (mul_le_mul (hd i (Finset.mem_insert_self _ _)) hprod (norm_nonneg _)
            (mul_nonneg he hAt))
          (mul_le_mul (hp i (Finset.mem_insert_self _ _))
            (ih (fun j hj => ht j (hrest j hj)) (fun j hj => hp j (hrest j hj))
              (fun j hj => hd j (hrest j hj))) (norm_nonneg _) hAt)
      _ = _ := by ring

/-- A common positive line row for both unmarked lines and the
short-image difference. Its weighted mass is bounded by the two
ordinary weighted line sums and the normalized marked line sum.
This construction also works at a zero of either unmarked line. -/
theorem finiteVolumeBBF_common_line_mass
    {Q : Type*} [Fintype Q] (p t : Q → ℂ) (short : Q → Prop)
    (W : Q → ℝ)
    (e Lp Lt Ld : ℝ) (he : 0 < e)
    (hp : (∑ q, ‖p q‖ * W q) ≤ Lp) (ht : (∑ q, ‖t q‖ * W q) ≤ Lt)
    (hd : (∑ q, (if short q then ‖t q - p q‖ else 0) * W q) ≤ e * Ld) :
    ∃ A : Q → ℝ, (∀ q, ‖p q‖ ≤ A q ∧ ‖t q‖ ≤ A q) ∧
      (∀ q, short q → ‖t q - p q‖ ≤ e * A q) ∧
      (∑ q, A q * W q) ≤ Lp + Lt + Ld := by
  let D (q : Q) := if short q then ‖t q - p q‖ else 0
  let A (q : Q) := ‖p q‖ + ‖t q‖ + e⁻¹ * D q
  have hD (q : Q) : 0 ≤ D q := by unfold D; split_ifs <;> positivity
  have hA (q : Q) : 0 ≤ e⁻¹ * D q := mul_nonneg (inv_nonneg.mpr he.le) (hD q)
  refine ⟨A, fun q => ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp [A]
    linarith [norm_nonneg (t q), hA q]
  · dsimp [A]
    linarith [norm_nonneg (p q), hA q]
  · intro q hq
    have hEq : e * (e⁻¹ * D q) = ‖t q - p q‖ := by
      rw [← mul_assoc, mul_inv_cancel₀ he.ne', one_mul]
      exact if_pos hq
    rw [← hEq]
    apply mul_le_mul_of_nonneg_left _ he.le
    dsimp [A]
    linarith [norm_nonneg (p q), norm_nonneg (t q)]
  · have hmarked : e⁻¹ * (∑ q, D q * W q) ≤ Ld := by
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr he.le)
      rwa [← mul_assoc, inv_mul_cancel₀ he.ne', one_mul] at hm
    simp only [A, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (add_le_add hp ht) hmarked

/-- The weighted line bound also holds after taking the absolute
value of each image separately. The bound uses the same bulk
weighted line sum as the signed periodization. -/
theorem finiteVolumeBBF_absolute_line_images_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (f : ℤ × ℤ → ℂ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hf : Summable (fun x => ‖f x‖ * jetKernelOneStepLineWeight κ s x)) :
    (∑ q : (ℤ × ℤ) ⧸ Γ, (∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖) *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      ∑' x, ‖f x‖ * jetKernelOneStepLineWeight κ s x := by
  let e := infraredTorusImageEquiv Γ
  let F (v : ((ℤ × ℤ) ⧸ Γ) × Γ) :=
    ‖f (e v)‖ * Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ v.1))
  let W (x : ℤ × ℤ) := ‖f x‖ * jetKernelOneStepLineWeight κ s x
  have hpoint (v : ((ℤ × ℤ) ⧸ Γ) × Γ) : F v ≤ W (e v) := by
    obtain ⟨q, γ⟩ := v
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hs
    have h := finiteVolumeJetDistance_le_lift Γ (e (q, γ))
    rw [show (e (q, γ) : (ℤ × ℤ) ⧸ Γ) = q from infraredTorusImageEquiv_quotient Γ q γ] at h
    exact h
  have hW : Summable (fun v => W (e v)) := hf.comp_injective e.injective
  have hF : Summable F := hW.of_nonneg_of_le (fun _ => by dsimp only [F]; positivity) hpoint
  calc
    _ = ∑' v, F v := by
      rw [hF.tsum_prod, tsum_fintype]
      apply Finset.sum_congr rfl
      intro q _
      exact tsum_mul_right.symm
    _ ≤ ∑' v, W (e v) := hF.tsum_le_tsum hpoint hW
    _ = _ := e.tsum_eq W

/-- An absolute torus line by itself cannot dominate the image
difference. Even two nonzero images at a single quotient position
can cancel in the periodized line. -/
theorem finiteVolumeBBF_image_defect_ne_zero_of_cancelled_line
    (Γ : AddSubgroup (ℤ × ℤ)) (γ : Γ) (hγ : γ ≠ 0) :
    ∃ f : ℤ × ℤ → ℂ, infraredTorusImageCovariance Γ 1 f 0 = 0 ∧ f 0 = 1 := by
  have hγ' : γ.val ≠ 0 := fun h => hγ (Subtype.ext h)
  let f : ℤ × ℤ → ℂ := fun x => if x = 0 then 1 else if x = γ.val then -1 else 0
  refine ⟨f, ?_, by simp [f]⟩
  rw [infraredTorusImageCovariance_eq_image_sum, tsum_eq_sum (s := {0, γ})]
  · have hne : (0 : Γ) ∉ ({γ} : Finset Γ) := by simp [Ne.symm hγ]
    rw [Finset.sum_insert hne, Finset.sum_singleton]
    simp [f, hγ']
  · intro x hx
    have hx0 : x ≠ 0 := fun h => hx (by simp [h])
    have hxγ : x ≠ γ := fun h => hx (by simp [h])
    have hx0' : x.val ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hxγ' : x.val ≠ γ.val := fun h => hxγ (Subtype.ext h)
    simp [f, hx0', hxγ']

/-- On a short lift the residual determinant difference costs the two
choices of a marked entry. Each cofactor stays a Gram determinant. -/
theorem finiteVolumeGram_det_sub_le
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (M M' : Matrix (Fin n) (Fin n) ℂ)
    (A B : Fin n → H) (A' B' : Fin n → E)
    (hM : ∀ i j, M i j = ⟪A i, B j⟫_ℂ)
    (hM' : ∀ i j, M' i j = ⟪A' i, B' j⟫_ℂ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1)
    (e : ℝ) (he : ∀ i j, ‖(M' - M) i j‖ ≤ e) :
    ‖M'.det - M.det‖ ≤ (n : ℝ) ^ 2 * e := by
  cases n with
  | zero => simp
  | succ n =>
    have hm := torusFirstStep_markedCofactors_difference M M' 1
      (finiteVolumeGram_convex_minor_le_one M M' A B A' B' hM hM' hA hB hA' hB')
    rw [hm.1]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    let mark (t : ℝ) (i j : Fin (n + 1)) :=
      jetGramEntryMark (M + (t : ℂ) • (M' - M)) (M' - M) i j
    have hc (i j : Fin (n + 1)) : Continuous (fun t => mark t i j) := by
      unfold mark jetGramEntryMark
      simp only [Matrix.det_apply', Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact continuous_const.mul (continuous_finsetSum _ (fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun a _ =>
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const))))
    have hsum : (∫ t in (0 : ℝ)..1, ∑ j, ∑ i, ‖mark t i j‖) =
        ∑ j, ∑ i, ∫ t in (0 : ℝ)..1, ‖mark t i j‖ := by
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        exact intervalIntegral.integral_finsetSum (fun i _ => (hc i j).norm.intervalIntegrable _ _)
      · intro j _
        exact (continuous_finsetSum _ fun i _ => (hc i j).norm).intervalIntegrable _ _
    calc
      _ ≤ ∫ t in (0 : ℝ)..1, ∑ j, ∑ i, ‖mark t i j‖ := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (continuous_finsetSum _ fun j _ =>
            continuous_finsetSum _ fun i _ => hc i j).norm.intervalIntegrable _ _
        · exact (continuous_finsetSum _ fun j _ =>
            continuous_finsetSum _ fun i _ => (hc i j).norm).intervalIntegrable _ _
        · intro t _
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = _ := hsum
      _ ≤ _ := finiteVolumeGram_marked_mass_le M M' A B A' B' hM hM' hA hB hA' hB' e he

/-- The cofactor estimate for the actual residual BBF integral. The
deleted slots and the forest interpolation are shared by both Gram
systems. This bound can be applied inside each lift sum. -/
theorem wickResidualIntegral_sub_le
    {V H E : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (hS : S ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q S.toList.length)
    (A B : Fin q → H) (A' B' : Fin q → E)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1)
    (e : ℝ)
    (he : ∀ i j, ‖⟪A' (contractionResidualBlack h i), B' (contractionResidualWhite h j)⟫_ℂ -
      ⟪A (contractionResidualBlack h i), B (contractionResidualWhite h j)⟫_ℂ‖ ≤ e) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪A i, B j⟫_ℂ
    let C' : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪A' i, B' j⟫_ℂ
    let J (D : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w D t h).det
    ‖J C' - J C‖ ≤
        ((q - S.toList.length : ℕ) : ℝ) ^ 2 * e := by
  classical
  intro C C' J
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  letI : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict cube) :=
    ⟨by simp [cube, Real.volume_Icc_pi]⟩
  have hpoint (t : S → ℝ) :
      ‖(wickResidualMatrix S b w C' t h).det - (wickResidualMatrix S b w C t h).det‖ ≤
        ((q - S.toList.length : ℕ) : ℝ) ^ 2 * e := by
    let G := forestEdgeSetGraph (fun x : ForestPair V => x.1.1) (fun x => x.1.2) S
    let p := forestEdgeParameters (fun x : ForestPair V => x.1.1) (fun x => x.1.2) S t
    obtain ⟨v, hv, hvnorm⟩ := forestInterpolation_exists_complex_unit_gram G p
    let L i := b (contractionResidualBlack h i)
    let R j := w (contractionResidualWhite h j)
    have hw i j : ‖(forestInterpolation G p (L i) (R j) : ℂ)‖ ≤ 1 := by
      rw [← hv]
      exact (norm_inner_le_norm _ _).trans_eq (by rw [hvnorm, hvnorm, one_mul])
    refine finiteVolumeGram_det_sub_le _ _
      (fun i => A (contractionResidualBlack h i) ⊗ₜ[ℂ] v (L i))
      (fun j => B (contractionResidualWhite h j) ⊗ₜ[ℂ] v (R j))
      (fun i => A' (contractionResidualBlack h i) ⊗ₜ[ℂ] v (L i))
      (fun j => B' (contractionResidualWhite h j) ⊗ₜ[ℂ] v (R j))
      ?_ ?_ ?_ ?_ ?_ ?_ e ?_
    · intro i j
      rw [TensorProduct.inner_tmul, hv]
      exact mul_comm _ _
    · intro i j
      rw [TensorProduct.inner_tmul, hv]
      exact mul_comm _ _
    · intro i
      simpa only [TensorProduct.norm_tmul, hvnorm, mul_one] using hA (contractionResidualBlack h i)
    · intro j
      simpa only [TensorProduct.norm_tmul, hvnorm, mul_one] using hB (contractionResidualWhite h j)
    · intro i
      simpa only [TensorProduct.norm_tmul, hvnorm, mul_one] using hA' (contractionResidualBlack h i)
    · intro j
      simpa only [TensorProduct.norm_tmul, hvnorm, mul_one] using hB' (contractionResidualWhite h j)
    · intro i j
      simp only [Matrix.sub_apply, wickResidualMatrix, C, C', ← mul_sub]
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hw i j) (norm_nonneg _)).trans
        (by simpa only [one_mul] using he i j)
  have hi (D : Matrix (Fin q) (Fin q) ℂ) :
      IntegrableOn (fun t => (wickResidualMatrix S b w D t h).det) cube := by
    simpa only [cube, eval_contractionHistoryMinor] using
      integrableOn_contractionHistoryMinor hS b w D h
  change ‖(∫ t in cube, (wickResidualMatrix S b w C' t h).det) -
      ∫ t in cube, (wickResidualMatrix S b w C t h).det‖ ≤ _
  rw [← integral_sub (hi C') (hi C)]
  have h := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := MeasureTheory.volume.restrict cube) (Filter.Eventually.of_forall hpoint)
  simpa [cube, Real.volume_Icc_pi, MeasureTheory.Measure.real] using h

/-- A residual BBF integral of unit Gram vectors has modulus at most one. -/
theorem wickResidualIntegral_unit_le
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (A B : Fin q → H)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) :
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w (fun i j => ⟪A i, B j⟫_ℂ) t h).det‖ ≤ 1 := by
  refine (firstTreeResidualIntegral_le S b w A B h).trans ?_
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ 1 * ∏ j, ‖B (contractionResidualWhite h j)‖ :=
      mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hA _))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ 1 := by
      rw [one_mul]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hB _)

/-- On a single lifted configuration the full residual BBF integral
pays either the degree reserve or the spatial reserve. Both branches
leave the absolute endpoint and line weights available for summation. -/
theorem wickResidualIntegral_lift_defect_le
    {V H E : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q degree : ℕ} (S : Finset (ForestPair V)) (b w : Fin q → V)
    (hS : S ∈ wickSpanningTrees (V := V)) (h : ContractionHistory q S.toList.length)
    (hdegree : q - S.toList.length ≤ degree)
    (A B : Fin q → H) (A' B' : Fin q → E)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1)
    (K c R len : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hlen : 0 ≤ len)
    (hshort : len < R → ∀ i j,
      ‖⟪A' (contractionResidualBlack h i), B' (contractionResidualWhite h j)⟫_ℂ -
        ⟪A (contractionResidualBlack h i), B (contractionResidualWhite h j)⟫_ℂ‖ ≤
        K * Real.exp (-c * R)) :
    let J (D : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w D t h).det
    (4 / 5 : ℝ) ^ degree * ‖J (fun i j => ⟪A' i, B' j⟫_ℂ) - J (fun i j => ⟪A i, B j⟫_ℂ)‖ ≤
      (max (250 * K) 2 * Real.exp (-c * R)) * Real.exp (c * len) := by
  intro J
  let r := (4 / 5 : ℝ) ^ degree
  let e := Real.exp (-c * R)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hC : 0 ≤ max (250 * K) 2 := by linarith [le_max_right (250 * K) (2 : ℝ)]
  by_cases hs : len < R
  · have hd := wickResidualIntegral_sub_le S b w hS h A B A' B' hA hB hA' hB'
      (K * e) (hshort hs)
    have hcnt : ((q - S.toList.length : ℕ) : ℝ) ^ 2 * r ≤ 250 := by
      simpa only [r, Nat.cast_zero, zero_add] using
        jetPropagatorMark_degreeReserve degree 0 (q - S.toList.length) (by simpa using hdegree)
    have he : 0 ≤ K * e := mul_nonneg hK (Real.exp_pos _).le
    calc
      _ ≤ r * (((q - S.toList.length : ℕ) : ℝ) ^ 2 * (K * e)) :=
        mul_le_mul_of_nonneg_left hd hr
      _ = (((q - S.toList.length : ℕ) : ℝ) ^ 2 * r) * (K * e) := by ring
      _ ≤ 250 * (K * e) := mul_le_mul_of_nonneg_right hcnt he
      _ = (250 * K) * e := by ring
      _ ≤ max (250 * K) 2 * e := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hC (Real.exp_pos _).le)
        (Real.one_le_exp (mul_nonneg hc hlen))
  · have ht := wickResidualIntegral_unit_le S b w h A' B' hA' hB'
    have hb := wickResidualIntegral_unit_le S b w h A B hA hB
    have hres : 1 ≤ e * Real.exp (c * len) := by
      dsimp only [e]
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hs) hc]
    calc
      _ ≤ r * (1 + 1) := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add ht hb)) hr
      _ ≤ 1 * (1 + 1) := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 2 := by norm_num
      _ ≤ max (250 * K) 2 * 1 := by simpa only [mul_one] using le_max_right (250 * K) (2 : ℝ)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hres hC

/-- Combine the tree-line and residual-block marks on the same lift.
The unmarked factors use the same positive line majorants. -/
theorem finiteVolumeBBF_treeDet_sub_le
    {ι : Type*} [Fintype ι] {n : ℕ}
    (t p : ι → ℂ) (A : ι → ℝ) (M M' : Matrix (Fin n) (Fin n) ℂ)
    (e : ℝ) (he : 0 ≤ e)
    (ht : ∀ i, ‖t i‖ ≤ A i) (hp : ∀ i, ‖p i‖ ≤ A i)
    (hd : ∀ i, ‖t i - p i‖ ≤ e * A i)
    (hM : ‖M.det‖ ≤ 1) (hdet : ‖M'.det - M.det‖ ≤ (n : ℝ) ^ 2 * e) :
    ‖M'.det * (∏ i, t i) - M.det * (∏ i, p i)‖ ≤
      ((Fintype.card ι : ℝ) + (n : ℝ) ^ 2) * e * ∏ i, A i := by
  have hprod : ‖∏ i, t i‖ ≤ ∏ i, A i := by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ht i
  have htelescope := norm_prod_sub_le_marked Finset.univ t p A e he
    (fun i _ => ht i) (fun i _ => hp i) (fun i _ => hd i)
  rw [Finset.card_univ] at htelescope
  rw [show M'.det * (∏ i, t i) - M.det * (∏ i, p i) =
    (M'.det - M.det) * (∏ i, t i) +
    M.det * ((∏ i, t i) - (∏ i, p i)) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ ((n : ℝ) ^ 2 * e) * (∏ i, A i) +
        1 * ((Fintype.card ι : ℝ) * e * (∏ i, A i)) :=
      add_le_add (mul_le_mul hdet hprod (norm_nonneg _) (by positivity))
        (mul_le_mul hM htelescope (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Lift the complete product of the incoming endpoint rows of one
selection. The signed image sum keeps all endpoint phases and all
original complete-word coordinates. -/
theorem JetKernel.periodizedRelativeRow_product_hasSum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Γ : AddSubgroup (ℤ × ℤ))
    (d : Fin r → ℕ) (K : Fin r → JetKernel p)
    (a : (i : Fin r) → Fin (d i + 2) → JetLeg)
    (τ : (i : Fin r) → Fin (d i + 1) → AddChar Γ ℂ)
    (hτ : ∀ i j γ, ‖τ i j γ‖ = 1)
    (x : (i : Fin r) → Fin (d i + 1) → (ℤ × ℤ) ⧸ Γ)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    HasSum (fun γ : (i : Fin r) → Fin (d i + 1) → Γ =>
      ∏ i, (∏ j, τ i j (γ i j)) *
        (K i).value (d i + 2) (a i)
          (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (x i, γ i))))
      (∏ i, (K i).periodizedRelativeRow Γ (d i + 1) (a i) (τ i) (x i)) := by
  let F (i : Fin r) (γ : Fin (d i + 1) → Γ) :=
    (∏ j, τ i j (γ j)) * (K i).value (d i + 2) (a i)
      (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (x i, γ)))
  have hF (i : Fin r) : Summable (fun γ => ‖F i γ‖) :=
    (K i).periodizedRelativeRow_summable Γ (d i) (a i) (τ i) (hτ i) (x i)
      hκ hρ hs (hK i)
  exact jetWick_split_product_hasSum F _ hF (fun i => (hF i).of_norm.hasSum)

/-- The actual differentiated shell lines have an absolutely
summable image expansion. Its consistent part is the anchored
planar sum, with the original interpolation and fermionic scalar
carried by `sign`. -/
theorem sourceRGShellBounds_shellProduct_eq_planar_add_winding
    {V : Type*} {n : ℕ} (Γ : AddSubgroup (ℤ × ℤ))
    (root : V) (head tail : Fin n → V)
    (hconnected : ∀ v, Relation.ReflTransGen (finiteVolumeImageAdjacent head tail) root v)
    (x : V → ℤ × ℤ) (τ : Fin n → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ e z, ‖τ e z‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (w : Fin n → Fin 2) (m m' : Fin n → JetMultiIndex) (sign : ℂ) :
    let f := fun e => jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u))
      (m e) (m' e) (w e)
    let χ := fun e => (τ e).compAddMonoidHom Γ.subtype
    let consistent := fun γ : Fin n → Γ => ∃ η : {η : V → Γ // η root = 0},
      ∀ e, γ e = η.val (head e) - η.val (tail e)
    sign * (∏ e, infraredTorusImageCovariance Γ (τ e) (f e) (x (head e) - x (tail e))) =
      (∑' η : {η : V → Γ // η root = 0}, sign * ∏ e,
        (χ e (η.val (head e)) * χ e (-η.val (tail e))) *
          f e ((x (head e) + (η.val (head e)).val) -
            (x (tail e) + (η.val (tail e)).val))) +
      ∑' γ, if consistent γ then 0 else sign * ∏ e,
        χ e (γ e) * f e (x (head e) - x (tail e) + (γ e).val) := by
  intro f χ consistent
  obtain ⟨S⟩ := hg.1.2
  have hs (e : Fin n) : Summable (fun z => ‖f e z‖) := by
    have hf (z : ℤ × ℤ) :
        (sourceRGShellPairing D g).value ((jetBlackLabel (w e), m e), z)
          ((jetWhiteLabel (w e), m' e), 0) = f e z := by
      dsimp only [f]
      generalize w e = ω
      fin_cases ω <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
    have h := S.line_summable (jetBlackLabel (w e), m e) (jetWhiteLabel (w e), m' e)
    simp_rw [hf] at h
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _) fun z =>
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _)))
  have hsum (e : Fin n) : Summable (fun γ : Γ =>
      ‖χ e γ * f e (x (head e) - x (tail e) + γ.val)‖) := by
    simp only [χ, AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, norm_mul, hτ, one_mul]
    exact (hs e).comp_injective (fun i j h => Subtype.ext (add_left_cancel h))
  simp_rw [infraredTorusImageCovariance_eq_image_sum]
  exact finiteVolumeShellProduct_eq_planar_add_winding Γ root head tail hconnected x χ f sign hsum

/-- Every lifted vertex lies within the total charged length of the
rooted BBF tree. A charge can include the offsets from the endpoint
anchors to the two occurrences joined by the parent line. -/
theorem finiteVolumeBBF_treeAnchor_radius_le
    {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (x : V → E)
    (length : {v : V // v ≠ root} → ℝ)
    (hstep : ∀ v, ‖x v.val - x (renormalizedAnchorParent G hc root v)‖ ≤ length v)
    (v : V) :
    ‖x v - x root‖ ≤ ∑ j, length j := by
  have hnonneg (j : {v : V // v ≠ root}) : 0 ≤ length j :=
    (norm_nonneg _).trans (hstep j)
  let depth (j : V) := G.dist j root
  let layer (n : ℕ) := Finset.univ.filter (fun j : {v : V // v ≠ root} => depth j.val ≤ n)
  have haux (n : ℕ) (y : V) (hy : depth y = n) :
      ‖x y - x root‖ ≤ ∑ j ∈ layer n, length j := by
    induction n using Nat.strong_induction_on generalizing y with
    | h n ih =>
      by_cases hr : y = root
      · subst y
        simpa only [sub_self, norm_zero] using
          (Finset.sum_nonneg (fun j _ => hnonneg j) :
            (0 : ℝ) ≤ ∑ j ∈ layer n, length j)
      · let j : {v : V // v ≠ root} := ⟨y, hr⟩
        let p := renormalizedAnchorParent G hc root j
        have hp : depth p < n := hy ▸ renormalizedAnchorParent_decreases G hc root j
        have hj : j ∈ layer n := by simp [layer, j, hy]
        have hsub : layer (depth p) ⊆ (layer n).erase j := by
          intro u hu
          have hu' : depth u.val ≤ depth p := (Finset.mem_filter.mp hu).2
          apply Finset.mem_erase.mpr
          refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'.trans hp.le⟩⟩
          intro he
          subst u
          change depth y ≤ depth p at hu'
          omega
        calc
          _ = ‖(x y - x p) + (x p - x root)‖ := by rw [sub_add_sub_cancel]
          _ ≤ length j + ∑ u ∈ layer (depth p), length u :=
            (norm_add_le _ _).trans (add_le_add (hstep j) (ih _ hp p rfl))
          _ ≤ length j + ∑ u ∈ (layer n).erase j, length u :=
            add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun u _ _ => hnonneg u))
          _ = _ := Finset.add_sum_erase _ _ hj
  exact (haux (depth v) v rfl).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnonneg j))

/-- A long anchored lift pays the root-scale reserve from the same
parent-line and endpoint charges, with each charge counted once. -/
theorem finiteVolumeBBF_treeAnchor_reserve
    {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]
    (G : SimpleGraph V) (hc : G.Connected) (root : V) (x : V → E)
    (length scale : {v : V // v ≠ root} → ℝ)
    (hstep : ∀ v, ‖x v.val - x (renormalizedAnchorParent G hc root v)‖ ≤ length v)
    (N s : ℝ) (hs : 0 ≤ s) (hscale : ∀ v, s ≤ scale v)
    (v : V) (hv : N ≤ ‖x v - x root‖) :
    Real.sqrt (N * s) ≤ ∑ j, Real.sqrt (scale j * length j) := by
  rw [mul_comm N s]
  exact finiteVolumeWinding_sqrt_length_le Finset.univ s length scale hs
    (fun j _ => (norm_nonneg _).trans (hstep j)) (fun j _ => hscale j) N
    (hv.trans (finiteVolumeBBF_treeAnchor_radius_le G hc root x length hstep v))

/-- Split the selected quotient tree into the anchored planar integral
and the signed residual difference. Sum the defect using one positive
envelope on the anchored images. The matrices can be the full
interpolated residual blocks of a BBF integrand. -/
theorem finiteVolumeBBF_treeImages_det_defect_le
    {V : Type*} [Fintype V] {root : V} [DecidablePred (· ≠ root)]
    (Γ : AddSubgroup (ℤ × ℤ)) (G : SimpleGraph V) (hc : G.Connected)
    (head tail : {v : V // v ≠ root} → V)
    (howner : ∀ v,
      (head v = v.val ∧ tail v = renormalizedAnchorParent G hc root v) ∨
      (head v = renormalizedAnchorParent G hc root v ∧ tail v = v.val))
    (x y : {v : V // v ≠ root} → ℤ × ℤ)
    (l r : {v : V // v ≠ root} → Γ)
    (τ : {v : V // v ≠ root} → AddChar Γ ℂ)
    (g : {v : V // v ≠ root} → (ℤ × ℤ) → ℂ)
    {n : ℕ} (torus bulk : {η : V → Γ // η root = 0} → Matrix (Fin n) (Fin n) ℂ)
    (short : {η : V → Γ // η root = 0} → Prop)
    (length envelope : {η : V → Γ // η root = 0} → ℝ)
    (degree : ℕ) (K c N s B : ℝ) (hK : 0 ≤ K) (hc' : 0 ≤ c)
    (hdegree : Fintype.card {v : V // v ≠ root} + n ≤ degree)
    (hsum : Summable envelope) (henv : ∀ η, 0 ≤ envelope η) (hB : (∑' η, envelope η) ≤ B) :
    let e := finiteVolumeBBFAnchorImageEquiv G hc root (fun v => head v = v.val)
      (fun v => l v - r v)
    let W := fun η : {η : V → Γ // η root = 0} => ∏ v,
      (τ v (l v + η.val (head v)) * τ v (-(r v + η.val (tail v)))) *
        g v ((x v + (l v + η.val (head v)).val) -
          (y v + (r v + η.val (tail v)).val))
    Summable (fun η => (torus η).det * W η) →
    Summable (fun η => (bulk η).det * W η) →
    (∀ η, short η →
      ‖((torus η).det - (bulk η).det) * W η‖ ≤
        (K * Real.exp (-c * Real.sqrt (N * s))) *
        (((Fintype.card {v : V // v ≠ root} : ℝ) + (n : ℝ) ^ 2) *
          (4 / 5 : ℝ) ^ degree) * envelope η) →
    (∀ η, ¬ short η → Real.sqrt (N * s) ≤ length η) →
    (∀ η, ¬ short η →
      Real.exp (c * length η) * (‖(torus η).det * W η‖ + ‖(bulk η).det * W η‖) ≤ envelope η) →
    ‖(∑' γ, (torus (e.symm γ)).det * ∏ v, τ v (γ v) * g v (x v - y v + (γ v).val)) -
      (∑' η, (bulk η).det * W η)‖ ≤
      (max (250 * K) 1 * Real.exp (-c * Real.sqrt (N * s))) * B := by
  intro e W ht hp hshort hlength hlong
  rw [finiteVolumeBBF_treeImages_tsum Γ G hc head tail howner x y l r τ g
    (fun η => (torus η).det)]
  exact (finiteVolumeBBF_defect_tsum_le_of_liftEnvelope short
    (fun η => (torus η).det * W η) (fun η => (bulk η).det * W η)
    (fun _ => degree) (fun _ => Fintype.card {v : V // v ≠ root}) (fun _ => n)
    length envelope K c N s B hK hc' (fun _ => hdegree) hsum henv hB ht hp
    (fun η hη => by rw [← sub_mul]; exact hshort η hη) hlength hlong).2.2

/-- The long-lift part of a normalized BBF integrand is bounded by
the product of the absolute weighted masses of its independent
rows. The rows may include both selected tree lines and endpoints.
Gram–Hadamard is applied to the full residual block at each lift. -/
theorem finiteVolumeBBF_longLift_gram_mass
    {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Y : I → Type*} {n : ℕ}
    (F : (i : I) → Y i → ℂ) (len : (i : I) → Y i → ℝ)
    (M : ((i : I) → Y i) → Matrix (Fin n) (Fin n) ℂ)
    (A B : ((i : I) → Y i) → Fin n → H)
    (hM : ∀ y a b, M y a b = ⟪A y a, B y b⟫_ℂ)
    (hA : ∀ y a, ‖A y a‖ ≤ 1) (hB : ∀ y b, ‖B y b‖ ≤ 1)
    (wind : ((i : I) → Y i) → Prop) (c N s : ℝ) (hc : 0 ≤ c)
    (hwind : ∀ y, wind y → Real.sqrt (N * s) ≤ ∑ i, len i (y i))
    (L : I → ℝ)
    (hF : ∀ i, Summable (fun z => ‖F i z‖ * Real.exp (c * len i z)))
    (hL : ∀ i, (∑' z, ‖F i z‖ * Real.exp (c * len i z)) ≤ L i) :
    let term := fun y => if wind y then (M y).det * ∏ i, F i (y i) else 0
    Summable (fun y => ‖term y‖) ∧
      (∑' y, ‖term y‖) ≤ Real.exp (-c * Real.sqrt (N * s)) * ∏ i, L i := by
  classical
  intro term
  let W : (i : I) → Y i → ℝ := fun i z => ‖F i z‖ * Real.exp (c * len i z)
  let reserve := Real.exp (-c * Real.sqrt (N * s))
  obtain ⟨hs, hsum⟩ := jetKernelOneStep_fintype_product_rows W L
    (fun _ _ => by dsimp [W]; positivity) hF hL
  have hpoint (y : (i : I) → Y i) : ‖term y‖ ≤ reserve * ∏ i, W i (y i) := by
    by_cases hy : wind y
    · have hm : M y = Matrix.of (fun a b => ⟪A y a, B y b⟫_ℂ) := by
        ext a b
        exact hM y a b
      have hdet : ‖(M y).det‖ ≤ 1 := by
        rw [hm]
        exact shortMemory_normalized_gram_det_le_one (A y) (B y) (hA y) (hB y)
      have hres : 1 ≤ reserve * Real.exp (∑ i, c * len i (y i)) := by
        rw [← Finset.mul_sum, ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (hwind y hy) hc]
      simp only [term, ite_eq_left hy, norm_mul, norm_prod, W, Finset.prod_mul_distrib,
        ← Real.exp_sum]
      calc
        _ ≤ 1 * ∏ i, ‖F i (y i)‖ :=
          mul_le_mul_of_nonneg_right hdet (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ ≤ (reserve * Real.exp (∑ i, c * len i (y i))) * ∏ i, ‖F i (y i)‖ :=
          mul_le_mul_of_nonneg_right hres (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = _ := by ring
    · simp only [term, ite_eq_right hy, norm_zero]
      dsimp [W, reserve]
      positivity
  have hmajor := hs.mul_left reserve
  have habs := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨habs, (habs.tsum_le_tsum hpoint hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

/-- Spend the additional spatial exponent on the length of the
actual image and keep the original quotient weight. The sum is over
individually normed images, including at zeros of the signed row. -/
theorem finiteVolumeBBF_absolute_line_images_with_reserve_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (f : ℤ × ℤ → ℂ) (κ c s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hf : Summable (fun x => ‖f x‖ * jetKernelOneStepLineWeight (κ + c) s x)) :
    (∑ q : (ℤ × ℤ) ⧸ Γ,
      (∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ *
        jetKernelOneStepLineWeight c s (infraredTorusImageEquiv Γ (q, γ))) *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      ∑' x, ‖f x‖ * jetKernelOneStepLineWeight (κ + c) s x := by
  let F (x : ℤ × ℤ) := (jetKernelOneStepLineWeight c s x : ℂ) * f x
  have hw (x : ℤ × ℤ) :
      ‖F x‖ = ‖f x‖ * jetKernelOneStepLineWeight c s x := by
    dsimp only [F, jetKernelOneStepLineWeight]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  have hsplit (x : ℤ × ℤ) :
      ‖F x‖ * jetKernelOneStepLineWeight κ s x =
        ‖f x‖ * jetKernelOneStepLineWeight (κ + c) s x := by
    rw [hw, mul_assoc]
    unfold jetKernelOneStepLineWeight
    rw [← Real.exp_add]
    congr 2
    ring
  have hF : Summable (fun x => ‖F x‖ * jetKernelOneStepLineWeight κ s x) :=
    hf.congr (fun x => (hsplit x).symm)
  have h := finiteVolumeBBF_absolute_line_images_le Γ F κ s hκ hs hF
  simp_rw [hsplit] at h
  simpa only [hw] using h

/-- Absolute lifted rows of the actual differentiated shell retain
the line constant after spending the reserved exponent. -/
theorem sourceRGShellBounds_absolute_line_images_with_reserve_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c c₁ cΓ : ℝ) (hκ : 0 ≤ κ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g)
    (w : Fin 2) (m m' : JetMultiIndex) :
    let s := infraredScale D.shell k
    let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
    (∑ q : (ℤ × ℤ) ⧸ Γ,
      (∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ *
        jetKernelOneStepLineWeight c s (infraredTorusImageEquiv Γ (q, γ))) *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
      c₁ * s ^ (m.order + m'.order) / s := by
  intro s f
  obtain ⟨S⟩ := hg.1.2
  have he (x : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, m), x) ((jetWhiteLabel w, m'), 0) =
        f x := by
    fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, f]
  have hs := S.line_summable (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hb := S.line_bound (jetBlackLabel w, m) (jetWhiteLabel w, m')
  simp_rw [he] at hs hb
  exact (finiteVolumeBBF_absolute_line_images_with_reserve_le Γ f κ c s hκ S.scale_pos.le hs).trans hb

universe v

/-- In a BBF tree the forest interpolation preserves the unit bounds
on the residual rows, uniformly in every lifted configuration. -/
theorem finiteVolumeBBF_longLift_interpolated_mass
    {I H : Type*} {V : Type v} [Fintype I] [Fintype V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Y : I → Type*} {n : ℕ}
    (T : SimpleGraph V) (hT : T.IsTree) (t : Sym2 V → ℝ)
    (ht : ∀ e ∈ T.edgeSet, t e ∈ Set.Icc (0 : ℝ) 1)
    (F : (i : I) → Y i → ℂ) (len : (i : I) → Y i → ℝ)
    (left right : Fin n → V)
    (A B : ((i : I) → Y i) → Fin n → H)
    (hA : ∀ y a, ‖A y a‖ ≤ 1) (hB : ∀ y b, ‖B y b‖ ≤ 1)
    (wind : ((i : I) → Y i) → Prop) (c N s : ℝ) (hc : 0 ≤ c)
    (hwind : ∀ y, wind y → Real.sqrt (N * s) ≤ ∑ i, len i (y i))
    (L : I → ℝ)
    (hF : ∀ i, Summable (fun z => ‖F i z‖ * Real.exp (c * len i z)))
    (hL : ∀ i, (∑' z, ‖F i z‖ * Real.exp (c * len i z)) ≤ L i) :
    let M := fun y => Matrix.of fun a b => ⟪A y a, B y b⟫_ℂ *
      (forestInterpolation T t (left a) (right b) : ℂ)
    let term := fun y => if wind y then (M y).det * ∏ i, F i (y i) else 0
    Summable (fun y => ‖term y‖) ∧
      (∑' y, ‖term y‖) ≤ Real.exp (-c * Real.sqrt (N * s)) * ∏ i, L i := by
  intro M term
  obtain ⟨u, hu, hunit, _, _, _, _, _⟩ :=
    truncatedExpectationGramInterpolation.{v, 0, 0, 0, 0} T hT t ht
  exact finiteVolumeBBF_longLift_gram_mass F len M
    (fun y a => A y a ⊗ₜ[ℂ] u (left a)) (fun y b => B y b ⊗ₜ[ℂ] u (right b))
    (fun y a b => by simp [M, TensorProduct.inner_tmul, hu])
    (fun y a => by simpa only [TensorProduct.norm_tmul, hunit, mul_one] using hA y a)
    (fun y b => by simpa only [TensorProduct.norm_tmul, hunit, mul_one] using hB y b)
    wind c N s hc hwind L hF hL

/-- Sum the long-lift BBF terms over the quotient displacement and
period of every tree line. The bound pays the quotient weight and the
reserve from the same bulk weighted line mass. -/
theorem finiteVolumeBBF_longLift_quotientTree_le
    {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n : ℕ}
    (f : I → ℤ × ℤ → ℂ) (τ : I → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ i x, ‖τ i x‖ = 1)
    (κ c N s : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (L : I → ℝ)
    (hf : ∀ i, Summable (fun x => ‖f i x‖ * jetKernelOneStepLineWeight (κ + c) s x))
    (hL : ∀ i, (∑' x, ‖f i x‖ * jetKernelOneStepLineWeight (κ + c) s x) ≤ L i) :
    let Z := I → ((ℤ × ℤ) ⧸ Γ) × Γ
    let image := infraredTorusImageEquiv Γ
    let len := fun (z : ((ℤ × ℤ) ⧸ Γ) × Γ) =>
      Real.sqrt (s * ‖rgIntegerDisplacement (image z)‖)
    ∀ (M : Z → Matrix (Fin n) (Fin n) ℂ) (A B : Z → Fin n → H)
      (_ : ∀ y a b, M y a b = ⟪A y a, B y b⟫_ℂ)
      (_ : ∀ y a, ‖A y a‖ ≤ 1) (_ : ∀ y b, ‖B y b‖ ≤ 1)
      (wind : Z → Prop) (_ : ∀ y, wind y → Real.sqrt (N * s) ≤ ∑ i, len (y i)),
      let term := fun y => if wind y then (M y).det * ∏ i,
        (Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ (y i).1)) : ℂ) *
          (τ i (image (y i)) * f i (image (y i))) else 0
      Summable (fun y => ‖term y‖) ∧
        (∑' y, ‖term y‖) ≤ Real.exp (-c * Real.sqrt (N * s)) * ∏ i, L i := by
  classical
  intro Z image len M A B hM hA hB wind hwind term
  let F (i : I) (z : ((ℤ × ℤ) ⧸ Γ) × Γ) :=
    (Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ z.1)) : ℂ) *
      (τ i (image z) * f i (image z))
  have hdom (i : I) (z : ((ℤ × ℤ) ⧸ Γ) × Γ) :
      ‖F i z‖ * Real.exp (c * len z) ≤
        ‖f i (image z)‖ * jetKernelOneStepLineWeight (κ + c) s (image z) := by
    have hdist := finiteVolumeJetDistance_le_lift Γ (image z)
    rw [show ((image z : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ) = z.1 from
      infraredTorusImageEquiv_quotient Γ z.1 z.2] at hdist
    have hnorm : ‖F i z‖ = ‖f i (image z)‖ *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ z.1)) := by
      simp only [F, norm_mul, hτ, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_comm _ _
    rw [hnorm, mul_assoc, ← Real.exp_add]
    unfold jetKernelOneStepLineWeight
    dsimp only [len]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hdist hs)) hκ]
  have hsum (i : I) :
      Summable (fun z => ‖F i z‖ * Real.exp (c * len z)) :=
    ((hf i).comp_injective image.injective).of_nonneg_of_le
      (fun _ => by positivity) (hdom i)
  refine finiteVolumeBBF_longLift_gram_mass F (fun _ => len) M A B hM hA hB
    wind c N s hc hwind L hsum (fun i => ?_)
  exact ((hsum i).tsum_le_tsum (hdom i) ((hf i).comp_injective image.injective)).trans
    ((image.tsum_eq _).trans_le (hL i))

/-- Weighted mass of the individual endpoint lifts in the same
relative-position coordinates as the signed periodization. -/
theorem finiteVolumeBBF_absolute_endpoint_images_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (f : (ι → ℤ × ℤ) → ℂ) (W : (ι → ℤ × ℤ) → ℝ)
    (V : (ι → (ℤ × ℤ) ⧸ Γ) → ℝ)
    (hV : ∀ q, 0 ≤ V q)
    (hweight : ∀ q γ, V q ≤ W (finiteVolumeRelativeImageEquiv Γ ι (q, γ)))
    (hf : Summable (fun x => W x * ‖f x‖)) :
    (∑ q, ∑' γ, V q * ‖f (finiteVolumeRelativeImageEquiv Γ ι (q, γ))‖) ≤
      ∑' x, W x * ‖f x‖ := by
  let e := finiteVolumeRelativeImageEquiv Γ ι
  let T (z : (ι → (ℤ × ℤ) ⧸ Γ) × (ι → Γ)) := V z.1 * ‖f (e z)‖
  let M (z : (ι → (ℤ × ℤ) ⧸ Γ) × (ι → Γ)) := W (e z) * ‖f (e z)‖
  have hM : Summable M := hf.comp_injective e.injective
  have hTM z : T z ≤ M z :=
    mul_le_mul_of_nonneg_right (hweight z.1 z.2) (norm_nonneg _)
  have hT : Summable T := hM.of_nonneg_of_le (fun z => mul_nonneg (hV z.1) (norm_nonneg _)) hTM
  calc
    _ = ∑' z, T z := by rw [hT.tsum_prod, tsum_fintype]
    _ ≤ ∑' z, M z := hT.tsum_le_tsum hTM hM
    _ = _ := e.tsum_eq (fun x => W x * ‖f x‖)

/-- Charge the endpoint part of the winding reserve before summing its
absolute lifts. The bound is the original sector norm with the larger
spatial exponent, with the same derivative powers and anchor. -/
theorem JetKernel.absoluteEndpointImages_sector_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (n : ℕ) (a : Fin (n + 2) → JetLeg) {κ c ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt (κ + c) ρ s) :
    let x := fun q γ => Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q, γ))
    ENNReal.ofReal (∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ,
      (s ^ jetWordOrder a *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) *
      ∑' γ : Fin (n + 1) → Γ, jetPositionWeight c s (x q γ) * ‖K.value (n + 2) a (x q γ)‖) ≤
        K.sectorNorm (κ + c) s (n + 1) a := by
  classical
  intro x
  let bulk (z : Fin (n + 1) → ℤ × ℤ) := K.value (n + 2) a (Fin.cons 0 z)
  let F (z : Fin (n + 1) → ℤ × ℤ) := (jetPositionWeight c s (Fin.cons 0 z) : ℂ) * bulk z
  let W (z : Fin (n + 1) → ℤ × ℤ) := s ^ jetWordOrder a * jetPositionWeight κ s (Fin.cons 0 z)
  let V (q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) := s ^ jetWordOrder a *
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))
  have hf z : ‖F z‖ = jetPositionWeight c s (Fin.cons 0 z) * ‖bulk z‖ := by
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact congrArg (fun r => r * ‖bulk z‖) (abs_of_pos (Real.exp_pos _))
  have hmul z : W z * ‖F z‖ =
      ‖bulk z‖ * (s ^ jetWordOrder a * jetPositionWeight (κ + c) s (Fin.cons 0 z)) := by
    rw [hf]
    unfold W jetPositionWeight
    simp only [add_mul, Real.exp_add]
    ring
  let e := jetAnchoredTailEquiv (n + 1)
  have hsum : Summable (fun z => W z * ‖F z‖) := by
    simp_rw [hmul]
    exact e.summable_iff.mpr (hK.weighted_summable hρ hs n a)
  have hV q : 0 ≤ V q := by dsimp [V]; positivity
  have hweight q γ : V q ≤ W (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q, γ)) := by
    have he : (fun i => (x q γ i : (ℤ × ℤ) ⧸ Γ)) = Fin.cons 0 q := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [x]
      · exact infraredTorusImageEquiv_quotient Γ (q j) (γ j)
    have hd := finiteVolumeJetDiameter_le_lift Γ (x q γ)
    rw [he] at hd
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs.le)) hκ)) (by positivity)
  have h := finiteVolumeBBF_absolute_endpoint_images_le Γ F W V hV hweight hsum
  have hsum' : (∑ q, V q * ∑' γ, ‖F (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q, γ))‖) ≤
      ∑' z, W z * ‖F z‖ := by
    simpa only [tsum_mul_left] using h
  have heq : (∑ q, V q * ∑' γ, ‖F (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))
      (q, γ))‖) = ∑ q, V q * ∑' γ, jetPositionWeight c s (x q γ) *
        ‖K.value (n + 2) a (x q γ)‖ := by
    simp only [hf, x, bulk]
  rw [← heq]
  exact (ENNReal.ofReal_le_ofReal hsum').trans_eq (by
    have hnonneg z : 0 ≤ W z * ‖F z‖ :=
      mul_nonneg (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le) (norm_nonneg _)
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
      K.sectorNorm_eq_at (κ + c) s (n + 1) a 0]
    simp only [add_zero]
    rw [← e.tsum_eq (fun z => ENNReal.ofReal (‖K.value (n + 2) a z.val‖ *
      (s ^ jetWordOrder a * jetPositionWeight (κ + c) s z.val)))]
    exact tsum_congr fun z => congrArg ENNReal.ofReal (hmul z))

/-- Expand the actual gauged input of the periodized chart over
independent endpoint lifts. The same leg character supplies the
quotient gauge and the period phase. -/
theorem finiteVolumeBBFPhysicalInput_periodizedChart
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (n : ℕ) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :
    let χ := fun (a : JetLeg) => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    let z := fun (γ : Fin (n + 1) → Γ) =>
      finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) ((fun j => x j.succ - x 0), γ)
    finiteVolumeBBFPhysicalInput Γ τ κ ρ s u n b α x =
      if jetKernelOneStepWordColorMask b α then
        ∑' γ, V.value (n + 2) α (Fin.cons 0 (z γ)) * ∏ j, χ (α j.succ) (z γ j)
      else 0 := by
  intro χ phase hphase u z
  have hdecode := (V.periodizedChart_norm_le Γ phase hphase κ ρ s hκ hρ hs hV).1
  let q : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ := fun j => x j.succ - x 0
  change finiteVolumeBBFPhysicalInput Γ τ κ ρ s u n b α x =
    if jetKernelOneStepWordColorMask b α then
      ∑' γ, V.value (n + 2) α (Fin.cons 0 (z γ)) * ∏ j, χ (α j.succ) (z γ j) else 0
  unfold finiteVolumeBBFPhysicalInput
  change (if jetKernelOneStepWordColorMask b α then
    finiteVolumeJetChartDecode Γ κ ρ s u n α q *
      ∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (q j) else 0) = _
  rw [hdecode]
  split_ifs
  · unfold JetKernel.periodizedRelativeRow finiteVolumeRelativePeriodization
    rw [← tsum_mul_right]
    apply tsum_congr
    intro γ
    have hg (j : Fin (n + 1)) :
        finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (q j) =
          χ (α j.succ) (infraredTorusImageEquiv Γ (q j, 0)) := by
      simp only [finiteVolumeBBFLegGauge, χ]
      split_ifs
      · exact (AddChar.inv_apply' _ _).symm
      · rfl
    have hz (j : Fin (n + 1)) : z γ j =
        infraredTorusImageEquiv Γ (q j, 0) + (γ j).val :=
      infraredTorusImageEquiv_add Γ (q j) (γ j)
    simp only [hz, AddChar.map_add_eq_mul, Finset.prod_mul_distrib,
      hg, phase, AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply]
    ring
  · rfl

/-- On a common lifted tree, bound the signed torus-minus-planar
residual difference by the same product of positive row masses.
Short configurations use the cofactor estimate and the degree
reserve. Each long configuration spends its spatial reserve before
summing the absolute rows. -/
theorem finiteVolumeBBF_lifted_residual_defect_le
    {I H E : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : I → Type*} {n degree : ℕ} (hdegree : n ≤ degree)
    (F : (i : I) → Y i → ℂ) (len : (i : I) → Y i → ℝ)
    (hlen : ∀ i z, 0 ≤ len i z)
    (M M' : ((i : I) → Y i) → Matrix (Fin n) (Fin n) ℂ)
    (A B : ((i : I) → Y i) → Fin n → H)
    (A' B' : ((i : I) → Y i) → Fin n → E)
    (hM : ∀ y a b, M y a b = ⟪A y a, B y b⟫_ℂ)
    (hM' : ∀ y a b, M' y a b = ⟪A' y a, B' y b⟫_ℂ)
    (hA : ∀ y a, ‖A y a‖ ≤ 1) (hB : ∀ y b, ‖B y b‖ ≤ 1)
    (hA' : ∀ y a, ‖A' y a‖ ≤ 1) (hB' : ∀ y b, ‖B' y b‖ ≤ 1)
    (short : ((i : I) → Y i) → Prop) (K c N s : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hshort : ∀ y, short y → ∀ a b,
      ‖(M' y - M y) a b‖ ≤ K * Real.exp (-c * Real.sqrt (N * s)))
    (hlong : ∀ y, ¬ short y → Real.sqrt (N * s) ≤ ∑ i, len i (y i))
    (L : I → ℝ)
    (hF : ∀ i, Summable (fun z => ‖F i z‖ * Real.exp (c * len i z)))
    (hL : ∀ i, (∑' z, ‖F i z‖ * Real.exp (c * len i z)) ≤ L i) :
    let T := fun y => ((4 / 5 : ℂ) ^ degree * (M' y).det) * ∏ i, F i (y i)
    let P := fun y => ((4 / 5 : ℂ) ^ degree * (M y).det) * ∏ i, F i (y i)
    Summable (fun y => ‖T y - P y‖) ∧
      ‖(∑' y, T y) - (∑' y, P y)‖ ≤
        (max (250 * K) 1 * Real.exp (-c * Real.sqrt (N * s))) * (2 * ∏ i, L i) := by
  classical
  intro T P
  let W : (i : I) → Y i → ℝ := fun i z => ‖F i z‖ * Real.exp (c * len i z)
  let mass (y : (i : I) → Y i) := ∏ i, W i (y i)
  let charge (y : (i : I) → Y i) := ∑ i, len i (y i)
  let r := (4 / 5 : ℝ) ^ degree
  let w := Real.exp (-c * Real.sqrt (N * s))
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnorm : ‖(4 / 5 : ℂ) ^ degree‖ = r := by
    rw [norm_pow]
    norm_num [r, norm_div]
  have hsplit (y : (i : I) → Y i) :
      mass y = (∏ i, ‖F i (y i)‖) * Real.exp (c * charge y) := by
    simp only [mass, W, Finset.prod_mul_distrib, ← Real.exp_sum, charge, Finset.mul_sum]
  have hu (y : (i : I) → Y i) : 0 ≤ ∏ i, ‖F i (y i)‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hm (y : (i : I) → Y i) : 0 ≤ mass y := by rw [hsplit]; positivity
  have hplain (y : (i : I) → Y i) : (∏ i, ‖F i (y i)‖) ≤ mass y := by
    rw [hsplit]
    exact le_mul_of_one_le_right (hu y) (Real.one_le_exp
      (mul_nonneg hc (Finset.sum_nonneg fun i _ => hlen i (y i))))
  have hgram (y : (i : I) → Y i) : ‖(M y).det‖ ≤ 1 := by
    rw [show M y = Matrix.of (fun a b => ⟪A y a, B y b⟫_ℂ) from Matrix.ext (hM y)]
    exact shortMemory_normalized_gram_det_le_one _ _ (hA y) (hB y)
  have hgram' (y : (i : I) → Y i) : ‖(M' y).det‖ ≤ 1 := by
    rw [show M' y = Matrix.of (fun a b => ⟪A' y a, B' y b⟫_ℂ) from Matrix.ext (hM' y)]
    exact shortMemory_normalized_gram_det_le_one _ _ (hA' y) (hB' y)
  have hT (y : (i : I) → Y i) : ‖T y‖ ≤ ∏ i, ‖F i (y i)‖ := by
    simp only [T, norm_mul, hnorm, norm_prod]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul hr₁ (hgram' y) (norm_nonneg _) zero_le_one) (hu y)
  have hP (y : (i : I) → Y i) : ‖P y‖ ≤ ∏ i, ‖F i (y i)‖ := by
    simp only [P, norm_mul, hnorm, norm_prod]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul hr₁ (hgram y) (norm_nonneg _) zero_le_one) (hu y)
  obtain ⟨hmass, hmass_le⟩ := jetKernelOneStep_fintype_product_rows W L
    (fun _ _ => by dsimp [W]; positivity) hF hL
  have hts : Summable T := (hmass.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun y => (hT y).trans (hplain y))).of_norm
  have hps : Summable P := (hmass.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun y => (hP y).trans (hplain y))).of_norm
  have hshortBound (y : (i : I) → Y i) (hy : short y) :
      ‖T y - P y‖ ≤ (K * w) * ((n : ℝ) ^ 2 * r) * (2 * mass y) := by
    have hdet := finiteVolumeGram_det_sub_le (M y) (M' y) (A y) (B y) (A' y) (B' y)
      (hM y) (hM' y) (hA y) (hB y) (hA' y) (hB' y)
      (K * w) (hshort y hy)
    rw [show T y - P y = ((4 / 5 : ℂ) ^ degree * ((M' y).det - (M y).det)) *
      ∏ i, F i (y i) from by dsimp [T, P]; ring, norm_mul, norm_mul, hnorm, norm_prod]
    calc
      _ ≤ (r * ((n : ℝ) ^ 2 * (K * w))) * mass y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdet hr₀) (hplain y) (hu y) (by positivity)
      _ = ((K * w) * ((n : ℝ) ^ 2 * r)) * mass y := by ring
      _ ≤ _ := by
        have hh : mass y ≤ 2 * mass y := by linarith only [hm y]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hlongBound (y : (i : I) → Y i) :
      Real.exp (c * charge y) * (‖T y‖ + ‖P y‖) ≤ 2 * mass y := by
    rw [hsplit]
    calc
      _ ≤ Real.exp (c * charge y) * ((∏ i, ‖F i (y i)‖) + ∏ i, ‖F i (y i)‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hT y) (hP y)) (Real.exp_pos _).le
      _ = _ := by ring
  obtain ⟨habs, _, hbound⟩ := finiteVolumeBBF_defect_tsum_le_of_liftEnvelope short T P
    (fun _ => degree) (fun _ => 0) (fun _ => n) charge (fun y => 2 * mass y)
    K c N s (2 * ∏ i, L i) hK hc (fun _ => by simpa using hdegree)
    (hmass.mul_left 2) (fun y => mul_nonneg (by norm_num) (hm y))
    (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hmass_le (by norm_num))
    hts hps (fun y hy => by simpa only [Nat.cast_zero, zero_add] using hshortBound y hy)
    hlong (fun y _ => hlongBound y)
  exact ⟨habs, hbound⟩

/-- The quotient spatial count applies to the positive lifted line
envelope. Its Gram factors have already been bounded inside the
lift terms, so this count only uses the weighted line mass. -/
theorem finiteVolumeBBF_liftedLine_spatial_bound
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s lam : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hlam : 0 ≤ lam)
    (A : JetLeg → JetLeg → (ℤ × ℤ) ⧸ Γ → ℝ) (hA : ∀ l m x, 0 ≤ A l m x)
    (hline : ∀ l m, (∑' x, A l m x * finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (pin : Fin n) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (N : Fin (r + 1) → ℝ)
    (hN : ∀ i, (∑' y : {y : Fin (a.words i).length → JetLeg × ((ℤ × ℤ) ⧸ Γ) //
        (y (pivot i)).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) :
    let U := fun l m : JetLeg × ((ℤ × ℤ) ⧸ Γ) => (A l.1 m.1 (l.2 - m.2) : ℂ)
    let W := fun (_ : Fin n → JetLeg) (x : Fin n → (ℤ × ℤ) ⧸ Γ) =>
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x
    (∑' y : {y : Fin (q + q + n) → JetLeg × ((ℤ × ℤ) ⧸ Γ) //
      (y (Fin.natAdd (q + q) pin)).2 = 0}, jetKernelOneStepCompleteMajorant a U K 1 W y.val) ≤
    (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {j : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) * ((∏ i, N i) * lam ^ r) := by
  intro U W
  let row := jetBBFParentRow a U (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot
  have ht (t : (ℤ × ℤ) ⧸ Γ) (l m : JetLeg × ((ℤ × ℤ) ⧸ Γ)) : U (l.1, l.2 + t) (m.1, m.2 + t) = U l m := by
    simp [U, add_sub_add_right_eq_sub]
  have hg l m : (∑' x, ‖U (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x) ≤
      lam / s ^ 2 := by
    simpa only [U, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA _ _ _)]
      using hline l m
  have hrow h y i : (∑' x, row h y i x) ≤ lam := by
    apply (jetBBFParentRow_summable a U ht (finiteVolumeJetBBFLineWeight Γ κ s) s _
      (fun _ _ => Summable.of_finite) hg root pivot h y i).2.trans_eq
    field_simp
  have hsp := jetKernelOneStep_complete_spatial_bound a U K hK 1 zero_le_one W
    (fun _ _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)
    pin root pivot hpin
    (fun _ y => (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) N
    (fun _ _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)
    (fun _ => Summable.of_finite) hN row lam hlam
    (fun _ _ _ _ => mul_nonneg (sq_nonneg s) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
    (fun _ _ _ => Summable.of_finite) hrow (by
      intro h y x
      have hh := finiteVolumeJetBBF_scaled_weight_gluing Γ a κ s hκ hs root pivot h y x
      have hp := finiteVolumeJetBBF_parent_rows_product Γ a U ht κ s root pivot h y x
      dsimp only [W, row] at *
      refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq ?_
      rw [mul_assoc, mul_comm (finiteVolumeJetBBFHistoryLineWeight Γ a κ s _ _), hp]
      congr 1
      congr 1
      ext v
      simp)
  simpa only [Nat.add_sub_cancel, one_pow, one_mul] using hsp.2

/-- Reindex the two signed tree contributions onto the lifted tree
lines, then use the common residual-defect estimate. Phases and the
two residual determinants are kept in the signed identity. -/
theorem finiteVolumeBBF_treeImages_gram_defect_le
    {V H E : Type*} [Fintype V] {root : V} [DecidablePred (· ≠ root)]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Γ : AddSubgroup (ℤ × ℤ)) (G : SimpleGraph V) (hG : G.Connected)
    (head tail : {v : V // v ≠ root} → V)
    (howner : ∀ v,
      (head v = v.val ∧ tail v = renormalizedAnchorParent G hG root v) ∨
      (head v = renormalizedAnchorParent G hG root v ∧ tail v = v.val))
    (x y : {v : V // v ≠ root} → ℤ × ℤ) (l r : {v : V // v ≠ root} → Γ)
    (τ : {v : V // v ≠ root} → AddChar Γ ℂ)
    (g : {v : V // v ≠ root} → (ℤ × ℤ) → ℂ)
    {n degree : ℕ} (hdegree : n ≤ degree)
    (bulk torus : {η : V → Γ // η root = 0} → Matrix (Fin n) (Fin n) ℂ)
    (A B : {η : V → Γ // η root = 0} → Fin n → H)
    (A' B' : {η : V → Γ // η root = 0} → Fin n → E)
    (hbulk : ∀ η a b, bulk η a b = ⟪A η a, B η b⟫_ℂ)
    (htorus : ∀ η a b, torus η a b = ⟪A' η a, B' η b⟫_ℂ)
    (hA : ∀ η a, ‖A η a‖ ≤ 1) (hB : ∀ η b, ‖B η b‖ ≤ 1)
    (hA' : ∀ η a, ‖A' η a‖ ≤ 1) (hB' : ∀ η b, ‖B' η b‖ ≤ 1)
    (short : {η : V → Γ // η root = 0} → Prop)
    (K c N s : ℝ) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hshort : ∀ η, short η → ∀ a b,
      ‖(torus η - bulk η) a b‖ ≤ K * Real.exp (-c * Real.sqrt (N * s)))
    (L : {v : V // v ≠ root} → ℝ) :
    let e := finiteVolumeBBFAnchorImageEquiv G hG root (fun v => head v = v.val)
      (fun v => l v - r v)
    let F := fun v (γ : Γ) => τ v γ * g v (x v - y v + γ.val)
    let len := fun v (γ : Γ) => Real.sqrt (s * ‖rgIntegerDisplacement (x v - y v + γ.val)‖)
    (∀ γ, ¬ short (e.symm γ) → Real.sqrt (N * s) ≤ ∑ v, len v (γ v)) →
    (∀ v, Summable (fun z => ‖F v z‖ * Real.exp (c * len v z))) →
    (∀ v, (∑' z, ‖F v z‖ * Real.exp (c * len v z)) ≤ L v) →
    ‖(∑' γ, ((4 / 5 : ℂ) ^ degree * (torus (e.symm γ)).det) * ∏ v, F v (γ v)) -
      (∑' η : {η : V → Γ // η root = 0}, ((4 / 5 : ℂ) ^ degree * (bulk η).det) *
        ∏ v, (τ v (l v + η.val (head v)) * τ v (-(r v + η.val (tail v)))) *
          g v ((x v + (l v + η.val (head v)).val) -
            (y v + (r v + η.val (tail v)).val)))‖ ≤
      (max (250 * K) 1 * Real.exp (-c * Real.sqrt (N * s))) * (2 * ∏ v, L v) := by
  intro e F len hlong hF hL
  rw [← finiteVolumeBBF_treeImages_tsum Γ G hG head tail howner x y l r τ g
    (fun η => (4 / 5 : ℂ) ^ degree * (bulk η).det)]
  exact (finiteVolumeBBF_lifted_residual_defect_le hdegree F len (fun _ _ => Real.sqrt_nonneg _)
    (bulk ∘ e.symm) (torus ∘ e.symm)
    (A ∘ e.symm) (B ∘ e.symm) (A' ∘ e.symm) (B' ∘ e.symm)
    (fun γ => hbulk (e.symm γ)) (fun γ => htorus (e.symm γ))
    (fun γ => hA (e.symm γ)) (fun γ => hB (e.symm γ))
    (fun γ => hA' (e.symm γ)) (fun γ => hB' (e.symm γ))
    (short ∘ e.symm) K c N s hc hK (fun γ => hshort (e.symm γ))
    hlong L hF hL).2

/-- The positive image row of the actual normalized shell. The
unit-Gram normalization is the one used by the signed chart,
and the reserved exponent is charged to the lifted displacement. -/
@[expose] noncomputable def finiteVolumeBBFUnitImageRow
    (Γ : AddSubgroup (ℤ × ℤ)) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (s cGram c : ℝ) (l m : JetLeg) (q : (ℤ × ℤ) ⧸ Γ) : ℝ :=
  if l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1 then
    let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u))
      l.2 m.2 (infraredLabelFlavor l.1)
    (∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ *
      jetKernelOneStepLineWeight c s (infraredTorusImageEquiv Γ (q, γ))) /
        (cGram * s ^ (l.2.order + m.2.order))
  else 0

/-- The positive image row obeys the same scale-normalized
line bound as the signed shell pairing. -/
theorem sourceRGShellBounds_unitImageRow_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c c₁ cΓ cGram : ℝ)
    (hκ : 0 ≤ κ) (hcGram : 0 < cGram)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) :
    let s := infraredScale D.shell k
    let A := finiteVolumeBBFUnitImageRow Γ g s cGram c
    (∀ l m q, 0 ≤ A l m q) ∧
      (∀ l m, (∑' q, A l m q * finiteVolumeJetBBFLineWeight Γ κ s q) ≤
        (c₁ * s / cGram) / s ^ 2) := by
  intro s A
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  refine ⟨?_, ?_⟩
  · intro l m q
    unfold A finiteVolumeBBFUnitImageRow
    split_ifs
    · apply div_nonneg _ (by positivity)
      exact tsum_nonneg fun γ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    · exact le_rfl
  · intro l m
    let condition := l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1
    by_cases h : condition
    · have h' := h
      dsimp only [condition] at h'
      let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u))
        l.2 m.2 (infraredLabelFlavor l.1)
      let d := cGram * s ^ (l.2.order + m.2.order)
      have he (q : (ℤ × ℤ) ⧸ Γ) : A l m q * finiteVolumeJetBBFLineWeight Γ κ s q =
          ((∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ *
            jetKernelOneStepLineWeight c s (infraredTorusImageEquiv Γ (q, γ))) *
            finiteVolumeJetBBFLineWeight Γ κ s q) * d⁻¹ := by
        simp only [A, finiteVolumeBBFUnitImageRow, ite_eq_left h', div_eq_mul_inv, f, d]
        ring
      simp_rw [he]
      rw [tsum_mul_right, tsum_fintype]
      have hb := sourceRGShellBounds_absolute_line_images_with_reserve_le Γ D k κ c c₁ cΓ
        hκ g hg (infraredLabelFlavor l.1) l.2 m.2
      change (∑ q : (ℤ × ℤ) ⧸ Γ,
        (∑' γ : Γ, ‖f (infraredTorusImageEquiv Γ (q, γ))‖ *
          jetKernelOneStepLineWeight c s (infraredTorusImageEquiv Γ (q, γ))) *
          finiteVolumeJetBBFLineWeight Γ κ s q) ≤ c₁ * s ^ (l.2.order + m.2.order) / s at hb
      refine (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (by positivity))).trans_eq ?_
      dsimp [d]
      field_simp <;> ring
    · have h' := h
      dsimp only [condition] at h'
      simp only [A, finiteVolumeBBFUnitImageRow, ite_eq_right h', zero_mul, tsum_zero]
      positivity

/-- The common positive spatial mass for a selected actual shell
datum. Both the shell's shifted-grid Gram normalization and the
ordinary spatial count use the same line constant. -/
theorem sourceRGShellBounds_unitImageDatum_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c c₁ cΓ cGram : ℝ)
    (hκ : 0 ≤ κ) (hcGram : 0 < cGram)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (pin : Fin n) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (N : Fin (r + 1) → ℝ) :
    let s := infraredScale D.shell k
    let A := finiteVolumeBBFUnitImageRow Γ g s cGram c
    let U := fun l m : JetLeg × ((ℤ × ℤ) ⧸ Γ) => (A l.1 m.1 (l.2 - m.2) : ℂ)
    let W := fun {d : ℕ} (x : Fin d → (ℤ × ℤ) ⧸ Γ) =>
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x
    (∀ i, (∑' y : {y : Fin (a.words i).length → JetLeg × ((ℤ × ℤ) ⧸ Γ) //
        (y (pivot i)).2 = 0}, W (fun j => (y.val j).2) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    (∑' y : {y : Fin (q + q + n) → JetLeg × ((ℤ × ℤ) ⧸ Γ) //
      (y (Fin.natAdd (q + q) pin)).2 = 0},
      jetKernelOneStepCompleteMajorant a U K 1 (fun _ x => W x) y.val) ≤
    (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {j : Fin q ⊕ Fin q //
        Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
      ((∏ i, N i) * (c₁ * s / cGram) ^ r) := by
  intro s A U W hN
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  obtain ⟨hA, hline⟩ := sourceRGShellBounds_unitImageRow_le Γ D k κ c c₁ cΓ cGram hκ hcGram g hg
  exact finiteVolumeBBF_liftedLine_spatial_bound Γ a κ s (c₁ * s / cGram)
    hκ hs (by positivity) A hA hline K hK pin root pivot hpin N hN

end TiltedIsing.Impl.RG
