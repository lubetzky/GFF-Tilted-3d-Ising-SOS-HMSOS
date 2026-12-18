-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
public import TiltedIsing.Impl.RG.JetKernelOneStepDatumNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import Mathlib.Tactic

/-! # The one-step selected output on the sourced chart

Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A sourced kernel is not translation
covariant, so the selected one-step output is read at absolute positions of
all its external occurrences; no occurrence is pinned at the origin. This
module is the sourced analogue of the pinned pieces
`JetKernelOneStepDatumNorm.lean` (Fubini over the complete positive
majorant) and `JetKernelFiniteVolumeBBFRescaledOutput.lean` (restoring the
physical field and scale normalization and placing the output in one degree
of the half-scale chart).

Contents:
* `sourcedOneStepDatumNorm`: the weighted mass of one selected output sector
  summed over all external labels and ALL absolute external positions;
* `sourcedOneStep_datum_norm_le_complete`: this mass is at most the complete
  positive majorant summed over all occurrence configurations, with exactly
  the input factorials (no pin, the same pointwise Wick/Gram bound);
* `sourcedJetRowsOfDegree`, `sourcedJetChartOfDegree`: one homogeneous
  degree placed in `SourcedJetChart`, with its exact norm;
* `sourcedBBFRescaledOutput` and `sourcedBBFRescaledOutput_chart_norm_le`:
  the half-scale sourced chart norm of the normalized selected output is at
  most the sourced datum mass with the full-scale spatial weight of the
  sources together with the output positions, for every dimension exponent
  `σ` (the extra factor `(s/2)^(2-σ)` is `1` at the anchored value `σ = 2`);
* `sourcedJetWeight_tree_le`: the spatial weight of the sources together with
  the output positions is at most the product of the child weights (each
  child tuple containing its own source positions) and the selected
  spanning-tree line weights, provided every source and every output
  position is a child position.
-/

public section
open Classical
open scoped ENNReal BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-! ### Unpinned Fubini for one selected datum -/

/-- Factorial-normalized weighted mass of one selected output sector,
summed over every external label and every absolute external position. -/
@[expose] noncomputable def sourcedOneStepDatumNorm
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ) (factor : ℝ) : ℝ :=
  ∑' u : (Fin n → L) × (Fin n → X),
    factor * weight u.1 u.2 *
      (‖jetKernelOneStepNormalizedContraction a g K u.1 u.2‖ / (n.factorial : ℝ))

/-- External labels, external positions and internal occurrences enumerate
every complete occurrence configuration once (no pin). -/
@[expose] def sourcedOneStepExternalEquiv {L X : Type*} {q n : ℕ} :
    ((Fin n → L) × (Fin n → X) × (Fin (q + q) → L × X)) ≃
      (Fin (q + q + n) → L × X) where
  toFun y := jetKernelOneStepOccurrences y.2.2 y.1 y.2.1
  invFun y := (fun i => (y (Fin.natAdd (q + q) i)).1,
    fun i => (y (Fin.natAdd (q + q) i)).2, fun i => y (Fin.castAdd n i))
  left_inv y := by
    apply Prod.ext
    · funext i
      simp [jetKernelOneStepOccurrences]
    · apply Prod.ext
      · funext i
        simp [jetKernelOneStepOccurrences]
      · funext i
        simp [jetKernelOneStepOccurrences]
  right_inv y := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [jetKernelOneStepOccurrences]
    · simp [jetKernelOneStepOccurrences]

/-- The unpinned analogue of
`jetKernelOneStep_datum_norm_le_complete`. Hypotheses: complete-word
evenness, a Gram representation of the covariance with row bound `R`, a
nonnegative external weight and factor, and summability of the COMPLETE
positive integrand over all occurrence configurations. Conclusion:
summability of the weighted signed output over all absolute external
positions and the bound of its mass by the complete positive sum with
exactly the input factorials. -/
theorem sourcedOneStep_datum_norm_le_complete
    {L X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ m, ‖B m‖ ≤ R)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x)
    (factor : ℝ) (hf : 0 ≤ factor)
    (hs : Summable (fun y : Fin (q + q + n) → L × X =>
      jetKernelOneStepCompleteMajorant a g K R weight y)) :
    Summable (fun u : (Fin n → L) × (Fin n → X) =>
      factor * weight u.1 u.2 *
        (‖jetKernelOneStepNormalizedContraction a g K u.1 u.2‖ /
          (n.factorial : ℝ))) ∧
    sourcedOneStepDatumNorm a g K weight factor ≤
      (factor / ∏ i, ((a.words i).length.factorial : ℝ)) *
        ∑' y : Fin (q + q + n) → L × X,
          jetKernelOneStepCompleteMajorant a g K R weight y := by
  let U := (Fin n → L) × (Fin n → X)
  let Z := Fin (q + q) → L × X
  let F := fun y : (Fin n → L) × (Fin n → X) × Z =>
    weight y.1 y.2.1 * jetKernelOneStepKernelMajorant a g K R y.1 y.2.1 y.2.2
  have hF : Summable F := by
    have h := (sourcedOneStepExternalEquiv (L := L) (X := X) (q := q) (n := n)).summable_iff.mpr hs
    simpa only [Function.comp_def, sourcedOneStepExternalEquiv, Equiv.coe_fn_mk,
      jetKernelOneStepCompleteMajorant_occurrences, F] using h
  have hFU : Summable (fun p : U × Z => F (p.1.1, p.1.2, p.2)) :=
    (Equiv.prodAssoc (Fin n → L) (Fin n → X) Z).summable_iff.mpr hF
  let P : U → ℝ := fun u => ∑' z,
    weight u.1 u.2 * jetKernelOneStepKernelMajorant a g K R u.1 u.2 z
  have hPs : Summable P := hFU.prod
  let D : ℝ := ∏ i, ((a.words i).length.factorial : ℝ)
  have hpoint (u : U) :
      factor * weight u.1 u.2 *
        (‖jetKernelOneStepNormalizedContraction a g K u.1 u.2‖ /
          (n.factorial : ℝ)) ≤ (factor / D) * P u := by
    by_cases hz : weight u.1 u.2 = 0
    · simp [P, hz]
    have hm : Summable (jetKernelOneStepKernelMajorant a g K R u.1 u.2) :=
      (summable_mul_left_iff hz).mp (hFU.prod_factor u)
    have hb := jetKernelOneStepNormalizedContraction_le_majorant_of_summable
      a heven g A B R hR hg hA hB K u.1 u.2 hm
    apply (mul_le_mul_of_nonneg_left hb (mul_nonneg hf (hw _ _))).trans_eq
    dsimp [P, D]
    rw [tsum_mul_left]
    ring
  have hmajor := hPs.mul_left (factor / D)
  have hout := hmajor.of_nonneg_of_le (fun u =>
    mul_nonneg (mul_nonneg hf (hw _ _))
      (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))) hpoint
  refine ⟨hout, (hout.tsum_le_tsum hpoint hmajor).trans_eq ?_⟩
  rw [tsum_mul_left]
  congr 1
  rw [← (sourcedOneStepExternalEquiv (L := L) (X := X) (q := q) (n := n)).tsum_eq]
  simp only [sourcedOneStepExternalEquiv, Equiv.coe_fn_mk,
    jetKernelOneStepCompleteMajorant_occurrences]
  change (∑' u : U, P u) = ∑' y, F y
  rw [← (Equiv.prodAssoc (Fin n → L) (Fin n → X) Z).tsum_eq]
  exact hFU.tsum_prod.symm

/-! ### One homogeneous degree of the sourced chart -/

/-- Insert a finite coefficient row at one output degree. -/
@[expose] def sourcedJetRowsOfDegree (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) : SourcedJetRows Γ :=
  fun k => if h : n = k then h ▸ R else 0

/-- All sourced chart mass of a homogeneous row is at its own degree. -/
theorem sourcedJetRowsOfDegree_norm (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {m : ℕ} (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :
    sourcedJetRowNorm Γ e (sourcedJetRowsOfDegree Γ n R) σ κ ρ s =
      ENNReal.ofReal (∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
        sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ * ‖R a x‖) := by
  have hnonneg (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
      0 ≤ sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ * ‖R a x‖ :=
    mul_nonneg (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs ⟨n, a, x⟩).le (norm_nonneg _)
  unfold sourcedJetRowNorm
  rw [ENNReal.tsum_sigma', tsum_eq_single n]
  · simp only [sourcedJetRowsOfDegree, dite_eq_left True.intro, tsum_fintype,
      Fintype.sum_prod_type]
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg (fun x _ => hnonneg a x))]
    apply Finset.sum_congr rfl
    intro a _
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hnonneg a x)]
  · intro k hk
    simp [sourcedJetRowsOfDegree, Ne.symm hk]

/-- Canonical placement of a finite homogeneous row in the sourced chart. -/
@[expose] noncomputable def sourcedJetChartOfDegree (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (R : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :
    SourcedJetChart Γ :=
  sourcedJetChartEncode Γ e σ κ ρ s hρ hs (sourcedJetRowsOfDegree Γ n R) (by
    rw [sourcedJetRowsOfDegree_norm Γ e σ κ ρ s hρ hs n R]
    exact ENNReal.ofReal_lt_top)

theorem sourcedJetChartOfDegree_decode (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (R : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :
    sourcedJetChartDecode Γ e σ κ ρ s (sourcedJetChartOfDegree Γ e σ κ ρ s hρ hs n R) =
      sourcedJetRowsOfDegree Γ n R :=
  sourcedJetChartDecode_encode Γ e σ κ ρ s hρ hs _ _

/-- The exact real chart norm of a homogeneous sourced row. -/
theorem sourcedJetChartOfDegree_norm (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (R : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :
    ‖sourcedJetChartOfDegree Γ e σ κ ρ s hρ hs n R‖ =
      ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
        sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ * ‖R a x‖ := by
  have h := sourcedJetChartDecode_norm Γ e σ κ ρ s hρ hs
    (sourcedJetChartOfDegree Γ e σ κ ρ s hρ hs n R)
  rw [sourcedJetChartOfDegree_decode, sourcedJetRowsOfDegree_norm Γ e σ κ ρ s hρ hs] at h
  have hn : 0 ≤ ∑ a : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
      sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ * ‖R a x‖ :=
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun x _ => mul_nonneg
      (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs ⟨n, a, x⟩).le (norm_nonneg _)))
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hn] using
    congrArg ENNReal.toReal h.symm

/-! ### The rescaled selected output on the sourced chart -/

/-- Restore the physical output powers after the signed contraction in
unit Gram coordinates, at absolute positions of all external occurrences.
No leg gauge is needed: nothing is pinned or translated. -/
@[expose] noncomputable def sourcedBBFRescaledOutput
    (Γ : AddSubgroup (ℤ × ℤ)) (ρ s cΓ : ℝ) (ζ : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → Q[Γ]) : ℂ :=
  (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
    (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹ *
    jetKernelOneStepNormalizedContraction a g K α y

set_option backward.isDefEq.respectTransparency false in
/-- The half-scale sourced chart norm of the normalized selected output is
bounded by the sourced datum mass, with the FULL-scale spatial weight of the
sources together with the output positions (the half-scale weight only
decreases), for every dimension exponent `σ`. -/
theorem sourcedBBFRescaledOutput_chart_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (σ κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    ‖sourcedJetChartOfDegree Γ e σ κ ρ (s / 2) hρ (by positivity) n
      (sourcedBBFRescaledOutput Γ ρ s cΓ ζ a g K)‖ ≤
    sourcedOneStepDatumNorm a g K
      (fun _ y => (s / 2) ^ (2 - σ) * (s ^ 2)⁻¹ *
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e y))))
      (4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) * (Real.sqrt cΓ / ρ) ^ (2 * q)) := by
  rw [sourcedJetChartOfDegree_norm, sourcedOneStepDatumNorm, tsum_fintype,
    Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro α _
  apply Finset.sum_le_sum
  intro y _
  let f := n + 2
  let J := jetKernelOneStepNormalizedContraction a g K α y
  let D := quotientTupleDiameter Γ (Sum.elim e y)
  let W (t : ℝ) := Real.exp (κ * Real.sqrt (t * D))
  let P := (s / 2) ^ (2 - σ)
  let c := (((ρ ^ (2 * q + f) * (Real.sqrt s) ^ (2 * q + f) : ℝ) : ℂ) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)
  have hc : c ≠ 0 := by
    dsimp [c]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hg : (((cΓ * s : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')
    exact mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ (inv_ne_zero hg)))
      (pow_ne_zero _ hsc)
  let z := c⁻¹ * J
  have hz : c * z = J := by dsimp [z]; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hpos : 0 ≤ D := quotientTupleDiameter_nonneg Γ _
  have hspatial : W (s / 2) ≤ W s := by
    unfold W
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith) hpos)) hκ
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨k, hk⟩ := heven
  have hf : f = 2 * k := by dsimp [f]; omega
  have hhalf : f / 2 = k := by omega
  have hbound := jetKernelOneStep_engineering_jet_le (r + 1) q k (jetWordOrder α)
    ρ s cΓ ζ z hρ hs hcΓ hζ
  rw [← hf] at hbound
  change _ ≤ _ * (s ^ 2)⁻¹ * ‖c * z‖ at hbound
  rw [hz, ← hhalf] at hbound
  have hn : ‖sourcedBBFRescaledOutput Γ ρ s cΓ ζ a g K α y‖ =
      ‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖ := by
    simp only [sourcedBBFRescaledOutput, norm_mul, z, c, J, f, mul_assoc]
  let C := 4 / ((r + 1).factorial : ℝ) *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ f * (Real.sqrt cΓ / ρ) ^ (2 * q)
  rw [hn]
  simp only [sourcedJetChartWeight]
  change (ρ ^ f * (s / 2) ^ (((n : ℝ) + 2) / 2 - σ) / (f.factorial : ℝ) *
    ((s / 2) ^ jetWordOrder α * W (s / 2))) *
      (‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖) ≤
    C * (P * (s ^ 2)⁻¹ * W s) * (‖J‖ / (f.factorial : ℝ))
  have hcast : (f : ℝ) = (n : ℝ) + 2 := by simp [f]
  rw [← hcast]
  have hsplit : (s / 2) ^ ((f : ℝ) / 2 - σ) = (s / 2) ^ ((f : ℝ) / 2 - 2) * P := by
    dsimp [P]
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [hsplit]
  calc
    _ = (W (s / 2) / (f.factorial : ℝ)) * P *
        ((ρ ^ f * (s / 2) ^ ((f : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (f / 2)‖ *
          ‖((r + 1).factorial : ℂ)⁻¹‖) * (s / 2) ^ jetWordOrder α * ‖z‖) := by ring
    _ ≤ (W s / (f.factorial : ℝ)) * P * (C * (s ^ 2)⁻¹ * ‖J‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hspatial (by positivity)) hP) hbound
        (by positivity) (by dsimp [W]; positivity)
    _ = _ := by ring

/-! ### Gluing the sourced spatial weight along a spanning tree -/

/-- The quotient tuple diameter of an arbitrary finite tuple is the metric
diameter of its range in the quotient pseudometric. -/
theorem quotientTupleDiameter_eq_diam (Γ : AddSubgroup (ℤ × ℤ))
    {ι : Type*} [Fintype ι] (z : ι → Q[Γ]) :
    letI := finiteVolumeJetPseudoMetric Γ
    quotientTupleDiameter Γ z = Metric.diam (Set.range z) := by
  let _ := finiteVolumeJetPseudoMetric Γ
  have hdist (i j : ι) :
      dist (z i) (z j) =
        (Real.toNNReal (finiteVolumeJetDistance Γ (z i - z j)) : ℝ) :=
    (Real.coe_toNNReal _ dist_nonneg).symm
  refine le_antisymm ?_ ?_
  · change (↑(Finset.univ.sup fun ij : ι × ι =>
        Real.toNNReal (finiteVolumeJetDistance Γ (z ij.1 - z ij.2))) : ℝ) ≤ _
    rw [← Real.coe_toNNReal _ Metric.diam_nonneg, NNReal.coe_le_coe]
    apply Finset.sup_le
    rintro ⟨i, j⟩ _
    rw [← NNReal.coe_le_coe, ← hdist, Real.coe_toNNReal _ Metric.diam_nonneg]
    exact Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  · apply Metric.diam_le_of_forall_dist_le (NNReal.coe_nonneg _)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hdist]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (s := Finset.univ)
      (f := fun ij : ι × ι => Real.toNNReal (finiteVolumeJetDistance Γ (z ij.1 - z ij.2)))
      (Finset.mem_univ (i, j)))

/-- The sourced output weight of a torus contraction is at most the product
of its child weights and of the weights of its selected spanning-tree lines.
The output tuple (for instance `Sum.elim e y`, sources followed by retained
positions) may be any finite tuple of child positions; a child tuple carries
its own source positions. -/
theorem sourcedJetWeight_tree_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {n : ℕ} (arity : Fin (n + 1) → ℕ)
    (child : (i : Fin (n + 1)) → Fin (arity i) → Q[Γ])
    {ι : Type*} [Fintype ι] (output : ι → Q[Γ])
    (houtput : Set.range output ⊆ ⋃ i, Set.range (child i))
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (a b : Fin n → Q[Γ]) (ha : ∀ i, a i ∈ Set.range (child (parent i)))
    (hb : ∀ i, b i ∈ Set.range (child i.succ))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ output)) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (child i)))) *
        ∏ i, Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ (a i - b i))) := by
  let o : Fin (Fintype.card ι) → Q[Γ] := output ∘ (Fintype.equivFin ι).symm
  have hrange : Set.range o = Set.range output := by
    simp only [o, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have heq : quotientTupleDiameter Γ output = finiteVolumeJetDiameter Γ o := by
    let _ := finiteVolumeJetPseudoMetric Γ
    rw [quotientTupleDiameter_eq_diam, finiteVolumeJetDiameter_eq_diam, hrange]
  rw [heq]
  exact finiteVolumeJetWeight_tree_le Γ arity child o (hrange ▸ houtput) parent hp a b ha hb
    κ s hκ hs

end TiltedIsing.Impl.RG
