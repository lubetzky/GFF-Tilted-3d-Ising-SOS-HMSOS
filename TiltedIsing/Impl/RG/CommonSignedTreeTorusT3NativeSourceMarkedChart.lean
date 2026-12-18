-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-! # The sourced, non-covariant weighted chart on the torus

Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A kernel with fixed source positions
is not translation covariant, so its coefficient rows are indexed by the
absolute quotient positions of all external fermions; no leg is pinned.
The spatial weight is the stretched exponential of the diameter of the
fermion positions together with the fixed source positions ("summed in all
fermion positions and pointwise in the sources", Lemma 5.36 [`lem:finite-size-source-kernels`]).

The covariant chart `FiniteVolumeJetChart` (`JetKernelFiniteVolumeBBFChart.lean`)
pins the first leg at the origin; here the role of that pinned leg is
played by the source positions `e`, and the dimension exponent `σ` is a
parameter (`σ = 2` is the zero-source anchored normalization).

Contents:
* tuple diameters on the quotient and on the plane, and the lift comparison;
* the weight, the row norm (an `ℝ≥0∞` sum over the sigma index), the complete
  `ℓ¹` chart with exact encode/decode;
* the scale-halving carry, a continuous linear map of norm at most `2^(σ-1)`;
* the periodization bridge: the twisted periodization of a planar sourced row
  family over all legs has quotient chart norm at most its planar norm.
-/

public section
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-! ### Tuple diameters -/

/-- Diameter of an arbitrary finite tuple of quotient positions, in the
quotient distance of the planar jet chart. -/
@[expose] noncomputable def quotientTupleDiameter (Γ : AddSubgroup (ℤ × ℤ))
    {ι : Type*} [Fintype ι] (z : ι → Q[Γ]) : ℝ :=
  ↑(Finset.univ.sup fun ij : ι × ι =>
    Real.toNNReal (finiteVolumeJetDistance Γ (z ij.1 - z ij.2)))

/-- Diameter of an arbitrary finite tuple of planar positions. -/
@[expose] noncomputable def planarTupleDiameter {ι : Type*} [Fintype ι]
    (z : ι → ℤ × ℤ) : ℝ :=
  ↑(Finset.univ.sup fun ij : ι × ι => ‖rgIntegerDisplacement (z ij.1 - z ij.2)‖₊)

theorem quotientTupleDiameter_nonneg (Γ : AddSubgroup (ℤ × ℤ))
    {ι : Type*} [Fintype ι] (z : ι → Q[Γ]) : 0 ≤ quotientTupleDiameter Γ z :=
  NNReal.coe_nonneg _

theorem planarTupleDiameter_nonneg {ι : Type*} [Fintype ι] (z : ι → ℤ × ℤ) :
    0 ≤ planarTupleDiameter z :=
  NNReal.coe_nonneg _

/-- Every pairwise planar distance is at most the planar tuple diameter. -/
theorem norm_sub_le_planarTupleDiameter {ι : Type*} [Fintype ι]
    (z : ι → ℤ × ℤ) (i j : ι) :
    ‖rgIntegerDisplacement (z i - z j)‖ ≤ planarTupleDiameter z := by
  unfold planarTupleDiameter
  have h := Finset.le_sup (f := fun ij : ι × ι => ‖rgIntegerDisplacement (z ij.1 - z ij.2)‖₊)
    (Finset.mem_univ (i, j))
  exact_mod_cast h

/-- The quotient diameter is bounded by the planar diameter of every lift. -/
theorem quotientTupleDiameter_le_lift (Γ : AddSubgroup (ℤ × ℤ))
    {ι : Type*} [Fintype ι] (z : ι → ℤ × ℤ) :
    quotientTupleDiameter Γ (fun i => (z i : Q[Γ])) ≤ planarTupleDiameter z := by
  unfold quotientTupleDiameter planarTupleDiameter
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro ij _
  apply le_trans _ (Finset.le_sup (b := ij) (Finset.mem_univ _))
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (finiteVolumeJetDistance_nonneg _ _)]
  change finiteVolumeJetDistance Γ
    (QuotientAddGroup.mk' Γ (z ij.1) - QuotientAddGroup.mk' Γ (z ij.2)) ≤ _
  rw [← map_sub (QuotientAddGroup.mk' Γ)]
  exact finiteVolumeJetDistance_le_lift Γ _

/-! ### Rows, weights and the row norm -/

/-- Sourced coefficient rows: every one of the `n + 2` external fermions
carries an absolute quotient position. -/
abbrev SourcedJetRows (Γ : AddSubgroup (ℤ × ℤ)) :=
  (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ

/-- The countable coefficient index of the sourced chart. -/
abbrev SourcedJetIndex (Γ : AddSubgroup (ℤ × ℤ)) :=
  Σ n : ℕ, (Fin (n + 2) → JetLeg) × (Fin (n + 2) → Q[Γ])

/-- The weight of one coordinate of the sourced chart. The source positions
`e` enter only through the diameter. -/
@[expose] noncomputable def sourcedJetChartWeight (Γ : AddSubgroup (ℤ × ℤ))
    {m : ℕ} (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (i : SourcedJetIndex Γ) : ℝ :=
  (ρ ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - σ) / (i.1 + 2).factorial) *
    (s ^ jetWordOrder i.2.1 *
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e i.2.2))))

theorem sourcedJetChartWeight_pos (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (e : Fin m → Q[Γ])
    (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (i : SourcedJetIndex Γ) :
    0 < sourcedJetChartWeight Γ e σ κ ρ s i := by
  unfold sourcedJetChartWeight
  positivity

/-- The sourced row norm: the weighted absolute sum over all coordinates. -/
@[expose] noncomputable def sourcedJetRowNorm (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (K : SourcedJetRows Γ) (σ κ ρ s : ℝ) : ℝ≥0∞ :=
  ∑' i : SourcedJetIndex Γ,
    ENNReal.ofReal (sourcedJetChartWeight Γ e σ κ ρ s i * ‖K i.1 i.2.1 i.2.2‖)

/-- Halving the scale costs at most `2^(σ-1)` on every coordinate weight. -/
theorem sourcedJetChartWeight_half_le (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (i : SourcedJetIndex Γ) :
    sourcedJetChartWeight Γ e σ κ ρ (s / 2) i ≤
      (2 : ℝ) ^ (σ - 1) * sourcedJetChartWeight Γ e σ κ ρ s i := by
  obtain ⟨n, a, x⟩ := i
  unfold sourcedJetChartWeight
  simp only
  set p : ℝ := (n + 2 : ℝ) / 2 - σ
  set D := quotientTupleDiameter Γ (Sum.elim e x)
  have hD : 0 ≤ D := quotientTupleDiameter_nonneg Γ _
  have hpow : (s / 2) ^ p ≤ (2 : ℝ) ^ (σ - 1) * s ^ p := by
    rw [Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_comm,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (1 : ℝ) ≤ (n + 2 : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [p]
    linarith
  have hword : (s / 2) ^ jetWordOrder a ≤ s ^ jetWordOrder a :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hexp : Real.exp (κ * Real.sqrt (s / 2 * D)) ≤ Real.exp (κ * Real.sqrt (s * D)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ hD
    linarith
  have hf : (0 : ℝ) < (n + 2).factorial := by positivity
  have h1 : ρ ^ (n + 2) * (s / 2) ^ p / (n + 2).factorial ≤
      (2 : ℝ) ^ (σ - 1) * (ρ ^ (n + 2) * s ^ p / (n + 2).factorial) := by
    rw [mul_div_assoc', mul_left_comm]
    apply div_le_div_of_nonneg_right _ hf.le
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have h2 : (s / 2) ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s / 2 * D)) ≤
      s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * D)) :=
    mul_le_mul hword hexp (by positivity) (by positivity)
  calc
    _ ≤ ((2 : ℝ) ^ (σ - 1) * (ρ ^ (n + 2) * s ^ p / (n + 2).factorial)) *
        (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * D))) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- Halving the scale costs at most `2^(σ-1)` in the sourced row norm. -/
theorem sourcedJetRowNorm_half_le (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (K : SourcedJetRows Γ) (σ κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    sourcedJetRowNorm Γ e K σ κ ρ (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (σ - 1)) * sourcedJetRowNorm Γ e K σ κ ρ s := by
  unfold sourcedJetRowNorm
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sourcedJetChartWeight_half_le Γ e σ κ ρ s hκ hρ hs i) (norm_nonneg _)

/-! ### The complete chart -/

/-- The complete sourced chart: `ℓ¹` over all absolute coordinates. -/
noncomputable abbrev SourcedJetChart (Γ : AddSubgroup (ℤ × ℤ)) :=
  lp (fun _ : SourcedJetIndex Γ => ℂ) 1

/-- Decode a chart vector as a sourced coefficient array. -/
@[expose] noncomputable def sourcedJetChartDecode (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (u : SourcedJetChart Γ) : SourcedJetRows Γ :=
  fun n a x => u ⟨n, a, x⟩ / (sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ : ℂ)

/-- Decoding preserves the exact norm. -/
theorem sourcedJetChartDecode_norm (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : SourcedJetChart Γ) :
    sourcedJetRowNorm Γ e (sourcedJetChartDecode Γ e σ κ ρ s u) σ κ ρ s =
      ENNReal.ofReal ‖u‖ := by
  unfold sourcedJetRowNorm
  have he (i : SourcedJetIndex Γ) :
      sourcedJetChartWeight Γ e σ κ ρ s i *
        ‖sourcedJetChartDecode Γ e σ κ ρ s u i.1 i.2.1 i.2.2‖ = ‖u i‖ := by
    have hw := sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs i
    rw [sourcedJetChartDecode, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    field_simp
  simp_rw [he]
  have hsum : Summable (fun i => ‖u i‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp u.property
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (u i)) hsum]
  congr 1
  symm
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) u

/-- Encode a finite-norm sourced coefficient array in the complete chart. -/
@[expose] noncomputable def sourcedJetChartEncode (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (K : SourcedJetRows Γ)
    (hK : sourcedJetRowNorm Γ e K σ κ ρ s < ⊤) : SourcedJetChart Γ := by
  let u (i : SourcedJetIndex Γ) := (sourcedJetChartWeight Γ e σ κ ρ s i : ℂ) *
    K i.1 i.2.1 i.2.2
  have hu (i : SourcedJetIndex Γ) : ‖u i‖ =
      sourcedJetChartWeight Γ e σ κ ρ s i * ‖K i.1 i.2.1 i.2.2‖ := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs i)]
  have hfin : (∑' i, ENNReal.ofReal ‖u i‖) ≠ ⊤ := by
    unfold sourcedJetRowNorm at hK
    simpa only [hu] using hK.ne
  have hsum := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hfin)
  have hsum' : Summable (fun i => ‖u i‖) := by
    simpa only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (norm_nonneg _)] using hsum
  exact ⟨u, memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum')⟩

/-- Decoding recovers the exact row array. -/
theorem sourcedJetChartDecode_encode (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (K : SourcedJetRows Γ)
    (hK : sourcedJetRowNorm Γ e K σ κ ρ s < ⊤) :
    sourcedJetChartDecode Γ e σ κ ρ s (sourcedJetChartEncode Γ e σ κ ρ s hρ hs K hK) = K := by
  funext n a x
  let w := sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩
  change (w : ℂ) * K n a x / (w : ℂ) = K n a x
  have hw : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs ⟨n, a, x⟩).ne'
  exact mul_div_cancel_left₀ _ hw

/-- The norm of an encoded array is its row norm. -/
theorem sourcedJetChartEncode_norm (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (K : SourcedJetRows Γ)
    (hK : sourcedJetRowNorm Γ e K σ κ ρ s < ⊤) :
    ENNReal.ofReal ‖sourcedJetChartEncode Γ e σ κ ρ s hρ hs K hK‖ =
      sourcedJetRowNorm Γ e K σ κ ρ s := by
  rw [← sourcedJetChartDecode_norm Γ e σ κ ρ s hρ hs, sourcedJetChartDecode_encode]

/-- The scale-halving carry of the sourced chart: a continuous linear map
of norm at most `2^(σ-1)`. -/
@[expose] noncomputable def sourcedJetHalfCarry (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    SourcedJetChart Γ →L[ℂ] SourcedJetChart Γ := by
  let V := SourcedJetChart Γ
  have hh : 0 < s / 2 := by positivity
  let K := sourcedJetChartDecode Γ e σ κ ρ s
  have hhalf (u : V) :
      sourcedJetRowNorm Γ e (K u) σ κ ρ (s / 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (σ - 1) * ‖u‖) := by
    apply (sourcedJetRowNorm_half_le Γ e (K u) σ κ ρ s hκ hρ.le hs).trans_eq
    rw [sourcedJetChartDecode_norm Γ e σ κ ρ s hρ hs u,
      ENNReal.ofReal_mul (by positivity)]
  let T (u : V) : V := sourcedJetChartEncode Γ e σ κ ρ (s / 2) hρ hh (K u)
    ((hhalf u).trans_lt ENNReal.ofReal_lt_top)
  let A : V →ₗ[ℂ] V :=
    { toFun := T
      map_add' := by
        intro u v
        apply Subtype.ext
        funext i
        change _ * ((u i + v i) / _) = _ * (u i / _) + _ * (v i / _)
        rw [add_div, mul_add]
      map_smul' := by
        intro a u
        apply Subtype.ext
        funext i
        change _ * ((a * u i) / _) = a * (_ * (u i / _))
        ring }
  have hA (u : V) : ‖A u‖ ≤ (2 : ℝ) ^ (σ - 1) * ‖u‖ := by
    have h := hhalf u
    have he : ENNReal.ofReal ‖T u‖ = sourcedJetRowNorm Γ e (K u) σ κ ρ (s / 2) :=
      sourcedJetChartEncode_norm Γ e σ κ ρ (s / 2) hρ hh _ _
    rw [← he] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  exact A.mkContinuous ((2 : ℝ) ^ (σ - 1)) hA

theorem sourcedJetHalfCarry_norm_le (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    ‖sourcedJetHalfCarry Γ e σ κ ρ s hκ hρ hs‖ ≤ (2 : ℝ) ^ (σ - 1) := by
  unfold sourcedJetHalfCarry
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The carry does not change the decoded rows: it re-encodes the same
array at the halved scale. -/
theorem sourcedJetHalfCarry_decode (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : SourcedJetChart Γ) :
    sourcedJetChartDecode Γ e σ κ ρ (s / 2) (sourcedJetHalfCarry Γ e σ κ ρ s hκ hρ hs u) =
      sourcedJetChartDecode Γ e σ κ ρ s u := by
  unfold sourcedJetHalfCarry
  refine sourcedJetChartDecode_encode Γ e σ κ ρ (s / 2) hρ (by positivity) _ ?_
  refine (sourcedJetRowNorm_half_le Γ e _ σ κ ρ s hκ hρ.le hs).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [sourcedJetChartDecode_norm Γ e σ κ ρ s hρ hs u]
  exact ENNReal.ofReal_lt_top

/-! ### Periodization of planar sourced rows -/

/-- Planar sourced rows: absolute planar positions of all `n + 2` fermions. -/
abbrev PlanarSourcedJetRows :=
  (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 2) → ℤ × ℤ) → ℂ

/-- The planar sourced norm with planar source positions `e`. -/
@[expose] noncomputable def planarSourcedJetRowNorm {m : ℕ} (e : Fin m → ℤ × ℤ)
    (K : PlanarSourcedJetRows) (σ κ ρ s : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' a : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → ℤ × ℤ,
    ENNReal.ofReal ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - σ) / (n + 2).factorial) *
      (s ^ jetWordOrder a *
        Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) * ‖K n a x‖)

/-- Twisted periodization of planar sourced rows over all legs (no pinned
leg). Leg `i` of the word `a` carries the character `τ n a i`. -/
@[expose] noncomputable def planarSourcedPeriodization (Γ : AddSubgroup (ℤ × ℤ))
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 2) → AddChar Γ ℂ)
    (K : PlanarSourcedJetRows) : SourcedJetRows Γ :=
  fun n a q => finiteVolumeRelativePeriodization Γ (τ n a) (K n a) q

/-- One fixed degree and word: the quotient weighted absolute sum of the
periodized row is at most the planar weighted absolute sum. -/
theorem planarSourcedPeriodization_row_le (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {m : ℕ} (e : Fin m → ℤ × ℤ) {d : ℕ} (τ : Fin d → AddChar Γ ℂ)
    (hτ : ∀ i γ, ‖τ i γ‖ = 1) (f : (Fin d → ℤ × ℤ) → ℂ) (w : ℕ) (κ s : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 < s)
    (hf : Summable (fun x => (s ^ w *
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) * ‖f x‖)) :
    (∑ q : Fin d → Q[Γ], (s ^ w * Real.exp (κ * Real.sqrt
        (s * quotientTupleDiameter Γ (Sum.elim (fun i => (e i : Q[Γ])) q)))) *
      ‖finiteVolumeRelativePeriodization Γ τ f q‖) ≤
    ∑' x, (s ^ w * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) *
      ‖f x‖ := by
  classical
  have hW1 (x : Fin d → ℤ × ℤ) : s ^ w ≤
      s ^ w * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x))) := by
    have : 1 ≤ Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x))) :=
      Real.one_le_exp (by positivity)
    nlinarith [pow_pos hs w]
  have hnorm : Summable (fun x => ‖f x‖) := by
    have hpos : 0 < s ^ w := pow_pos hs w
    refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_)
      (hf.mul_left (s ^ w)⁻¹)
    rw [← mul_assoc]
    calc ‖f x‖ = (s ^ w)⁻¹ * s ^ w * ‖f x‖ := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (hW1 x) (inv_nonneg.mpr hpos.le)
  apply finiteVolumeRelativePeriodization_weighted_l1_le Γ τ hτ f hnorm _ _
    (fun q => by positivity) _ hf
  intro q γ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hq : Sum.elim (fun i => (e i : Q[Γ])) q = fun i =>
      ((Sum.elim e (finiteVolumeRelativeImageEquiv Γ (Fin d) (q, γ)) i : ℤ × ℤ) : Q[Γ]) := by
    funext i
    rcases i with i | i
    · rfl
    · simp only [Sum.elim_inr, finiteVolumeRelativeImageEquiv, Equiv.coe_fn_mk]
      exact (infraredTorusImageEquiv_quotient Γ (q i) (γ i)).symm
  rw [hq]
  exact quotientTupleDiameter_le_lift Γ _

/-- The periodization bridge: the sourced chart norm of the twisted
periodization of a planar sourced row family is at most its planar norm,
with the source positions reduced to the quotient. -/
theorem sourcedJetRowNorm_planarSourcedPeriodization_le (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] {m : ℕ} (e : Fin m → ℤ × ℤ)
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 2) → AddChar Γ ℂ)
    (hτ : ∀ n a i γ, ‖τ n a i γ‖ = 1) (K : PlanarSourcedJetRows)
    (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    sourcedJetRowNorm Γ (fun i => (e i : Q[Γ])) (planarSourcedPeriodization Γ τ K) σ κ ρ s ≤
      planarSourcedJetRowNorm e K σ κ ρ s := by
  classical
  unfold sourcedJetRowNorm planarSourcedJetRowNorm
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro n
  rw [ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro a
  set c : ℝ := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - σ) / (n + 2).factorial
  have hc : 0 ≤ c := by positivity
  set W : (Fin (n + 2) → ℤ × ℤ) → ℝ := fun x => (s ^ jetWordOrder a *
    Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) * ‖K n a x‖
  have hWnn (x) : 0 ≤ W x := by positivity
  rw [tsum_fintype]
  have hleft : (∑ q : Fin (n + 2) → Q[Γ], ENNReal.ofReal
      (sourcedJetChartWeight Γ (fun i => (e i : Q[Γ])) σ κ ρ s ⟨n, a, q⟩ *
        ‖planarSourcedPeriodization Γ τ K n a q‖)) =
      ENNReal.ofReal (c * ∑ q : Fin (n + 2) → Q[Γ], (s ^ jetWordOrder a * Real.exp (κ *
        Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim (fun i => (e i : Q[Γ])) q)))) *
          ‖finiteVolumeRelativePeriodization Γ (τ n a) (K n a) q‖) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
    apply Finset.sum_congr rfl
    intro q _
    simp only [sourcedJetChartWeight, planarSourcedPeriodization, c, mul_assoc]
  rw [hleft]
  by_cases hsum : Summable W
  · have hrow := planarSourcedPeriodization_row_le Γ e (τ n a) (hτ n a) (K n a)
      (jetWordOrder a) κ s hκ hs hsum
    calc
      _ ≤ ENNReal.ofReal (c * ∑' x, W x) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrow hc)
      _ = ∑' x, ENNReal.ofReal (c * W x) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hc (hWnn x))
          (hsum.mul_left c)]
      _ = _ := by
        apply tsum_congr
        intro x
        simp only [W, c, mul_assoc]
  · by_cases hc0 : c = 0
    · simp [hc0]
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have htop : ∑' x, ENNReal.ofReal (c * W x) = ⊤ := by
        by_contra hne
        apply hsum
        have hs' : Summable (fun x => c * W x) := by
          have h := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hne)
          simpa only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal,
            ENNReal.toReal_ofReal (mul_nonneg hc (hWnn _))] using h
        simpa [hcpos.ne'] using hs'.mul_left c⁻¹
      have heq : (∑' x, ENNReal.ofReal (c * (s ^ jetWordOrder a * Real.exp (κ *
          Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) * ‖K n a x‖)) =
          ∑' x, ENNReal.ofReal (c * W x) := by
        apply tsum_congr
        intro x
        simp only [W, mul_assoc]
      rw [heq, htop]
      exact le_top

end TiltedIsing.Impl.RG
