-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor

import Mathlib.Tactic

/-!
# The majorant of the source-monomial expansion of one input tuple

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.13 [`thm:bulk-first-step`] (eq. (5.10) [`eq:source-marked-norm`]). Each vertex series of an
input tuple is `κ_p ∏_{e ∈ P} e^{X_e}` (interaction vertex) or `K_e (e^{X_e} − 1)`
(pure source vertex); its coefficients in the source monomials are bounded in
absolute value by those of `|κ_p| ∏ e^{X_e}` and `|K_e|(e^{X_e} − 1)`, which have
nonnegative coefficients. Summing the absolute values of the source-dependent
terms (`m ≠ 0`) of the tuple at a source `A` therefore gives at most the tuple
coefficient at the REAL source `R ≥ |A|`, and zero when no vertex of the tuple
carries an edge of the source set (`movingSourceTupleTaylor_sourcePart_norm_le`).

The tool is `MvNormBound Φ x B`: the coefficientwise absolute series of `Φ` at
`x` converges with sum at most `B`; it is submultiplicative (the Cauchy product
over the antidiagonals).
-/

@[expose] public section

open Classical
open scoped BigOperators Nat

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge Finset

section MvNormBound

variable {σ : Type*}

/-- The absolute series of `Φ` at `x` converges with sum at most `B`. -/
def MvNormBound (Φ : MvPowerSeries σ ℂ) (x : σ → ℂ) (B : ℝ) : Prop :=
  Summable (fun n => ‖MvPowerSeries.coeff n Φ * mvMonomialValue x n‖) ∧
    ∑' n, ‖MvPowerSeries.coeff n Φ * mvMonomialValue x n‖ ≤ B

theorem MvNormBound.mono {Φ : MvPowerSeries σ ℂ} {x : σ → ℂ} {B B' : ℝ}
    (h : MvNormBound Φ x B) (hB : B ≤ B') : MvNormBound Φ x B' :=
  ⟨h.1, h.2.trans hB⟩

theorem MvNormBound.nonneg {Φ : MvPowerSeries σ ℂ} {x : σ → ℂ} {B : ℝ}
    (h : MvNormBound Φ x B) : 0 ≤ B :=
  (tsum_nonneg fun _ => norm_nonneg _).trans h.2

theorem MvNormBound.one (x : σ → ℂ) : MvNormBound (1 : MvPowerSeries σ ℂ) x 1 := by
  have h := MvAbsEval.one x
  have hs : HasSum (fun n => ‖MvPowerSeries.coeff n (1 : MvPowerSeries σ ℂ) *
      mvMonomialValue x n‖) 1 := by
    have h' : (fun n => ‖MvPowerSeries.coeff n (1 : MvPowerSeries σ ℂ) * mvMonomialValue x n‖) =
        fun n => if n = 0 then 1 else 0 := by
      funext n
      rw [MvPowerSeries.coeff_one]
      split_ifs with hn
      · subst hn; simp
      · simp
    rw [h']
    exact hasSum_ite_eq _ _
  exact ⟨hs.summable, hs.tsum_eq.le⟩

theorem MvNormBound.C_mul {Φ : MvPowerSeries σ ℂ} {x : σ → ℂ} {B : ℝ} (h : MvNormBound Φ x B)
    (a : ℂ) : MvNormBound (MvPowerSeries.C a * Φ) x (‖a‖ * B) := by
  have heq : (fun n => ‖MvPowerSeries.coeff n (MvPowerSeries.C a * Φ) * mvMonomialValue x n‖) =
      fun n => ‖a‖ * ‖MvPowerSeries.coeff n Φ * mvMonomialValue x n‖ := by
    funext n
    rw [MvPowerSeries.coeff_C_mul, mul_assoc, norm_mul]
  rw [MvNormBound, heq, tsum_mul_left]
  exact ⟨h.1.mul_left _, mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩

/-- **Submultiplicativity** of the absolute series (Cauchy product). -/
theorem MvNormBound.mul {Φ Ψ : MvPowerSeries σ ℂ} {x : σ → ℂ} {B₁ B₂ : ℝ}
    (hΦ : MvNormBound Φ x B₁) (hΨ : MvNormBound Ψ x B₂) : MvNormBound (Φ * Ψ) x (B₁ * B₂) := by
  set f : (σ →₀ ℕ) → ℝ := fun n => ‖MvPowerSeries.coeff n Φ * mvMonomialValue x n‖
  set g : (σ →₀ ℕ) → ℝ := fun n => ‖MvPowerSeries.coeff n Ψ * mvMonomialValue x n‖
  have hterm : ∀ n, ‖MvPowerSeries.coeff n (Φ * Ψ) * mvMonomialValue x n‖ ≤
      ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2 := by
    intro n
    rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun kl hkl => ?_))
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, mvMonomialValue_add]
    simp only [f, g, ← norm_mul]
    ring_nf
  have hprod : Summable fun z : (σ →₀ ℕ) × (σ →₀ ℕ) => f z.1 * g z.2 :=
    hΦ.1.mul_of_nonneg hΨ.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hnorm := summable_sum_mul_antidiagonal_of_summable_mul (f := f) (g := g) hprod
  have hsum : Summable fun n => ‖MvPowerSeries.coeff n (Φ * Ψ) * mvMonomialValue x n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hnorm
  refine ⟨hsum, ?_⟩
  calc ∑' n, ‖MvPowerSeries.coeff n (Φ * Ψ) * mvMonomialValue x n‖
      ≤ ∑' n, ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2 := hsum.tsum_le_tsum hterm hnorm
    _ = (∑' n, f n) * ∑' n, g n := (hΦ.1.tsum_mul_tsum_eq_tsum_sum_antidiagonal hΨ.1 hprod).symm
    _ ≤ B₁ * B₂ := mul_le_mul hΦ.2 hΨ.2 (tsum_nonneg fun _ => norm_nonneg _) hΦ.nonneg

theorem MvNormBound.prod {V : Type*} (s : Finset V) {Φ : V → MvPowerSeries σ ℂ}
    {x : σ → ℂ} {B : V → ℝ} (h : ∀ v ∈ s, MvNormBound (Φ v) x (B v)) :
    MvNormBound (∏ v ∈ s, Φ v) x (∏ v ∈ s, B v) := by
  induction s using Finset.induction_on with
  | empty => simpa using MvNormBound.one x
  | insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.prod_insert hv]
      exact (h v (Finset.mem_insert_self v s)).mul
        (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

/-- The absolute series of the `m ≠ 0` part is the full one minus the constant term. -/
theorem MvNormBound.tsum_ne_zero_le {Φ : MvPowerSeries σ ℂ} {x : σ → ℂ} {B : ℝ}
    (h : MvNormBound Φ x B) :
    Summable (fun n => ‖if n = 0 then 0 else MvPowerSeries.coeff n Φ * mvMonomialValue x n‖) ∧
    ∑' n, ‖if n = 0 then 0 else MvPowerSeries.coeff n Φ * mvMonomialValue x n‖ ≤
      B - ‖MvPowerSeries.coeff 0 Φ‖ := by
  have heq : (fun n => ‖if n = 0 then 0 else MvPowerSeries.coeff n Φ * mvMonomialValue x n‖) =
      Function.update (fun n => ‖MvPowerSeries.coeff n Φ * mvMonomialValue x n‖) 0 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, Function.update]
  rw [heq]
  have hs := (h.1.hasSum.update 0 0)
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  simp only [mvMonomialValue_zero_index, mul_one, zero_sub, add_zero]
  linarith [h.2]

end MvNormBound

/-! ## The exponential series of one edge -/

theorem movingSourceExpSeries_hasSum_norm (e : FirstSourceEdge) (x : FirstSourceEdge → ℂ) :
    HasSum (fun n => ‖MvPowerSeries.coeff n (movingSourceExpSeries e) * mvMonomialValue x n‖)
      (Real.exp ‖x e‖) := by
  have hinj : Function.Injective (Finsupp.single e : ℕ → FirstSourceEdge →₀ ℕ) :=
    Finsupp.single_injective e
  have hcomp : ∀ k : ℕ, ‖MvPowerSeries.coeff (Finsupp.single e k) (movingSourceExpSeries e) *
      mvMonomialValue x (Finsupp.single e k)‖ = ‖x e‖ ^ k / (k ! : ℝ) := by
    intro k
    rw [movingSourceExpSeries_coeff_single]
    simp [mvMonomialValue, Finsupp.prod_single_index, div_eq_mul_inv, mul_comm, norm_pow]
  have hzero : ∀ n ∉ Set.range (Finsupp.single e),
      ‖MvPowerSeries.coeff n (movingSourceExpSeries e) * mvMonomialValue x n‖ = 0 := by
    intro n hn
    rw [movingSourceExpSeries_coeff_of_not_mem e n hn, zero_mul, norm_zero]
  rw [← hinj.hasSum_iff hzero]
  simp only [Function.comp_def, hcomp]
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (‖x e‖)

theorem movingSourceExpSeries_normBound (e : FirstSourceEdge) (x : FirstSourceEdge → ℂ) :
    MvNormBound (movingSourceExpSeries e) x (Real.exp ‖x e‖) :=
  ⟨(movingSourceExpSeries_hasSum_norm e x).summable,
    (movingSourceExpSeries_hasSum_norm e x).tsum_eq.le⟩

theorem movingSourceExpSeries_coeff_zero (e : FirstSourceEdge) :
    MvPowerSeries.coeff 0 (movingSourceExpSeries e) = 1 := by
  have h := movingSourceExpSeries_coeff_single e 0
  simpa using h

theorem movingSourceExpSeries_sub_one_normBound (e : FirstSourceEdge) (x : FirstSourceEdge → ℂ) :
    MvNormBound (movingSourceExpSeries e - 1) x (Real.exp ‖x e‖ - 1) := by
  have heq : (fun n => ‖MvPowerSeries.coeff n (movingSourceExpSeries e - 1) *
      mvMonomialValue x n‖) =
      Function.update (fun n => ‖MvPowerSeries.coeff n (movingSourceExpSeries e) *
        mvMonomialValue x n‖) 0 0 := by
    funext n
    by_cases hn : n = 0
    · subst hn
      rw [map_sub, movingSourceExpSeries_coeff_zero, MvPowerSeries.coeff_one]
      simp
    · simp [hn, Function.update, MvPowerSeries.coeff_one]
  rw [MvNormBound, heq]
  have hs := (movingSourceExpSeries_hasSum_norm e x).update 0 0
  refine ⟨hs.summable, le_of_eq ?_⟩
  rw [hs.tsum_eq, movingSourceExpSeries_coeff_zero]
  simp only [mvMonomialValue_zero_index, mul_one, norm_one]
  ring

/-! ## The vertex series -/

/-- The edge variables of one combined input meet the finite source set `J`. -/
def movingSourceInputMeets (J : Finset FirstSourceEdge) : FirstSourceCombinedInput → Prop
  | .inl p => ∃ e ∈ movingSourcePatternEdges p.1, e ∈ J
  | .inr e => e ∈ J

/-- The majorant of one vertex series at `x`: `|κ_p| ∏_{e ∈ P} e^{|x_e|}` or
`|K_e| (e^{|x_e|} − 1)`. -/
noncomputable def movingSourceVertexMajorant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (x : FirstSourceEdge → ℂ) : FirstSourceCombinedInput → ℝ
  | .inl p => ‖firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p‖ *
      ∏ e ∈ movingSourcePatternEdges p.1, Real.exp ‖x e‖
  | .inr e => ‖rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge e)‖ *
      (Real.exp ‖x e‖ - 1)

theorem movingSourceVertexSeries_normBound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (x : FirstSourceEdge → ℂ) (q : FirstSourceCombinedInput) :
    MvNormBound (movingSourceVertexSeries Q w q) x (movingSourceVertexMajorant Q w x q) := by
  cases q with
  | inl p =>
      exact (MvNormBound.prod _ fun e _ => movingSourceExpSeries_normBound e x).C_mul _
  | inr e =>
      exact (movingSourceExpSeries_sub_one_normBound e x).C_mul _

theorem movingSourceVertexSeries_coeff_zero_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (q : FirstSourceCombinedInput) :
    ‖MvPowerSeries.coeff 0 (movingSourceVertexSeries Q w q)‖ =
      movingSourceVertexMajorant Q w 0 q := by
  cases q with
  | inl p =>
      show ‖MvPowerSeries.coeff 0 (MvPowerSeries.C _ * ∏ e ∈ movingSourcePatternEdges p.1,
        movingSourceExpSeries e)‖ = _
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_zero_eq_constantCoeff, map_prod]
      simp only [← MvPowerSeries.coeff_zero_eq_constantCoeff, movingSourceExpSeries_coeff_zero,
        Finset.prod_const_one, mul_one, movingSourceVertexMajorant, Pi.zero_apply, norm_zero,
        Real.exp_zero]
  | inr e =>
      show ‖MvPowerSeries.coeff 0 (MvPowerSeries.C _ * (movingSourceExpSeries e - 1))‖ = _
      rw [MvPowerSeries.coeff_C_mul, map_sub, movingSourceExpSeries_coeff_zero,
        MvPowerSeries.coeff_one]
      simp [movingSourceVertexMajorant]

/-- The majorant at `x` is the constant term when `x` vanishes on the input's edges. -/
theorem movingSourceVertexMajorant_of_not_meets
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (q : FirstSourceCombinedInput) (hq : ¬ movingSourceInputMeets J q) :
    movingSourceVertexMajorant Q w (movingSourceExtend J A) q =
      movingSourceVertexMajorant Q w 0 q := by
  cases q with
  | inl p =>
      simp only [movingSourceVertexMajorant, Pi.zero_apply, norm_zero]
      congr 1
      refine Finset.prod_congr rfl fun e he => ?_
      have hJ : e ∉ J := fun h => hq ⟨e, he, h⟩
      simp [movingSourceExtend, hJ]
  | inr e =>
      have hJ : e ∉ J := hq
      simp [movingSourceVertexMajorant, movingSourceExtend, hJ]

theorem movingSourceVertexMajorant_nonneg
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (x : FirstSourceEdge → ℂ) (q : FirstSourceCombinedInput) :
    0 ≤ movingSourceVertexMajorant Q w x q :=
  (movingSourceVertexSeries_normBound Q w x q).nonneg

/-- The pure source coefficient in exponential form. -/
theorem movingFirstSourceCoefficient_inr
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ) (e : FirstSourceEdge) :
    movingFirstSourceCoefficient Q w J A (.inr e) =
      rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (torusFirstStepSourceEdge e) *
        (Complex.exp (movingSourceExtend J A e) - 1) := by
  show (if e ∈ J then firstSourceFreeCoefficient w (fun _ => 1)
      (fun e => if h : e ∈ J then A ⟨e, h⟩ else 0) e else 0) = _
  by_cases he : e ∈ J
  · simp only [he, ↓reduceIte, firstSourceFreeCoefficient, movingSourceExtend]
    rfl
  · simp [movingSourceExtend, he]

/-- **The vertex majorant at a source of modulus at most `R` is at most the actual
vertex coefficient at the real source `R`.** -/
theorem movingSourceVertexMajorant_le_real
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ) (R : ℝ)
    (hA : ∀ e, ‖A e‖ ≤ R) (q : FirstSourceCombinedInput) :
    movingSourceVertexMajorant Q w (movingSourceExtend J A) q ≤
      ‖movingFirstSourceCoefficient Q w J (fun _ => (R : ℂ)) q‖ := by
  have hext (e : FirstSourceEdge) : ‖movingSourceExtend J A e‖ ≤
      (movingSourceExtend J (fun _ => (R : ℂ)) e).re := by
    unfold movingSourceExtend
    split_ifs with he
    · simpa using hA ⟨e, he⟩
    · simp
  cases q with
  | inl p =>
      show _ ≤ ‖rgPlanarPatternSourceMultiplier p.1
          (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then (R : ℂ) else 0) *
          firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p‖
      rw [rgPlanarPatternSourceMultiplier_movingSource, norm_mul, norm_prod, mul_comm]
      simp only [movingSourceVertexMajorant, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        fun e _ => Real.exp_le_exp.mpr (hext e)) (norm_nonneg _)
  | inr e =>
      rw [movingFirstSourceCoefficient_inr, norm_mul]
      simp only [movingSourceVertexMajorant]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hre : movingSourceExtend J (fun _ => (R : ℂ)) e =
          ((movingSourceExtend J (fun _ => (R : ℂ)) e).re : ℂ) := by
        unfold movingSourceExtend
        split_ifs <;> simp
      rw [hre, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      refine (sub_le_sub_right (Real.exp_le_exp.mpr (hext e)) 1).trans (le_abs_self _)

/-- The `m ≠ 0` term of the tuple Taylor series at the source `A` (zero at `m = 0`). -/
noncomputable def movingSourceTupleSourceTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (m : CoefficientRgFirstStepPlanarMultiIndex)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) : ℂ :=
  if m = 0 then 0 else movingSourceTupleTaylor Q w m i * mvMonomialValue (movingSourceExtend J A) m

/-- **The source-dependent part of one tuple is majorized** (Theorem 5.13 [`thm:bulk-first-step`]): at a
source `A` on `J` with `|A| ≤ R`, the absolute values of the `m ≠ 0` terms of the
tuple Taylor series are summable with sum at most the modulus of the tuple
coefficient at the real source `R`, and zero when no vertex of the tuple carries an
edge of `J`. -/
theorem movingSourceTupleTaylor_sourcePart_norm_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ) (R : ℝ)
    (hA : ∀ e, ‖A e‖ ≤ R) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    Summable (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      ‖movingSourceTupleSourceTerm Q w J A m i‖) ∧
    ∑' m : CoefficientRgFirstStepPlanarMultiIndex, ‖movingSourceTupleSourceTerm Q w J A m i‖ ≤
      if ∃ v, movingSourceInputMeets J (i.2 v) then
        ‖∏ v, movingFirstSourceCoefficient Q w J (fun _ => (R : ℂ)) (i.2 v)‖ else 0 := by
  set x := movingSourceExtend J A
  have hN : MvNormBound (∏ v, movingSourceVertexSeries Q w (i.2 v)) x
      (∏ v, movingSourceVertexMajorant Q w x (i.2 v)) :=
    MvNormBound.prod _ fun v _ => movingSourceVertexSeries_normBound Q w x (i.2 v)
  obtain ⟨hs, hle⟩ := hN.tsum_ne_zero_le
  refine ⟨hs.congr fun m => ?_, (le_of_eq (tsum_congr fun m => ?_)).trans (hle.trans ?_)⟩
  · unfold movingSourceTupleSourceTerm movingSourceTupleTaylor
    split_ifs <;> rfl
  · unfold movingSourceTupleSourceTerm movingSourceTupleTaylor
    split_ifs <;> rfl
  have h0 : ‖MvPowerSeries.coeff 0 (∏ v, movingSourceVertexSeries Q w (i.2 v))‖ =
      ∏ v, movingSourceVertexMajorant Q w 0 (i.2 v) := by
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_prod, norm_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, movingSourceVertexSeries_coeff_zero_norm]
  rw [h0]
  split_ifs with hm
  · have h0nn : 0 ≤ ∏ v, movingSourceVertexMajorant Q w 0 (i.2 v) :=
      Finset.prod_nonneg fun v _ => movingSourceVertexMajorant_nonneg Q w 0 (i.2 v)
    rw [norm_prod]
    refine (sub_le_self _ h0nn).trans (Finset.prod_le_prod₀
      (fun v _ => movingSourceVertexMajorant_nonneg Q w x (i.2 v))
      fun v _ => movingSourceVertexMajorant_le_real Q w J A R hA (i.2 v))
  · simp only [not_exists] at hm
    rw [sub_nonpos]
    exact le_of_eq (Finset.prod_congr rfl fun v _ =>
      movingSourceVertexMajorant_of_not_meets Q w J A (i.2 v) (hm v))

end TiltedIsing.Impl.RG

/-!
## `movingSourceTupleTaylor_sourcePart_norm_le` (PROVEN, no premise)

For a split certificate `Q`, weights `w`, finite source set `J`, a source `A` on `J`
with `‖A e‖ ≤ R` and an input tuple `i`: the family `m ↦ ‖[m ≠ 0] Taylor_m(i) A^m‖` is
summable, with sum at most `‖∏_v c_v(R)‖` (the tuple coefficient at the real source
`R` on `J`) when some vertex of `i` carries an edge of `J`
(`movingSourceInputMeets`), and at most `0` otherwise. Source: the vertex
coefficients `κ_p ∏_{e∈P} e^{A(e)}` and `K_e(e^{A(e)} − 1)` of Step 6 of the proof of Proposition 5.12 [`st:first-sources`], and
the source-marked norm of Theorem 5.13 [`thm:bulk-first-step`]. Generic tool: `MvNormBound` with
`MvNormBound.mul` (Cauchy product) and `.prod`.
-/
