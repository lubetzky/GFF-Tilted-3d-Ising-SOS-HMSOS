-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingCarry
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-! # The weighted Banach chart of all anchored quotient jet rows -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The space of positive-degree anchored coefficient arrays. -/
abbrev FiniteVolumeJetRows (Γ : AddSubgroup (ℤ × ℤ)) :=
  (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ

/-- The countable coefficient index, including every jet label. -/
abbrev FiniteVolumeJetIndex (Γ : AddSubgroup (ℤ × ℤ)) :=
  Σ n : ℕ, (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[Γ])

/-- The weight absorbed in each coordinate of the quotient ℓ¹ chart. -/
@[expose] noncomputable def finiteVolumeJetChartWeight (Γ : AddSubgroup (ℤ × ℤ))
    (κ ρ s : ℝ) (i : FiniteVolumeJetIndex Γ) : ℝ :=
  (ρ ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2) / (i.1 + 2).factorial) *
    (s ^ jetWordOrder i.2.1 *
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2))))

/-- The chart coefficient weights are strictly positive. -/
theorem finiteVolumeJetChartWeight_pos (Γ : AddSubgroup (ℤ × ℤ))
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (i : FiniteVolumeJetIndex Γ) :
    0 < finiteVolumeJetChartWeight Γ κ ρ s i := by
  unfold finiteVolumeJetChartWeight
  positivity

/-- The full quotient row norm is exactly the sum of the individual
weighted coefficients. The ordered factorial is unchanged. -/
theorem finiteVolumeJetRowNorm_eq_chart_sum (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] (K : FiniteVolumeJetRows Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    finiteVolumeJetRowNorm Γ K κ ρ s = ∑' i : FiniteVolumeJetIndex Γ,
      ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ s i * ‖K i.1 i.2.1 i.2.2‖) := by
  classical
  unfold finiteVolumeJetRowNorm
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_prod']
  rw [← mul_assoc, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro a
  have hf : 0 < ((n + 2).factorial : ℝ) := by positivity
  have hfac : ENNReal.ofReal ((n + 2).factorial : ℝ) = ((n + 2).factorial : ENNReal) := by
    norm_cast
  have hw (q : Fin (n + 1) → Q[Γ]) :
      0 ≤ s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q))) *
        ‖K n a q‖ := by positivity
  simp_rw [tsum_fintype (f := fun q : Fin (n + 1) → Q[Γ] =>
    ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, q⟩ * ‖K n a q‖))]
  have hscale : 0 ≤ ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) /
      ((n + 2).factorial : ℝ) := by positivity
  rw [← div_eq_mul_inv, ← hfac, ← ENNReal.ofReal_div_of_pos hf, ← ENNReal.ofReal_mul hscale]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro q _
    simp only [finiteVolumeJetChartWeight, mul_assoc]
  · intro q _
    exact mul_nonneg (by positivity) (hw q)

/-- Complete ambient chart for the weighted coefficient arrays.
Each coordinate is encoded by multiplication with its positive weight. -/
noncomputable abbrev FiniteVolumeJetChart (Γ : AddSubgroup (ℤ × ℤ)) :=
  lp (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1

/-- Decode a chart vector as a coefficient array. -/
@[expose] noncomputable def finiteVolumeJetChartDecode
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ s : ℝ) (u : FiniteVolumeJetChart Γ) :
    FiniteVolumeJetRows Γ :=
  fun n a q => u ⟨n, a, q⟩ / (finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, q⟩ : ℂ)

/-- Decoding preserves the exact norm, including all derivative powers. -/
theorem finiteVolumeJetChartDecode_norm (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : FiniteVolumeJetChart Γ) :
    finiteVolumeJetRowNorm Γ (finiteVolumeJetChartDecode Γ κ ρ s u) κ ρ s =
      ENNReal.ofReal ‖u‖ := by
  rw [finiteVolumeJetRowNorm_eq_chart_sum Γ _ κ ρ s hρ hs]
  have he (i : FiniteVolumeJetIndex Γ) :
      finiteVolumeJetChartWeight Γ κ ρ s i *
        ‖finiteVolumeJetChartDecode Γ κ ρ s u i.1 i.2.1 i.2.2‖ = ‖u i‖ := by
    have hw := finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs i
    rw [finiteVolumeJetChartDecode, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    field_simp
  simp_rw [he]
  have hsum : Summable (fun i => ‖u i‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp u.property
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (u i)) hsum]
  congr 1
  symm
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) u

/-- Encode a finite-norm quotient coefficient array in the complete chart. -/
@[expose] noncomputable def finiteVolumeJetChartEncode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (K : FiniteVolumeJetRows Γ)
    (hK : finiteVolumeJetRowNorm Γ K κ ρ s < ⊤) : FiniteVolumeJetChart Γ := by
  let u (i : FiniteVolumeJetIndex Γ) := (finiteVolumeJetChartWeight Γ κ ρ s i : ℂ) *
    K i.1 i.2.1 i.2.2
  have hu (i : FiniteVolumeJetIndex Γ) : ‖u i‖ =
      finiteVolumeJetChartWeight Γ κ ρ s i * ‖K i.1 i.2.1 i.2.2‖ := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs i)]
  have hfin : (∑' i, ENNReal.ofReal ‖u i‖) ≠ ⊤ := by
    rw [finiteVolumeJetRowNorm_eq_chart_sum Γ K κ ρ s hρ hs] at hK
    simpa only [hu] using hK.ne
  have hsum := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hfin)
  have hsum' : Summable (fun i => ‖u i‖) := by
    simpa only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (norm_nonneg _)] using hsum
  exact ⟨u, memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum')⟩

/-- Decoding recovers the exact ordered row, independently of its proof of finiteness. -/
theorem finiteVolumeJetChartDecode_encode (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype Q[Γ]] (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (K : FiniteVolumeJetRows Γ)
    (hK : finiteVolumeJetRowNorm Γ K κ ρ s < ⊤) :
    finiteVolumeJetChartDecode Γ κ ρ s (finiteVolumeJetChartEncode Γ κ ρ s hρ hs K hK) = K := by
  funext n a q
  let w := finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, q⟩
  change (w : ℂ) * K n a q / (w : ℂ) = K n a q
  have hw : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs ⟨n, a, q⟩).ne'
  exact mul_div_cancel_left₀ _ hw

/-- The carry of an arbitrary quotient row to the next scale is a
continuous linear map of norm at most two. -/
@[expose] noncomputable def finiteVolumeJetHalfCarry
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    FiniteVolumeJetChart Γ →L[ℂ] FiniteVolumeJetChart Γ := by
  let V := FiniteVolumeJetChart Γ
  have hh : 0 < s / 2 := by positivity
  let K := finiteVolumeJetChartDecode Γ κ ρ s
  have hhalf (u : V) :
      finiteVolumeJetRowNorm Γ (K u) κ ρ (s / 2) ≤ ENNReal.ofReal (2 * ‖u‖) := by
    apply (finiteVolumeJetRowNorm_half_le Γ (K u) hκ hρ.le hs).trans_eq
    rw [finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs u, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  let T (u : V) : V := finiteVolumeJetChartEncode Γ κ ρ (s / 2) hρ hh (K u)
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
  have hA (u : V) : ‖A u‖ ≤ 2 * ‖u‖ := by
    have h := hhalf u
    have he : ENNReal.ofReal ‖T u‖ =
        finiteVolumeJetRowNorm Γ (K u) κ ρ (s / 2) := by
      rw [← finiteVolumeJetChartDecode_norm Γ κ ρ (s / 2) hρ hh (T u)]
      rw [show finiteVolumeJetChartDecode Γ κ ρ (s / 2) (T u) = K u from
        finiteVolumeJetChartDecode_encode Γ κ ρ (s / 2) hρ hh _ _]
    rw [← he] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  exact A.mkContinuous 2 hA

/-- The chart carry uses the same engineering constant as the coefficient norm. -/
theorem finiteVolumeJetHalfCarry_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    ‖finiteVolumeJetHalfCarry Γ κ ρ s hκ hρ hs‖ ≤ 2 := by
  unfold finiteVolumeJetHalfCarry
  exact LinearMap.mkContinuous_norm_le _ zero_le_two _

/-- The twisted finite representative of any admissible endpoint,
as a vector in the complete quotient chart. -/
@[expose] noncomputable def JetKernel.periodizedChart
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a i γ, ‖τ n a i γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) :
    FiniteVolumeJetChart Γ :=
  finiteVolumeJetChartEncode Γ κ ρ s hρ hs
    (fun n a => V.periodizedRelativeRow Γ (n + 1) a (τ n a))
    ((V.periodizedRelativeRow_norm_le Γ τ hτ hκ hρ hs hV).trans_lt hV)

/-- The finite endpoint chart uses the actual twisted periodization
and inherits its planar dimensionless norm bound. -/
theorem JetKernel.periodizedChart_norm_le
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n a i γ, ‖τ n a i γ‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) :
    let u := V.periodizedChart Γ τ hτ κ ρ s hκ hρ hs hV
    finiteVolumeJetChartDecode Γ κ ρ s u =
      (fun n a => V.periodizedRelativeRow Γ (n + 1) a (τ n a)) ∧
    ENNReal.ofReal ‖u‖ ≤ V.normAt κ ρ s := by
  intro u
  have hu : finiteVolumeJetChartDecode Γ κ ρ s u =
      (fun n a => V.periodizedRelativeRow Γ (n + 1) a (τ n a)) :=
    finiteVolumeJetChartDecode_encode Γ κ ρ s hρ hs _
      ((V.periodizedRelativeRow_norm_le Γ τ hτ hκ hρ hs hV).trans_lt hV)
  refine ⟨hu, ?_⟩
  rw [← finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs u, hu]
  exact V.periodizedRelativeRow_norm_le Γ τ hτ hκ hρ hs hV

end TiltedIsing.Impl.RG
