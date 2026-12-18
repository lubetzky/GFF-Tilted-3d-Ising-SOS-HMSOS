-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAssembly
public import TiltedIsing.Impl.Interface.InterfaceGroupSixClassMarked

/-! # The rooted budget statement at the concrete enlargement

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "Reserving half the energy as in `prop:history-group-tails` still gives the `thin` bound `e^{-A_β|P|}` with `A_β = cβ^{2/5}`. For `fat` groups the auxiliary sum `eq:interface-perturbed-auxiliary-budget` gives `e^{o_β(1)|P|}` and the same rooted entropy bound applies. Both envelopes absorb the extra `e^{Cε_β|P|}`."  This file proves
`InterfaceRootedBudgetStatement interfaceWitnessEnlargementFn` (`InterfaceConcreteAnalyticInputs`).

Parameters: `k = 1/16`; `ε = ‖U‖ e^{-c‖U‖β}`, `γ = 2 C e^{-cβ}`, `κ₀ = 2ε + 2γ`, `t = β - ε - γ`;
`σ = rate_β + 2κ₀ + C_b e^{-t/64}` (the `fat` per-tile exponent: the rooted entropy rate plus the shifted
pattern coefficient plus the positive-budget rate); `ζ = |σ| + B^{-1/2}`; `fat` tail
`η_f = 2√B e^{-2√B}` and `thin` tail `η_t = 1458 e^{-β^{2/5}/64}`; `η = η_f + η_t`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
open scoped InterfaceDiscreteMeasurable
noncomputable section

theorem tendsto_exp_neg_mul' {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β : ℝ => Real.exp (-a * β)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  refine h.congr fun β => ?_
  show Real.exp (-(a * β)) = Real.exp (-a * β)
  rw [neg_mul]

/-- **`InterfaceRootedBudgetStatement` at the concrete enlargement** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceRootedBudgetStatement_concrete :
    InterfaceRootedBudgetStatement interfaceWitnessEnlargementFn := by
  intro C₀ U K hK C c hC hc
  obtain ⟨cf, ratef, β₁, Cbf, t₀f, hcf, hratef, hCbf, hfat⟩ := interfaceFatRootedSum_le U
  obtain ⟨Cbt, t₀t, hCbt, hthin⟩ := interfaceThinRootedSum_le U
  -- parameter functions
  set ε : ℝ → ℝ := fun β => U.normC * Real.exp (-U.normc * β) with hεdef
  set γ : ℝ → ℝ := fun β => 2 * C * Real.exp (-c * β) with hγdef
  set ts : ℝ → ℝ := fun β => β - ε β - γ β with htsdef
  set κ₀ : ℝ → ℝ := fun β => 2 * ε β + 2 * γ β with hκ₀def
  set σ : ℝ → ℝ := fun β => ratef β + 2 * κ₀ β + interfacePositiveBudgetRate Cbf (ts β) with hσdef
  set ζ : ℝ → ℝ := fun β => |σ β| + 1 / Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ) with hζdef
  set ηf : ℝ → ℝ := fun β => 2 * Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ) *
    Real.exp (-(2 * Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ))) with hηfdef
  set ηt : ℝ → ℝ := fun β => 1458 * Real.exp (-(β ^ (2 / 5 : ℝ) / 64)) with hηtdef
  -- limits
  have hε : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul' U.normc_pos).const_mul U.normC
    rw [mul_zero] at h
    exact h
  have hγ : Tendsto γ atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul' hc).const_mul (2 * C)
    rw [mul_zero] at h
    exact h
  have hts : Tendsto ts atTop atTop := by
    have h := tendsto_id.atTop_add (hε.neg.sub hγ)
    refine h.congr fun β => ?_
    simp only [htsdef, id]; ring
  have hrb : Tendsto (fun β => interfacePositiveBudgetRate Cbf (ts β)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun β => -(ts β / 64)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hts.atTop_div_const (by norm_num))
    have h2 := Real.tendsto_exp_atBot.comp h1
    have h3 := h2.const_mul Cbf
    simpa [interfacePositiveBudgetRate, neg_div, Function.comp] using h3
  have hσ : Tendsto σ atTop (𝓝 0) := by
    have := (hratef.add (((hε.const_mul 2).add (hγ.const_mul 2)).const_mul 2)).add hrb
    simpa using this
  have hδ₀ : Tendsto (fun β : ℝ => 1 / Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_sqrt_atTop.comp historyBudget_tendsto_atTop
    have h2 := tendsto_inv_atTop_zero.comp h
    refine h2.congr fun β => ?_
    simp only [Function.comp, one_div, historyBudget]
  have hζ : Tendsto ζ atTop (𝓝 0) := by
    have h := hσ.abs.add hδ₀
    rw [abs_zero, zero_add] at h
    exact h
  have hηf : Tendsto ηf atTop (𝓝 0) := fatTail_tendsto
  have hηt : Tendsto ηt atTop (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ => β ^ (2 / 5 : ℝ) / 64) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).atTop_div_const (by norm_num)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 1458
    simpa [Function.comp] using h2
  -- eventual facts
  have hev : ∀ᶠ β : ℝ in atTop, 1 ≤ β ∧ ε β ≤ 1 / 16 ∧ γ β ≤ 1 / 16 ∧ β₁ ≤ β ∧ 2 * t₀f ≤ β ∧
      4 * t₀t ≤ β ∧ Cbt * Real.exp (-(β / 256)) ≤ 1 / 2 ∧ 64 ≤ β ^ (2 / 5 : ℝ) ∧
      729 * Real.exp (-(β ^ (2 / 5 : ℝ) / 64)) ≤ 1 / 2 := by
    have h7 : Tendsto (fun β : ℝ => Cbt * Real.exp (-(β / 256))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => β / 256) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
      simpa [Function.comp] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul Cbt
    have h9 : Tendsto (fun β : ℝ => 729 * Real.exp (-(β ^ (2 / 5 : ℝ) / 64))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun β : ℝ => β ^ (2 / 5 : ℝ) / 64) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).atTop_div_const (by norm_num)
      simpa [Function.comp] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 729
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      hγ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)),
      eventually_ge_atTop β₁, eventually_ge_atTop (2 * t₀f), eventually_ge_atTop (4 * t₀t),
      h7.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop 64,
      h9.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      β h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2.le, h3.le, h4, h5, h6, h7.le, h8, h9.le⟩
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1 / 16, ζ, fun β => ηf β + ηt β, β₀, by norm_num, hζ, by simpa using hηf.add hηt, ?_⟩
  intro β hβ
  obtain ⟨hb1, hbε, hbγ, hbβ₁, hbt₀f, hbt₀t, hbCbt, hb64, hb729⟩ := hβ₀ β hβ
  have hβ0 : 0 < β := by linarith
  have hBpos : (1 : ℕ) ≤ ⌈Real.sqrt β⌉₊ := by
    apply Nat.one_le_iff_ne_zero.mpr
    exact (Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hβ0)).ne'
  have hε0 : 0 ≤ ε β := by simp only [hεdef]; exact mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
  have hγ0 : 0 ≤ γ β := by simp only [hγdef]; exact mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hts2 : β / 2 ≤ ts β := by simp only [htsdef]; linarith
  have hζ0 : 0 ≤ ζ β := by
    simp only [hζdef]; exact add_nonneg (abs_nonneg _) (by positivity)
  refine ⟨hζ0, ⌈3 * historyRadius β / cf⌉₊ + 7, ?_⟩
  intro n Θ₁ Θ₂ hn hKs M
  have hn7 : (7 : ℝ) ≤ (n : ℝ) := by
    have : 7 ≤ (n : ℕ) := (Nat.le_add_left 7 _).trans hn
    exact_mod_cast this
  have hnR : 3 * historyRadius β / cf ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 7).trans hn)
  have hsys3 := flatTorusSystole_ge_third n Θ₁ Θ₂
  have hsys1 : historyRadius β ≤ cf * flatTorusSystole n Θ₁ Θ₂ := by
    have h1 : 3 * historyRadius β ≤ cf * (n : ℝ) :=
      ((div_le_iff₀ hcf).mp hnR).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_left hsys3 hcf.le]
  have hsys2 : 2 < flatTorusSystole n Θ₁ Θ₂ := by linarith
  have hκ₀ : κ₀ β ≤ 1 / 4 := by simp only [hκ₀def]; linarith
  have hκ₀0 : 0 ≤ κ₀ β := by simp only [hκ₀def]; linarith
  refine interfaceRootedBound_of_sums U β M ((1 / 16) * β ^ (2 / 5 : ℝ) / 4) (2 * C * Real.exp (-c * β))
    (ζ β) (ηf β) (ηt β) ?_ ?_
  · -- the fat groups
    intro x L hL
    have hσζ : σ β - 2 * ζ β ≤ -(2 / Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ)) := by
      simp only [hζdef]
      have := le_abs_self (σ β)
      have := abs_nonneg (σ β)
      rw [mul_add, show 2 * (1 / Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ)) =
        2 / Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ) by ring]
      linarith
    have hu : Real.exp (ratef β) * Real.exp (2 * (κ₀ β - ζ β) +
        interfacePositiveBudgetRate Cbf (ts β)) ≤
        Real.exp (-(2 / Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : ratef β + (2 * (κ₀ β - ζ β) + interfacePositiveBudgetRate Cbf (ts β)) =
          σ β - 2 * ζ β := by simp only [hσdef]; ring
      linarith
    have hlt : Real.exp (ratef β) * Real.exp (2 * (κ₀ β - ζ β) +
        interfacePositiveBudgetRate Cbf (ts β)) < 1 := by
      refine lt_of_le_of_lt hu ?_
      rw [Real.exp_lt_one_iff]
      have hs : 0 < Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ) := by
        apply Real.sqrt_pos.mpr
        exact_mod_cast hBpos
      have : 0 < 2 / Real.sqrt (⌈Real.sqrt β⌉₊ : ℝ) := by positivity
      linarith
    have h := hfat β hbβ₁ (ts β) (by linarith) M hsys1 hsys2 (2 * (κ₀ β - ζ β)) x L hL hlt
    let u := Real.exp (ratef β) * Real.exp (2 * (κ₀ β - ζ β) +
      interfacePositiveBudgetRate Cbf (ts β))
    have hpow : u ^ (2 * ⌈Real.sqrt β⌉₊) ≤ u ^ ⌈Real.sqrt β⌉₊ := by
      rw [two_mul, pow_add]
      exact mul_le_of_le_one_right (by dsimp [u]; positivity)
        (pow_le_one₀ (by dsimp [u]; positivity) hlt.le)
    refine h.trans ((div_le_div_of_nonneg_right hpow (sub_nonneg.mpr hlt.le)).trans ?_)
    exact fatTail_le hBpos (by positivity) hu
  · -- the thin groups
    intro x L hL
    have hts0 : 0 ≤ ts β := by linarith
    have hHB := interfaceHistoryBudget_pos hβ0
    have hfloor := thinFloor_ge hb1 hts2
    have hrbt : interfacePositiveBudgetRate Cbt (ts β / 2) ≤ 1 / 2 := by
      unfold interfacePositiveBudgetRate
      refine le_trans ?_ hbCbt
      apply mul_le_mul_of_nonneg_left _ hCbt.le
      apply Real.exp_le_exp.mpr
      linarith
    have hE : 2 * (κ₀ β - ζ β) + 2 * ((1 / 16) * β ^ (2 / 5 : ℝ) / 4) -
        (ts β / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
        interfacePositiveBudgetRate Cbt (ts β / 2) ≤ -(β ^ (2 / 5 : ℝ) / 64) := by
      nlinarith [hfloor, hrbt, hκ₀, hζ0, hb64]
    have hq : Real.exp (2 * (κ₀ β - ζ β) + 2 * ((1 / 16) * β ^ (2 / 5 : ℝ) / 4) -
        (ts β / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
        interfacePositiveBudgetRate Cbt (ts β / 2)) ≤ Real.exp (-(β ^ (2 / 5 : ℝ) / 64)) :=
      Real.exp_le_exp.mpr hE
    have h729 : (729 : ℝ) * Real.exp (2 * (κ₀ β - ζ β) + 2 * ((1 / 16) * β ^ (2 / 5 : ℝ) / 4) -
        (ts β / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
        interfacePositiveBudgetRate Cbt (ts β / 2)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hq (by norm_num)).trans hb729
    have h := hthin β hHB (ts β) hts0 (by linarith) M
      (2 * (κ₀ β - ζ β) + 2 * ((1 / 16) * β ^ (2 / 5 : ℝ) / 4)) x L hL (by linarith)
    refine h.trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    have hpos := Real.exp_nonneg (2 * (κ₀ β - ζ β) + 2 * ((1 / 16) * β ^ (2 / 5 : ℝ) / 4) -
        (ts β / 2) * (historyThinThreshold β / (interfaceHistoryBudget β)) +
        interfacePositiveBudgetRate Cbt (ts β / 2))
    simp only [hηtdef]
    nlinarith [mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 729), Real.exp_nonneg (-(β ^ (2 / 5 : ℝ) / 64))]

/-- **The quenched clauses (1), (2) of `prop:interface-perturbed-conditional-locality` at the concrete
objects** (the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]): the two closed analytic statements are now proved at the source's
witness family `interfaceSixClassFamily` and enlargement `interfaceWitnessEnlargementFn`, so the
conditional helper `interfaceQuenchedLocality_of_rooted_witness` has no remaining hypothesis. -/
theorem interfaceQuenchedLocalityStatement_concrete :
    InterfaceQuenchedLocalityStatement
      (fun {_} U β n Θ₁ Θ₂ => interfaceSixClassFamily U β n Θ₁ Θ₂) interfaceWitnessEnlargementFn :=
  interfaceQuenchedLocality_of_rooted_witness interfaceWitnessEnlargementFn_propsAll
    interfaceRootedBudgetStatement_concrete interfaceWitnessAlternativeStatement_concrete

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceRootedBudgetStatement_concrete`, `interfaceQuenchedLocalityStatement_concrete`

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the `thin` envelope with half the energy reserved still gives `e^{-A_β|P|}`,
`A_β = cβ^{2/5}`; the `fat` envelope remains `e^{o(1)|P|}` with rooted entropy `o(1)`; the proof first bounds, at the anchors of the marks, the product of the factors
`1 + w_X e^{c₀βm_X/2}`).
Lean: `InterfaceRootedBudgetStatement interfaceWitnessEnlargementFn` (statement of `InterfaceConcreteAnalyticInputs`,
unchanged): `∀ U K C c > 0, ∃ k ζ η β₀`, `k > 0`, `ζ, η → 0`, `∀ β ≥ β₀`, `0 ≤ ζ β` and `∃ n₀`, `∀` tori `n₀ ≤ n`
with slopes in `K`, `∀ M`: `InterfaceRootedGroupActivityBound U M (enlarge U β M) (interfaceThinGroup β _) β (k β^{2/5}/4)
(2 C e^{-cβ}) (ζ β) (η β)`. Constants here: `k = 1/16`; `ε = ‖U‖ e^{-c‖U‖β}`, `γ = 2Ce^{-cβ}`, `t = β - ε - γ`;
`ζ = |σ| + B^{-1/2}`, `σ = rate_β + 2(2ε+2γ) + C_b e^{-t/64}` (rate: `interfaceFatPatternCount_le`, from
`interfaceSixClassFamily_uniformEntropy`), `η = 2√B e^{-2√B} + 1458 e^{-β^{2/5}/64}`; `n₀` depends on `β` (needs
`R_β ≤ c_f · systole`, `2 < systole`). The slope range `K` is not used. Premises: none. Index sets: the tsum of
`interfacePerturbedGroupActivity_le` ranges over all groups of compatible collections, containing every genuine
group (`interfacePatternSum_le_of_tsum`).
`interfaceQuenchedLocalityStatement_concrete`: `InterfaceQuenchedLocalityStatement` at the concrete family and
enlargement, by `interfaceQuenchedLocality_of_rooted_witness` from the two proved statements.
-/
