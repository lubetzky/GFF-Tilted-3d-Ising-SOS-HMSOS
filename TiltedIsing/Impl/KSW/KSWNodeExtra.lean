-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWNodeData

/-! # KSW node data, additions

Uniform cubic remainder at the nodes, node separation, the global bound
`P ≥ c · min(1, dist)²`, and the bridge from `iteratedFDeriv` to `iteratedDeriv` along lines. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics Metric Set
open scoped Classical Topology ContDiff

noncomputable section

/-- Local cubic remainder at one node: `|P(chart(x_p + y)) − 4π² q_H(y)| ≤ C ‖y‖³` for `‖y‖ ≤ δ`. -/
theorem ksw_near_cubic_local {P : TorusPoint → ℝ} {p : TorusPoint} {H : Hessian}
    (hn : positiveNode P p H) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ y : I2 → ℝ, ‖y‖ ≤ δ →
      |P (torusChart (kswNodeCoord p + y)) - 4 * Real.pi ^ 2 * quadratic H y| ≤ C * ‖y‖ ^ 3 := by
  obtain ⟨hu, -, -, -, -, -, hO⟩ := hn
  obtain ⟨C, hC, hb⟩ := hO.exists_pos
  have hb' := hb.bound
  rw [Metric.eventually_nhds_iff] at hb'
  obtain ⟨ε, hε, hεb⟩ := hb'
  refine ⟨8 * C, ε / 4, by positivity, by positivity, fun y hy => ?_⟩
  set x : I2 → ℝ := (2 : ℝ) • y with hx
  have hxn : ‖x‖ = 2 * ‖y‖ := by
    rw [hx, norm_smul]; simp
  have hxy : (1 / 2 : ℝ) • x = y := by
    rw [hx, smul_smul]; norm_num
  have hdist : dist x 0 < ε := by
    rw [dist_zero_right, hxn]; linarith
  have h := hεb hdist
  rw [ksw_node_apply (P := P) hu x, hxy] at h
  have hq : quadratic H x = 4 * quadratic H y := by
    rw [ksw_quadratic_apply, ksw_quadratic_apply]
    simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [hq, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hn3 : |‖x‖ ^ 3| = ‖x‖ ^ 3 := abs_of_nonneg (by positivity)
  rw [hn3, hxn] at h
  calc _ = |P (torusChart (kswNodeCoord p + y)) - Real.pi ^ 2 * (4 * quadratic H y)| := by
        congr 1; ring
    _ ≤ _ := h
    _ = _ := by ring

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem ksw_abs_quadratic_le (H : Hessian) (y : I2 → ℝ) :
    |quadratic H y| ≤ (|H 0 0| + |H 0 1 + H 1 0| + |H 1 1|) * ‖y‖ ^ 2 := by
  rw [ksw_quadratic_apply]
  have h0 : |y 0| ≤ ‖y‖ := by simpa using norm_le_pi_norm y 0
  have h1 : |y 1| ≤ ‖y‖ := by simpa using norm_le_pi_norm y 1
  have e1 : |H 0 0 * y 0 ^ 2| ≤ |H 0 0| * ‖y‖ ^ 2 := by
    rw [abs_mul, abs_pow]; gcongr
  have e2 : |(H 0 1 + H 1 0) * y 0 * y 1| ≤ |H 0 1 + H 1 0| * ‖y‖ ^ 2 := by
    rw [abs_mul, abs_mul, sq]
    calc |H 0 1 + H 1 0| * |y 0| * |y 1| ≤ |H 0 1 + H 1 0| * ‖y‖ * ‖y‖ := by gcongr
      _ = _ := by ring
  have e3 : |H 1 1 * y 1 ^ 2| ≤ |H 1 1| * ‖y‖ ^ 2 := by
    rw [abs_mul, abs_pow]; gcongr
  calc _ ≤ |H 0 0 * y 0 ^ 2| + |(H 0 1 + H 1 0) * y 0 * y 1| + |H 1 1 * y 1 ^ 2| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- Global cubic remainder, uniform in the nodes: for all `y`. -/
theorem KSWHyp.near_cubic (h : KSWHyp P zeros H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : Fin (m + 1)) (y : I2 → ℝ),
      |(P ∘ torusChart) (kswNodes zeros j + y) - 4 * Real.pi ^ 2 * quadratic (H j) y|
        ≤ C * ‖y‖ ^ 3 := by
  have hj := fun j => ksw_near_cubic_local (h.2.2.2 j)
  choose C δ hC hδ hb using hj
  obtain ⟨B0, hB0⟩ := ksw_periodic_bdd h.continuous (ksw_chart_periodic P)
  have : Nonempty (Fin (m + 1)) := ⟨0⟩
  set Cm : ℝ := Finset.univ.sup' Finset.univ_nonempty C with hCm
  set δm : ℝ := Finset.univ.inf' Finset.univ_nonempty δ with hδm
  have hδm0 : 0 < δm := (Finset.lt_inf'_iff _).2 fun j _ => hδ j
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun j => |H j 0 0| + |H j 0 1 + H j 1 0| + |H j 1 1|) with hM
  have hM0 : 0 ≤ M := by
    refine le_trans (by positivity) (Finset.le_sup' (fun j => |H j 0 0| + |H j 0 1 + H j 1 0| +
      |H j 1 1|) (Finset.mem_univ 0))
  have hCm0 : 0 < Cm := lt_of_lt_of_le (hC 0) (Finset.le_sup' C (Finset.mem_univ 0))
  refine ⟨Cm + |B0| / δm ^ 3 + 4 * Real.pi ^ 2 * M / δm, by positivity, fun j y => ?_⟩
  have hCj : C j ≤ Cm := Finset.le_sup' C (Finset.mem_univ j)
  have hMj : |H j 0 0| + |H j 0 1 + H j 1 0| + |H j 1 1| ≤ M :=
    Finset.le_sup' (fun j => |H j 0 0| + |H j 0 1 + H j 1 0| + |H j 1 1|) (Finset.mem_univ j)
  have hδj : δm ≤ δ j := Finset.inf'_le _ (Finset.mem_univ j)
  by_cases hy : ‖y‖ ≤ δm
  · calc _ ≤ C j * ‖y‖ ^ 3 := hb j y (hy.trans hδj)
      _ ≤ _ := by
        have : 0 ≤ ‖y‖ ^ 3 := by positivity
        nlinarith [show 0 ≤ |B0| / δm ^ 3 * ‖y‖ ^ 3 by positivity,
          show 0 ≤ 4 * Real.pi ^ 2 * M / δm * ‖y‖ ^ 3 by positivity]
  · push_neg at hy
    have hy3 : δm ^ 3 ≤ ‖y‖ ^ 3 := by gcongr
    have hP : |(P ∘ torusChart) (kswNodes zeros j + y)| ≤ |B0| := by
      have := hB0 (kswNodes zeros j + y)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    have hq := ksw_abs_quadratic_le (H j) y
    have hq' : |4 * Real.pi ^ 2 * quadratic (H j) y| ≤ 4 * Real.pi ^ 2 * M * ‖y‖ ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
      calc _ ≤ 4 * Real.pi ^ 2 * ((|H j 0 0| + |H j 0 1 + H j 1 0| + |H j 1 1|) * ‖y‖ ^ 2) := by
            gcongr
        _ ≤ 4 * Real.pi ^ 2 * (M * ‖y‖ ^ 2) := by gcongr
        _ = _ := by ring
    have e1 : |B0| ≤ |B0| / δm ^ 3 * ‖y‖ ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hy3 (abs_nonneg _)
    have e2 : 4 * Real.pi ^ 2 * M * ‖y‖ ^ 2 ≤ 4 * Real.pi ^ 2 * M / δm * ‖y‖ ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδm0]
      have : 0 ≤ 4 * Real.pi ^ 2 * M := by positivity
      calc 4 * Real.pi ^ 2 * M * ‖y‖ ^ 2 * δm ≤ 4 * Real.pi ^ 2 * M * ‖y‖ ^ 2 * ‖y‖ := by
            gcongr
        _ = _ := by ring
    calc _ ≤ |(P ∘ torusChart) (kswNodes zeros j + y)| + |4 * Real.pi ^ 2 * quadratic (H j) y| :=
          abs_sub _ _
      _ ≤ _ := by
        have : 0 ≤ Cm * ‖y‖ ^ 3 := by positivity
        nlinarith

/-- Node separation: there is `δ > 0` such that two zeros of `P ∘ torusChart` are `δ`-separated
unless equal. -/
theorem KSWHyp.node_sep (h : KSWHyp P zeros H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i j : Fin (m + 1)) (k l : I2 → ℤ),
      (i, k) ≠ (j, l) →
        δ < ‖kswNodes zeros i + kswLat k - (kswNodes zeros j + kswLat l)‖ := by
  obtain ⟨c, hc, δ, hδ, hb⟩ := h.near_lower
  refine ⟨δ, hδ, fun i j k l hne => ?_⟩
  by_contra hle
  push_neg at hle
  set y : I2 → ℝ := kswNodes zeros i + kswLat k - (kswNodes zeros j + kswLat l) with hy
  have hz : (P ∘ torusChart) (kswNodes zeros j + y) = 0 := by
    rw [h.zero_iff]
    refine ⟨i, k - l, ?_⟩
    have : kswLat (k - l) = kswLat k - kswLat l := by
      funext i; simp [kswLat]
    simp only [hy, this]
    abel
  have := hb j y hle
  rw [hz] at this
  have hy0 : y ≠ 0 := by
    intro h0
    have h1 : kswNodes zeros i + kswLat k = kswNodes zeros j + kswLat l := sub_eq_zero.1 h0
    apply hne
    have hu : ∀ j, torusChart (kswNodes zeros j) = zeros j := fun j =>
      ksw_torusChart_nodeCoord (h.2.2.2 j).1
    have h2 := congrArg torusChart h1
    rw [ksw_torusChart_add_lat, ksw_torusChart_add_lat, hu, hu] at h2
    have hij := h.2.1 h2
    subst hij
    have h3 : kswLat k = kswLat l := add_left_cancel h1
    have : k = l := by
      funext i
      have := congrFun h3 i
      simpa [kswLat] using this
    rw [this]
  have : 0 < ‖y‖ := norm_pos_iff.2 hy0
  nlinarith [mul_pos hc (pow_pos this 2)]

/-- Global lower bound `P ≥ c · min(1, dist)²`, where `dist` is the distance to a nearest zero
(`kswNodes j + kswLat k`). -/
theorem KSWHyp.global_lower (h : KSWHyp P zeros H) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : I2 → ℝ) (j : Fin (m + 1)) (k : I2 → ℤ),
      (∀ (j' : Fin (m + 1)) (k' : I2 → ℤ),
        ‖x - (kswNodes zeros j + kswLat k)‖ ≤ ‖x - (kswNodes zeros j' + kswLat k')‖) →
      c * (min 1 ‖x - (kswNodes zeros j + kswLat k)‖) ^ 2 ≤ (P ∘ torusChart) x := by
  obtain ⟨c1, hc1, δ, hδ, hb⟩ := h.near_lower
  obtain ⟨c2, hc2, ha⟩ := h.away_lower hδ
  refine ⟨min c1 c2, lt_min hc1 hc2, fun x j k hmin => ?_⟩
  set d := ‖x - (kswNodes zeros j + kswLat k)‖ with hd
  by_cases hdδ : d ≤ δ
  · have h1 := hb j (x - (kswNodes zeros j + kswLat k)) hdδ
    have hx : x = (kswNodes zeros j + (x - (kswNodes zeros j + kswLat k))) + kswLat k := by abel
    have h2 : (P ∘ torusChart) x = (P ∘ torusChart) (kswNodes zeros j +
        (x - (kswNodes zeros j + kswLat k))) := by
      conv_lhs => rw [hx]
      exact ksw_chart_periodic P _ k
    rw [h2]
    calc min c1 c2 * (min 1 d) ^ 2 ≤ c1 * d ^ 2 := by
          have : min 1 d ≤ d := min_le_right _ _
          have h0 : 0 ≤ min 1 d := le_min zero_le_one (norm_nonneg _)
          gcongr
          exact min_le_left _ _
      _ ≤ _ := h1
  · push_neg at hdδ
    have := ha x (fun j' k' => hdδ.le.trans (hmin j' k'))
    calc min c1 c2 * (min 1 d) ^ 2 ≤ c2 * 1 := by
          have h0 : 0 ≤ min 1 d := le_min zero_le_one (norm_nonneg _)
          have : (min 1 d) ^ 2 ≤ 1 := by
            have := min_le_left 1 d
            nlinarith
          calc _ ≤ c2 * (min 1 d) ^ 2 := by gcongr; exact min_le_right _ _
            _ ≤ _ := by gcongr
      _ ≤ _ := by linarith

/-- Bridge from the Fréchet derivative to the derivative along a line:
`|(d/ds)^n F(x + s v)| ≤ ‖D^n F(x + s v)‖ ‖v‖^n`. -/
theorem ksw_iteratedDeriv_slice_le {F : (I2 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (x v : I2 → ℝ)
    (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (fun s : ℝ => F (x + s • v)) t| ≤
      ‖iteratedFDeriv ℝ n F (x + t • v)‖ * ‖v‖ ^ n := by
  set L : ℝ →L[ℝ] (I2 → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ v with hL
  have hg : ContDiff ℝ ∞ (fun z : I2 → ℝ => F (z + x)) := hF.comp (contDiff_id.add contDiff_const)
  have hfun : (fun s : ℝ => F (x + s • v)) = (fun z : I2 → ℝ => F (z + x)) ∘ L := by
    funext s; simp [hL, add_comm]
  have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right L
    (hg.of_le (by exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)) (x := t) (i := n) le_rfl
  rw [iteratedFDeriv_comp_add_right'] at h1
  rw [hfun, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hLn : ‖L‖ ≤ ‖v‖ := by
    rw [hL, ContinuousLinearMap.norm_toSpanSingleton]
  have : ∏ _i : Fin n, ‖L‖ ≤ ‖v‖ ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
  have e : (L t + x) = x + t • v := by simp [hL, add_comm]
  show ‖iteratedFDeriv ℝ n F (L t + x)‖ * ∏ _i : Fin n, ‖L‖ ≤ _
  rw [e]
  gcongr

end

end TiltedIsing.KSWDraft
