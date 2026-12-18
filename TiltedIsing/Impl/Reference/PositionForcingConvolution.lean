-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.Geometric
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! # The half-rate finite-prefix budget for three-quarter forcing -/

public section

open Filter Finset
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- After choosing the forcing allowance once, one period threshold
enforces the geometric discrepancy budget through any finite prefix. -/
theorem eventually_halfRate_prefix_of_threeQuarter_forcing
    {G : Type*} (Δ F : ℕ → ℝ → G → ℝ) (η : ℝ) (hη : 0 < η)
    (hStep : ∀ j, ∀ᶠ L : ℝ in atTop, ∀ g, Δ (j+2) L g ≤ decay (3/4) * Δ (j+1) L g + F j L g)
    (hForcing : ∀ j ε, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g, F j L g ≤ ε)
    (J : ℕ) : ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ g j, j ≤ J →
      Δ (j+1) L g ≤ decay (3/4)^j * Δ 1 L g +
        η * decay (1/2)^j / (1 - decay (1/4)) := by
  let σ := decay (3/4)
  let τ := decay (1/2)
  have hσ : 0 < σ := decay_pos _
  have hτ : 0 < τ := decay_pos _
  have hratio : σ/τ = decay (1/4) := by dsimp [σ, τ]; rw [decay_div]; norm_num
  have hστ : σ < τ := (div_lt_one hτ).mp (by rw [hratio]; exact decay_lt_one (by norm_num))
  have hgap : 0 < 1 - decay (1/4) := sub_pos.mpr (decay_lt_one (by norm_num))
  have hEvents : ∀ᶠ L : ℝ in atTop, ∀ j ∈ range J, ∀ g,
      Δ (j+2) L g ≤ σ * Δ (j+1) L g + F j L g ∧ F j L g ≤ η * τ^(j+1) := by
    rw [Filter.eventually_all_finset]
    intro j _
    filter_upwards [hStep j, hForcing j _ (mul_pos hη (pow_pos hτ _))] with L hL hF g
    exact ⟨hL g, hF g⟩
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hEvents
  refine ⟨L₀, fun L hL g j hj => ?_⟩
  have hPartial (n : ℕ) (hn : n ≤ J) :
      Δ (n+1) L g ≤ σ^n * Δ 1 L g + η * ∑ k ∈ range n, σ^(n-1-k)*τ^(k+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hL₀ L hL n (mem_range.mpr hn) g
      refine h.1.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih ((Nat.le_succ n).trans hn)) hσ.le) h.2).trans_eq ?_)
      have hSum : σ * (∑ k ∈ range n, σ^(n-1-k)*τ^(k+1)) =
          ∑ k ∈ range n, σ^(n-k)*τ^(k+1) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [← mul_assoc, ← pow_succ', show n-1-k+1 = n-k by have := mem_range.mp hk; omega]
      rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
        pow_succ', ← hSum]
      ring
  have hSumBound : (∑ k ∈ range j, σ^(j-1-k)*τ^(k+1)) ≤ τ^j / (1 - decay (1/4)) := by
    cases j with
    | zero =>
      simp only [range_zero, sum_empty]
      exact div_nonneg (pow_nonneg hτ.le _) hgap.le
    | succ n =>
      change (∑ k ∈ range (n+1), σ^(n+1-1-k)*τ^(k+1)) ≤ τ^(n+1) / (1 - decay (1/4))
      simp only [Nat.add_sub_cancel]
      have hConv := geometric_convolution_le hτ hσ.le hστ n
      rw [hratio] at hConv
      calc
        _ = τ * ∑ k ∈ range (n+1), σ^(n-k)*τ^k := by
          rw [mul_sum]
          apply sum_congr rfl
          intro k _
          rw [pow_succ']
          ring
        _ ≤ τ * (τ^n / (1 - decay (1/4))) := mul_le_mul_of_nonneg_left hConv hτ.le
        _ = _ := by rw [pow_succ']; ring
  exact (hPartial j hj).trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hSumBound hη.le).trans_eq (by ring)))

/-- A single positive error allowance works at all receiving depths.
The finite-prefix threshold handles the recurrence and the depth-one
comparison on the same set of activities. -/
theorem eventually_comparison_le_of_threeQuarter_forcing
    {G : Type*} (Δ F : ℕ → ℝ → G → ℝ≥0∞)
    (hUniform : ∀ j ε, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g, Δ j L g ≤ ε)
    (hForcing : ∀ j ε, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g, F j L g ≤ ε)
    (hStep : ∀ j, ∀ᶠ L : ℝ in atTop, ∀ g,
      Δ (j+1) L g ≤ ENNReal.ofReal (decay (3/4)) * Δ j L g + F j L g)
    (a : ℝ) (ha : 0 < a) :
    ∀ J, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ g j, j ≤ J → Δ j L g ≤ ENNReal.ofReal a := by
  let d j (L : ℝ) g := (Δ j L g).toReal
  let f j (L : ℝ) g := (F (j+1) L g).toReal
  let gap := 1 - decay (1/4)
  have hgap : 0 < gap := sub_pos.mpr (decay_lt_one (by norm_num))
  let η := a*gap/2
  have hη : 0 < η := by dsimp [η]; positivity
  have hStep' (j : ℕ) : ∀ᶠ L in atTop, ∀ g,
      d (j+2) L g ≤ decay (3/4) * d (j+1) L g + f j L g := by
    filter_upwards [hStep (j+1), hUniform (j+1) 1 (by norm_num), hForcing (j+1) 1 (by norm_num)]
      with L hL hΔ hF g
    have hFin Δ' (h : Δ' ≤ (1 : ℝ≥0∞)) : Δ' ≠ ⊤ := (h.trans_lt ENNReal.one_lt_top).ne
    have hTop : ENNReal.ofReal (decay (3/4)) * Δ (j+1) L g + F (j+1) L g < ⊤ := ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFin _ (hΔ g)).lt_top, (hFin _ (hF g)).lt_top⟩
    have h := ENNReal.toReal_mono hTop.ne (hL g)
    rw [ENNReal.toReal_add (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFin _ (hΔ g)).lt_top).ne
      (hFin _ (hF g)), ENNReal.toReal_mul, ENNReal.toReal_ofReal (decay_pos _).le] at h
    exact h
  have hForcing' j ε (hε : 0 < ε) : ∀ᶠ L in atTop, ∀ g, f j L g ≤ ε := by
    filter_upwards [hForcing (j+1) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)] with L hL g
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hL g)).trans_eq (ENNReal.toReal_ofReal hε.le)
  intro J
  obtain ⟨L₁, hL₁⟩ := eventually_halfRate_prefix_of_threeQuarter_forcing d f η hη hStep' hForcing' J
  have hFin : ∀ᶠ L : ℝ in atTop, ∀ j ∈ range (J+1), ∀ g, Δ j L g ≤ 1 := by
    rw [Filter.eventually_all_finset]
    exact fun j _ => hUniform j 1 (by norm_num)
  have hBase := hUniform 0 _ (ENNReal.ofReal_pos.mpr ha)
  have hFirst := hUniform 1 _ (ENNReal.ofReal_pos.mpr (half_pos ha))
  obtain ⟨L₂,hL₂⟩ := eventually_atTop.mp (hFin.and (hBase.and hFirst))
  refine ⟨max L₁ L₂, fun L hL g j hj => ?_⟩
  have hProps := hL₂ L ((le_max_right ..).trans hL)
  cases j with
  | zero => exact hProps.2.1 g
  | succ j =>
    have hFirst' : d 1 L g ≤ a/2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hProps.2.2 g)).trans_eq (ENNReal.toReal_ofReal (half_pos ha).le)
    have hσ : decay (3/4)^j ≤ 1 := pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le
    have hτ : decay (1/2)^j ≤ 1 := pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le
    have h := hL₁ L ((le_max_left ..).trans hL) g j ((Nat.le_succ j).trans hj)
    have hd : d (j+1) L g ≤ a := h.trans (by
      change decay (3/4)^j * d 1 L g + η * decay (1/2)^j / gap ≤ a
      have hProd := mul_le_mul hσ hFirst' ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      have hRest := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hη.le) hgap.le
      have heq : η * 1 / gap = a/2 := by dsimp [η]; field_simp
      linarith)
    have hTop := ((hProps.1 (j+1) (mem_range.mpr (Nat.lt_succ_of_le hj)) g).trans_lt
      ENNReal.one_lt_top).ne
    rw [← ENNReal.ofReal_toReal hTop]
    exact ENNReal.ofReal_le_ofReal hd

/-- The geometric comparison transfers a plane activity bound to the
same signed torus families. The allowance is chosen before the depth. -/
theorem eventually_torus_mass_le_of_threeQuarter_comparison
    {G : Type*} {I : ℕ → Type*}
    (f : ∀ j, I j → ℕ) (hSlots : ∀ j l, Nonempty (Fin (f j l) ⊕ Fin 0))
    (dirs : ∀ j l, Fin (f j l) → List (Fin 2)) (T : ℝ → ℝ) (κ ρ : ℝ) (hκ : 0 ≤ κ)
    (r : ℕ → ℝ)
    (U : ∀ j, ℝ → G → ∀ l, MeasureTheory.VectorMeasure ((Fin (f j l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (Y : ∀ j, G → ∀ l, MeasureTheory.VectorMeasure ((Fin (f j l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞) (hB : ∀ g j, nativeJetPlaneFamilyMass (f j) κ ρ (r j) (r j) (dirs j) (Y j g) ≤ B)
    (F : ℕ → ℝ → G → ℝ≥0∞) :
    let Δ j L g := nativeJetFamilyMassAt (f j) (T L) κ ρ (r j) (r j) (dirs j) (U j L g - Y j g)
    (∀ j ε, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g, Δ j L g ≤ ε) →
    (∀ j ε, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g, F j L g ≤ ε) →
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ g, Δ (j+1) L g ≤ ENNReal.ofReal (decay (3/4)) * Δ j L g + F j L g) →
    ∀ a : ℝ, 0 < a → ∀ J, ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ g j, j ≤ J →
      nativeJetFamilyMassAt (f j) (T L) κ ρ (r j) (r j) (dirs j) (U j L g) ≤ B + ENNReal.ofReal a := by
  intro Δ hUniform hForce hStep a ha J
  obtain ⟨L₀, hL₀⟩ := eventually_comparison_le_of_threeQuarter_forcing Δ F hUniform hForce hStep a ha J
  refine ⟨L₀, fun L hL g j hj => ?_⟩
  have hErr := hL₀ L hL g j hj
  have hP := (nativeJetFamilyMassAt_le_plane (f j) (hSlots j) (T L) κ ρ (r j) (r j)
    hκ (dirs j) (Y j g)).trans (hB g j)
  unfold nativeJetFamilyMassAt at hP ⊢
  split
  · rename_i hp
    let : Fact (0 < r j*T L) := ⟨hp⟩
    simp only [Δ, nativeJetFamilyMassAt, dite_eq_left hp] at hErr
    rw [dite_eq_left hp] at hP
    have hTri := nativeJetFamilyMass_sub_le (f j) (T L) κ ρ (r j) (r j) (dirs j) (U j L g) (Y j g) 0
    simp only [Pi.zero_apply, sub_zero] at hTri
    exact hTri.trans ((add_le_add hErr hP).trans_eq (add_comm _ _))
  · exact bot_le

end TiltedIsing.Impl.Reference.Packet7R1
