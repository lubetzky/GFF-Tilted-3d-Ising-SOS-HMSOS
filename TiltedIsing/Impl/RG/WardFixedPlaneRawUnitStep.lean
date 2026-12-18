-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawResidual
public import TiltedIsing.Impl.RG.WardFixedPlaneRawSmallPeriod

/-! # The native unit recursion and its wrapped tail -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

private theorem smallFugacity_of_residual {ε : ℝ} (he : 0 < ε)
    (hsmall : √10800 * ε ≤ 1/128) : √1000 * ε ≤ 1/64 :=
  (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by norm_num)) he.le).trans
    (hsmall.trans (by norm_num))

set_option backward.isDefEq.respectTransparency false in
/-- The same unit-step recursion holds at every physical period with
rescaled side at least one. Its constants precede width and cutoff. -/
theorem unitStep_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : √10800 * ε ≤ 1/128) :
    ∃ δ > 0, ∃ R₀ > 0, ∃ C > 0, ∃ c > 0,
    ∀ κ R : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ R → R ≤ R₀ →
    ∀ (a : ℝ) (hak : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ a*L →
    ∀ (n h : ℕ), h < n →
      let T := a*L
      let ht := mul_pos (ha hak) hL
      letI : Fact (0 < T) := ⟨ht⟩
      D T a ht (ha hak) κ ε R unitTop n h ≤ 9 * D T a ht (ha hak) κ ε R unitTop n (h+1) +
        ENNReal.ofReal (C*Real.exp (-c*√L)) := by
  have hs := smallFugacity_of_residual he hsmall
  obtain ⟨δ₁, hδ₁, R₁, hR₁, H₁⟩ := unitStep_le_of_sameInputShell K hK ha ε he hs
  obtain ⟨δ₂, hδ₂, R₂, hR₂, N, hN, H₂⟩ := unitStep_le_smallPhysicalPeriod_on_compact K hK ha ε he hs
  obtain ⟨δ₃, hδ₃, R₃, hR₃, C, hC, c, hc, H₃⟩ := unitResidual_le_on_compact K hK ha ε he hsmall
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    min R₁ (min R₂ R₃), lt_min hR₁ (lt_min hR₂ hR₃), C+2*N*Real.exp c, by positivity, c, hc, ?_⟩
  intro κ R hκ hκ' hR hR' a hak L hL hside n h hn T ht
  letI : Fact (0 < T) := ⟨ht⟩
  by_cases hL₁ : 1 ≤ L
  · have h := H₁ κ R hκ (hκ'.trans (min_le_left _ _)) hR (hR'.trans (min_le_left _ _))
      a hak L hL hL₁ hside n h hn (ENNReal.ofReal (C*Real.exp (-c*√L)))
      (H₃ κ R hκ (hκ'.trans ((min_le_right _ _).trans (min_le_right _ _)))
        hR (hR'.trans ((min_le_right _ _).trans (min_le_right _ _))) a hak L hL hside n h hn)
    refine h.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_nonneg _)
  · have h := H₂ c hc κ R hκ (hκ'.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hR (hR'.trans ((min_le_right _ _).trans (min_le_left _ _))) a hak L hL
      (le_of_not_ge hL₁) hside n h hn
    refine h.trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- The unit recursion supplies the eventual wrapped tail for all
dilations, with the radius ceiling chosen before the chart. -/
theorem wrappedTail_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (Rmax : ℝ) (hRmax : 0 < Rmax) :
    ∃ δ > 0, ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ ρ →
    ∃ R' > 0, R' ≤ Rmax ∧ ∃ J > 0, ∃ w > 0,
    ∀ (a : ℝ) (ha : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ a*L →
    ∀ t : NativeUVC3TopDilation,
      let T := a*L
      let ht := mul_pos (hp ha) hL
      letI : Fact (0 < T) := ⟨ht⟩
      let X n := diff (tor T a ht (hp ha) t 0 n) (wrap T (pl a t 0 n))
      let V n f := if hf : 2 ≤ f then
        ∑' r : ℕ, ENNReal.ofReal (R'^(r+1)) *
          ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(X n f hf β r).variation
        else 0
      ∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * V n f) ≤
        ENNReal.ofReal (J*Real.exp (-w*√L)) := by
  let ε : ℝ := 1 / (256*√10800)
  have hS : 0 < √(10800 : ℝ) := by positivity
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : √10800 * ε ≤ 1/128 := by
    unfold ε
    have hEq : √(10800 : ℝ) * (1 / (256*√10800)) = 1/256 := by field_simp
    rw [hEq]
    norm_num
  obtain ⟨δ₁, hδ₁, R₁, hR₁, C, hC, c, hc, H₁⟩ := unitStep_le_on_compact K hK hp ε he hsmall
  obtain ⟨δ₂, hδ₂, R₂, hR₂, H₂⟩ := wrappedTail_of_step K hK hp ε he (smallFugacity_of_residual he hsmall)
  let R := min Rmax (min R₁ R₂)
  have hR : 0 < R := lt_min hRmax (lt_min hR₁ hR₂)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro κ ρ hκ hκ' hρ
  obtain ⟨p, hp₀, hpR, J, hJ, w, hw, H⟩ := H₂ κ R C c hκ (hκ'.trans (min_le_right _ _))
    hR ((min_le_right _ _).trans (min_le_right _ _)) hC.le hc ρ hρ
  refine ⟨p, hp₀, hpR.trans (min_le_left _ _), J, hJ, w, hw, ?_⟩
  intro a ha L hL hside t
  exact H a ha L hL hside (H₁ κ R hκ (hκ'.trans (min_le_left _ _)) hR.le
    ((min_le_right _ _).trans (min_le_left _ _)) a ha L hL hside) t

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
