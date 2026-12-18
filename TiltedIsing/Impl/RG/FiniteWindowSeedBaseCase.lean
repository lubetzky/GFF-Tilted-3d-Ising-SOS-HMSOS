-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedKinetic
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticReadout
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.GMT20UVKineticPlanarSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Base case of the auxiliary-period history: the scale-zero slope and its guard

At scale zero the one local value read by `zAt` is `(finiteLocalValues c B (ordinary w g 0 B)).grad 1 .2`.
Under the displacement-mass budget of `finiteWindow_liftQuadraticMoment_tail_on_compact`
(`SelectedFiniteWindowQuadraticCompactMoment.lean`) it converges as `B → ∞`
(the argument of `finiteWindowSeed_zAt_zero_eq_of_pairSums_and_displacementMass`,
`SelectedFiniteWindowSeedKinetic.lean`, exposing the limit), and for small coupling its
limit has modulus below one (comparison with the native ratio,
`finiteWindow_zAt_zero_iteratedRatio_on_compact` and
`nativeOrdinaryUVRestart_kinetic_on_compact`). -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

/-- The scale-zero slope of the auxiliary-period seed converges as `B → ∞` on a common
second-moment budget of the lifted quadratic orders. -/
theorem finiteWindowSeed_gradTwo_tendsto_of_displacementMass
    (w : Window) (g : ℝ) (M : ℕ → ℝ)
    (hM : ∀ r, 0 ≤ M r) (hSum : Summable (fun r => ‖(g : ℂ)‖^r * M r))
    (hfinite : ∀ r (β : Fin 2 → Bool × Bool),
      IsFiniteMeasure (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.variation)
    (hmass : ∀ r (β : Fin 2 → Bool × Bool),
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
        (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r)) :
    ∃ x : ℂ, Tendsto (fun B : ℝ => ((finiteLocalValues (packet7InitialRadius w.D) B
      (ordinary w g 0 B)).grad 1).2) atTop (𝓝 x) := by
  classical
  let c := packet7InitialRadius w.D
  let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
  let μ (r : ℕ) (β : Fin 2 → Bool × Bool) :=
    (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map d
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  let J (r : ℕ) := (g : ℂ)^r * ∑ β, if keep β then twoPointFourierFirstMomentTwo (μ r β) else 0
  let F (B : ℝ) (r : ℕ) :=
    (g : ℂ)^r * ∑ β, if keep β then twoPointFourierMeshTwo B (μ r β) else 0
  have hfin (r : ℕ) (β : Fin 2 → Bool × Bool) : IsFiniteMeasure (μ r β).variation := by
    have h := hmass r β
    exact ⟨(show (μ r β).variation Set.univ ≤ _ from by
      rw [← lintegral_one]
      exact (lintegral_mono fun _ => le_self_add).trans h).trans_lt ENNReal.ofReal_lt_top⟩
  have hW (r : ℕ) (β : Fin 2 → Bool × Bool) :=
    wardKinetic_weight_bound (μ r β) (hM r) (hmass r β)
  have hLimit (r : ℕ) : Tendsto (fun B => F B r) atTop (𝓝 (J r)) := by
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro β _
    by_cases h : keep β
    · simp only [if_pos h]
      letI := hfin r β
      exact twoPointFourierMeshTwo_tendsto_firstMoment (μ r β)
        (wardKinetic_second_moment (μ r β) (hM r) (hmass r β)).1
    · simp only [if_neg h]
      exact tendsto_const_nhds
  have hDom : ∀ᶠ B : ℝ in atTop, ∀ r, ‖F B r‖ ≤
      (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * (‖(g : ℂ)‖^r * M r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB r
    rw [show F B r = (g : ℂ)^r * _ from rfl, norm_mul, norm_pow]
    have hβ (β : Fin 2 → Bool × Bool) :
        ‖if keep β then twoPointFourierMeshTwo B (μ r β) else 0‖ ≤ M r := by
      split_ifs
      · letI := hfin r β
        exact (norm_mesh_le (μ r β) (hW r β).1 hB).trans (hW r β).2
      · simpa only [norm_zero] using hM r
    have hs : ‖∑ β, if keep β then twoPointFourierMeshTwo B (μ r β) else 0‖ ≤
        (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * M r := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun β _ => hβ β).trans_eq ?_)
      simp [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have hSeries := tendsto_tsum_of_dominated_convergence
    (hSum.mul_left (Fintype.card (Fin 2 → Bool × Bool) : ℝ)) hLimit hDom
  let N : Finset (ℤ × ℤ) := {(0, 0), (0, -1), (-1, 0), (-1, -1)}
  have hModes : ∀ᶠ B : ℝ in atTop, ∀ n ∈ N, n ∈ irModes c B :=
    (N.eventually_all).mpr fun n _ =>
      wardKinetic_mode_eventually c (by
        dsimp only [c]; linarith [TiltedIsing.Impl.Reference.Packet7R1.packet7InitialRadius_half_pos w.D]) n
  refine ⟨-∑' r, J r, hSeries.neg.congr' ?_⟩
  filter_upwards [hModes, eventually_gt_atTop (0 : ℝ)] with B hmode hB
  exact (finiteWindowSeed_gradTwo_eq_sum_liftedMesh_of_pairSums w g hB hmode hfinite
    (fun n hn => finiteWindowSeed_pairSummable_of_displacementMass w g M hM hSum hfinite hmass
      hB n hn)).symm

/-- Base case `j = 0` of the auxiliary-period history, for the slope read by `zAt`.
The coupling radius `ε` depends on `D` only. For every `g` with `|g| < ε`, eventually in the
physical period `L` (a threshold depending on `g`), for every `h : 0 < L`, eventually in the
ultraviolet cutoff `N` (a threshold depending on `g` and `L`): the slope
`(finiteLocalValues c B (ordinary ⟨D,L,h,N⟩ g 0 B)).grad 1 .2` converges as `B → ∞`, and
`zAt ⟨D,L,h,N⟩ g 0` has modulus below one. -/
theorem packet9_ordinaryZero_gradTwo_converges_and_zAt_lt_one (D : AdaptedInfraredCutoffData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℝ, |g| < ε →
      ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ N : ℕ in atTop,
        (∃ x : ℂ, Tendsto (fun B : ℝ => ((finiteLocalValues (packet7InitialRadius D) B
          (ordinary ⟨D, L, h, N⟩ g 0 B)).grad 1).2) atTop (𝓝 x)) ∧
        ‖zAt ⟨D, L, h, N⟩ g 0‖ < 1 := by
  classical
  let K : Set ℝ := {packet7InitialRadius D / 2}
  have hK : IsCompact K := isCompact_singleton
  have hpos : K ⊆ Ioi 0 := by
    intro x hx
    rw [mem_singleton_iff] at hx
    rw [hx]
    exact packet7InitialRadius_half_pos D
  have hmem : packet7InitialRadius D / 2 ∈ K := mem_singleton _
  obtain ⟨γ₁, hγ₁, H₁⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  obtain ⟨γ₂, hγ₂, H₂⟩ := finiteWindow_liftQuadraticMoment_tail_on_compact K hK hpos
  obtain ⟨d, C, hd, hC, H₃⟩ := nativeOrdinaryUVRestart_kinetic_on_compact K hK hpos
  have hb : 0 < (packet7C3Parameters D).discriminant := (packet7C3Parameters D).discriminant_pos
  obtain ⟨M, hM, hSumM, hBud⟩ := H₂ D hmem
  obtain ⟨J, _, hJ⟩ := H₃ D hmem
  refine ⟨min γ₁ (min γ₂ d) * (packet7C3Parameters D).discriminant, by positivity, ?_⟩
  intro g hg
  have hgd : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < min γ₁ (min γ₂ d) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hb.le, div_lt_iff₀ hb]
    exact hg
  have hg₁ := hgd.trans_le (min_le_left _ _)
  have hg₂ := hgd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃ := hgd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnat : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ 1 / 2 := (hJ (g : ℂ) hg₃).2.2
  have hz := H₁ D hmem g hg₁ (1 / 4) (by norm_num)
  filter_upwards [hz, hBud, eventually_ge_atTop (1 : ℝ)] with L hzL hBudL hL1
  intro hL
  filter_upwards [hzL hL, hBudL hL] with N hzN hBudN
  refine ⟨?_, ?_⟩
  · exact finiteWindowSeed_gradTwo_tendsto_of_displacementMass ⟨D, L, hL, N⟩ g M hM
      (hSumM g hg₂)
      (fun r β => quadraticLift_finite ⟨D, L, hL, N⟩ r hL1 β)
      (fun r β => hBudN r β (.inl 0))
  · calc ‖zAt ⟨D, L, hL, N⟩ g 0‖
        = ‖(zAt ⟨D, L, hL, N⟩ g 0 - nativeStepRatio D (g : ℂ) 0) + nativeStepRatio D (g : ℂ) 0‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖zAt ⟨D, L, hL, N⟩ g 0 - nativeStepRatio D (g : ℂ) 0‖ + ‖nativeStepRatio D (g : ℂ) 0‖ :=
          norm_add_le _ _
      _ < 1 / 4 + 1 / 2 := add_lt_add_of_lt_of_le hzN hnat
      _ < 1 := by norm_num

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
