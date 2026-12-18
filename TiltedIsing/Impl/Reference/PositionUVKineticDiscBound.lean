-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.GMT20UVKineticSeries
import all TiltedIsing.Impl.Reference.C3WardOrdinaryUniformCutoff
import all TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import all TiltedIsing.Impl.Reference.C3WardEven
import all TiltedIsing.Impl.Reference.C3QuarticRestartHolomorphy
import Mathlib.Tactic

/-! # The finite-volume UV kinetic bound on a common disc -/

public section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- The actual finite-period UV kinetic probes are bounded on one
complex disc. The period threshold may depend on the selected chart. -/
theorem selectedNativeUV_kineticTest_bounded_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
        ‖nativeKineticTestTwo c L (gmt20NativePotential Q packet7C3UVProfile c
          packet7Gaussian g 0 L)‖ ≤ M := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Icc l (1/2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨γ, hγ, C, hC, H⟩ := ordinaryDisplacementLimit_on_compact K isCompact_Icc hpos
  obtain ⟨ε, hε, HRestart⟩ := ordinaryUVRestart_gradTwo_hasSum_on_compact K isCompact_Icc hpos
  dsimp only at H
  choose U Y hCut _ hMass using H
  let d := min (γ/2) ε * s.val^2
  refine ⟨d, mul_pos (lt_min (half_pos hγ) hε) (pow_pos s.property _), ?_⟩
  intro i D c Q
  obtain ⟨hc, k, hk, top, hTop⟩ := packet7C3_selectedTopCarrier D
  have hWidth : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let w : K := ⟨c/2, hWidth⟩
  let A := (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * C
  let B (r : ℕ) := Q.sqrtDisc * A * (1/2 : ℝ)^(r+1)
  have hB : Summable B :=
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))).mul_left _)
  refine ⟨∑' r, B r, tsum_nonneg (fun r => by
    dsimp [B, A]; positivity [Q.sqrtDisc_pos]), ?_⟩
  let corners : Finset (ℤ × ℤ) := {(0,0),(0,-1),(-1,0),(-1,-1)}
  have hMode : ∀ᶠ L : ℝ in atTop, ∀ n ∈ corners, n ∈ irModes c L :=
    (corners.eventually_all).mpr fun n _ => wardKinetic_mode_eventually c (by linarith) n
  filter_upwards [hMode, eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1/(c/2))]
    with L hML hL hLarge
  intro g hg
  have hSide : 1 ≤ c/2*L := ((div_le_iff₀ hc).mp hLarge).trans_eq (mul_comm _ _)
  let t : {T : ℝ // 1 ≤ T} := ⟨c/2*L, hSide⟩
  let : Fact (0 < c/2*L) := ⟨mul_pos hc hL⟩
  have hg' : ‖g / (Q.discriminant : ℂ)‖ < min (γ/2) ε :=
    (norm_selected_div_discriminant_le P i g).trans_lt
      ((div_lt_iff₀ (pow_pos s.property 2)).2 (mem_ball_zero_iff.mp hg))
  have hp : ‖g / (Q.discriminant : ℂ)‖ / γ ≤ 1/2 :=
    (div_le_iff₀ hγ).2 (hg'.le.trans ((min_le_left _ _).trans_eq (by ring)))
  let Dxy (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (true, true) ∧ β 1 = (true, false)) ∨ (β 0 = (true, false) ∧ β 1 = (true, true))
  classical
  let f (r : ℕ) := ∑ β : Fin 2 → Bool × Bool, if keep β then
    twoPointFourierMeshTwo t.val ((U β w t (r+1)).map Dxy) else 0
  have hf (r : ℕ) : ‖f r‖ ≤ A/γ^(r+1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _β : Fin 2 → Bool × Bool, C/γ^(r+1) := Finset.sum_le_sum fun β _ => by
        split_ifs
        · obtain ⟨_inst, hβ⟩ := ((hMass β w (r+1) (by omega)).1 t)
          obtain ⟨hi, hb⟩ := wardKinetic_weight_bound ((U β w t (r+1)).map Dxy) (by positivity) hβ
          exact (norm_mesh_le _ hi (zero_lt_one.trans_le t.property)).trans hb
        · simp only [norm_zero]; positivity
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A, mul_div_assoc]
  have hsum := HRestart D hWidth L hL hc hSide k hk top (hTop L hL) hML
    (fun β r => U β w t (r+1)) (fun β r => ((hMass β w (r+1) (by omega)).1 t).1)
    (fun β r => hCut β w t top (r+1)) g (hg'.trans_le (min_le_right _ _))
  rw [nativeKineticTestTwo_eq_grad]
  change ‖((finiteLocalValues (packet7InitialRadius D) L
    (gmt20NativeUVRestart (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
      packet7Gaussian g L)).grad 1).2‖ ≤ _
  rw [← hsum.tsum_eq]
  apply tsum_of_norm_bounded hB.hasSum
  intro r
  change ‖((g / (Q.discriminant : ℂ))^(r+1) * (Q.sqrtDisc : ℂ)) * f r‖ ≤ B r
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg Q.sqrtDisc_pos.le]
  calc
    _ ≤ (‖g / (Q.discriminant : ℂ)‖^(r+1) * Q.sqrtDisc) * (A/γ^(r+1)) :=
      mul_le_mul_of_nonneg_left (hf r) (by positivity [Q.sqrtDisc_pos])
    _ = (Q.sqrtDisc * A) * (‖g / (Q.discriminant : ℂ)‖ / γ)^(r+1) := by rw [div_pow]; ring
    _ ≤ B r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _)
      (by dsimp [A]; positivity [Q.sqrtDisc_pos])

/-- All finite exterior reads of the UV restart are holomorphic on one
disc chosen before the selected chart, period and read. -/
theorem selectedNativeUV_readout_analyticOnNhd_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        AnalyticOnNhd ℂ (fun g => read (gmt20NativePotential (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g 0 L)) (ball 0 d) := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Icc l (1/2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨γ, hγ, hRestart⟩ :=
    nativeOrdinaryUVRestart_coord_tendsto_and_hasSum_on_compact K isCompact_Icc hpos
  obtain ⟨δ, hδ, L₀, hUV⟩ := selectedNativeUV_vacuum_eventually_ne_zero P
  let r := min (γ * s.val^2) δ
  have hr : 0 < r := lt_min (mul_pos hγ (pow_pos s.property _)) hδ
  refine ⟨r/2, half_pos hr, ?_⟩
  intro i D c
  let Q := packet7C3Parameters D
  let V (g : ℂ) (L : ℝ) := gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L
  have hWidth : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hc := hpos hWidth
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop L₀,
    eventually_ge_atTop (1/(c/2))] with L hL hLarge hSide
  intro read
  have hSide' : 1 ≤ c/2*L := ((div_le_iff₀ hc).mp hSide).trans_eq (mul_comm _ _)
  have hCoupling (g : ℂ) (hg : g ∈ ball (0 : ℂ) r) :
      ‖g / (Q.discriminant : ℂ)‖ < γ :=
    (norm_selected_div_discriminant_le P i g).trans_lt ((div_lt_iff₀ (pow_pos s.property 2)).2
      ((mem_ball_zero_iff.mp hg).trans_le (min_le_left _ _)))
  have hCoord (u : Finset (Fin (4*irDim c L))) :
      AnalyticOnNhd ℂ (fun g => (basis _).coord u (V g L)) (ball 0 (r/2)) := by
    by_cases hu : 2 ≤ u.card
    · let g₀ : ℂ := (r/2 : ℝ)
      have hg₀ : g₀ ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr
        ((Complex.norm_real _).trans (Real.norm_of_nonneg (half_pos hr).le) |>.trans_lt (half_lt_self hr))
      have hne : g₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
      obtain ⟨B, hB, _⟩ := (hRestart D hWidth L hL hSide' g₀ (hCoupling g₀ hg₀) u).2 hu
      refine restartHolomorphy_of_hasSum hr (d := g₀) B _ ?_
      intro g hg
      obtain ⟨A, hA, hsum⟩ := (hRestart D hWidth L hL hSide' g (hCoupling g hg) u).2 hu
      refine hsum.congr_fun fun n => ?_
      symm
      apply tendsto_nhds_unique (hA n)
      apply ((hB n).const_mul ((g/g₀)^(n+1))).congr
      intro N
      rw [← wardOrdinaryOrder_eq_emptyWord, ← wardOrdinaryOrder_eq_emptyWord,
        ← wardOrdinaryOrder_mul, div_mul_cancel₀ _ hne]
    · refine (analyticOnNhd_const (v := (0 : ℂ))).congr isOpen_ball ?_
      intro g hg
      have hg' := ball_subset_ball (half_le_self hr.le) hg
      have hLim := (hRestart D hWidth L hL hSide' g (hCoupling g hg') u).1
      refine (tendsto_nhds_unique hLim (tendsto_const_nhds.congr' ?_)).symm
      by_cases hEmpty : u = ∅
      · have hG : ‖g‖ ≤ δ := (mem_ball_zero_iff.mp hg').le.trans (min_le_right _ _)
        exact (hUV i g hG L hLarge).mono fun N hN => by
          rw [hEmpty]
          exact (scalarPart_logNormalized hN).symm
      · have hOdd : Odd u.card := ⟨0, by
          have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
          omega⟩
        exact Eventually.of_forall fun N =>
          (wardSign_even_coord (wardSign_log _
            (wardSign_uvWeight D g L N 1 1 (fun _ => 0) (fun _ => 0)).1) u (Nat.not_even_iff_odd.mpr hOdd)).symm
  have ha : AnalyticOnNhd ℂ (fun g => ∑ u : Finset (Fin (4*irDim c L)),
      (basis _).coord u (V g L) * read (basis _ u)) (ball 0 (r/2)) :=
    Finset.univ.analyticOnNhd_fun_sum fun u _ => (hCoord u).mul analyticOnNhd_const
  refine ha.congr isOpen_ball fun g _ => ?_
  symm
  change read (V g L) = _
  calc
    _ = read (∑ u, (basis (irDim c L)).repr (V g L) u • basis _ u) :=
      congrArg read ((basis (irDim c L)).sum_repr (V g L)).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

end TiltedIsing.Impl.Reference.Packet7R1
