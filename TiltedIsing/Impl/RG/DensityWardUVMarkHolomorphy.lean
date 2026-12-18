-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSelectedTerminalFromUVHolomorphy
public import TiltedIsing.Impl.Reference.SelectedAllDepthComparison
import TiltedIsing.Impl.Reference.PositionUVKineticDiscBound
import TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients
import all TiltedIsing.Impl.Reference.C3WardNormalizedCutoff
import all TiltedIsing.Impl.Reference.C3WardEven
import all TiltedIsing.Impl.Reference.C3QuarticRestartHolomorphy
import TiltedIsing.Impl.Reference.C3WardPositiveCutoff
import TiltedIsing.Impl.Reference.C3QuarticUniformUVGuard
import TiltedIsing.Impl.Reference.NativeUVCalibrationHolomorphy
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import Mathlib.Tactic

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem wardOrder_rescale {q : ℕ} (hq : 0 < q) (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (hSide : 1 ≤ packet7InitialRadius D / 2 * L)
    (ω : Fin q → ℤˣ) (J : Fin q → (ℝ × ℝ) → ℂ) (hJ : ∀ i, HasCompactSupport (J i))
    (g z : ℂ) (hz : z ≠ 0) (hCal : ∀ i, packet7C3WardInitialDensity D z (ω i) ≠ 0)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (n : ℕ) :
    let a i := packet7C3WardPeriodizedFourier D L (J i)
    ∀ᶠ N : ℤ in atTop,
      packet7C3WardUVOrder D g L N n ω a u =
        ((g/z)^n * ∏ i, packet7C3WardInitialDensity D z (ω i) /
          packet7C3WardInitialDensity D g (ω i)) * packet7C3WardUVOrder D z L N n ω a u := by
  intro a
  obtain ⟨_, k, _, _, hRead⟩ := packet7C3WardUVOrder_periodized_eq_restoredPairings D L hL J hJ
  letI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨mul_pos hs hL⟩
  letI : Nonempty (Fin (n+q)) := ⟨⟨0, by omega⟩⟩
  let j : Fin u.card ⊕ Fin q := .inr ⟨0, hq⟩
  filter_upwards [eventually_ge_atTop (k+2)] with N hN
  let M := (N-k-1).toNat
  have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by omega)
  have hM' : 1 ≤ M := by omega
  have hNM : (M : ℤ)+k+1 = N := by omega
  rw [← hNM, hRead hSide g ω n M hM' u j, hRead hSide z ω n M hM' u j]
  dsimp only
  have hPow (d : ℂ) : (g / d)^n = (g / z)^n * (z / d)^n := by
    rw [← mul_pow, ← mul_div_assoc, div_mul_cancel₀ _ hz]
  let s := packet7InitialRadius D / 2
  let d : ℂ := (packet7C3Parameters D).sqrtDisc
  have hProd : (∏ i, (s : ℂ) * (L : ℂ)^2 /
        (d * ((s*L : ℝ) : ℂ)^2 * packet7C3WardInitialDensity D g (ω i))) =
      (∏ i, packet7C3WardInitialDensity D z (ω i) / packet7C3WardInitialDensity D g (ω i)) *
        ∏ i, (s : ℂ) * (L : ℂ)^2 /
          (d * ((s*L : ℝ) : ℂ)^2 * packet7C3WardInitialDensity D z (ω i)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [div_mul_div_comm]
    rw [show packet7C3WardInitialDensity D g (ω i) *
        (d * ((s*L : ℝ) : ℂ)^2 * packet7C3WardInitialDensity D z (ω i)) =
        packet7C3WardInitialDensity D z (ω i) *
          (d * ((s*L : ℝ) : ℂ)^2 * packet7C3WardInitialDensity D g (ω i)) by ring,
      mul_div_mul_left _ _ (hCal i)]
  rw [hPow, hProd]
  ring

private theorem wardOrder_sum_analytic {q : ℕ} (hq : 0 < q) (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (hSide : 1 ≤ packet7InitialRadius D / 2 * L)
    (ω : Fin q → ℤˣ) (J : Fin q → (ℝ × ℝ) → ℂ) (hJ : ∀ i, HasCompactSupport (J i))
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) {R : ℝ} (hR : 0 < R)
    (hCal : ∀ i, AnalyticOnNhd ℂ (fun g => packet7C3WardInitialDensity D g (ω i)) (ball 0 R) ∧
      ∀ g ∈ ball (0 : ℂ) R, packet7C3WardInitialDensity D g (ω i) ≠ 0)
    (F : ℂ → ℂ)
    (hS : ∀ g ∈ ball (0 : ℂ) R,
      let a i := packet7C3WardPeriodizedFourier D L (J i)
      let C N n := packet7C3WardUVOrder D g L N n ω a u
      ∃ b : ℕ → ℂ, HasSum b (F g) ∧ ∀ n, Tendsto (fun N : ℤ => C N n) atTop (𝓝 (b n))) :
    AnalyticOnNhd ℂ F (ball 0 (R/2)) := by
  let z : ℂ := (R/2 : ℝ)
  have hzN : ‖z‖ = R/2 := Complex.norm_of_nonneg (half_pos hR).le
  have hz : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hzN.trans_lt (half_lt_self hR))
  have hz₀ : z ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hR).ne'
  obtain ⟨b, hb, hLimit⟩ := hS z hz
  let f (n : ℕ) (g : ℂ) := (g/z)^n * b n
  let K (g : ℂ) := ∏ i, packet7C3WardInitialDensity D z (ω i) / packet7C3WardInitialDensity D g (ω i)
  have hMono : ball (0 : ℂ) (R/2) ⊆ ball 0 R := ball_subset_ball (half_le_self hR.le)
  have hDom (n : ℕ) (g : ℂ) (hg : g ∈ ball (0 : ℂ) (R/2)) : ‖f n g‖ ≤ ‖b n‖ := by
    have ha : ‖g/z‖ ≤ 1 := by
      rw [norm_div, hzN]
      exact (div_le_one (half_pos hR)).mpr (mem_ball_zero_iff.mp hg).le
    simpa only [f, norm_mul, norm_pow, one_pow, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha n) (norm_nonneg (b n))
  have hU := (tendstoUniformlyOn_tsum_nat hb.summable.norm hDom).tendstoLocallyUniformlyOn
  have hDifferentiable : ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (fun g => ∑ k ∈ Finset.range n, f k g) (ball 0 (R/2)) :=
    Eventually.of_forall fun n => ((Finset.range n).analyticOnNhd_fun_sum fun k _ g _ =>
      ((analyticAt_id.div_const (c := z)).pow k).mul (analyticAt_const (v := b k))).differentiableOn
  have hAnalytic := (hU.differentiableOn hDifferentiable isOpen_ball).analyticOnNhd isOpen_ball
  have hK : AnalyticOnNhd ℂ K (ball 0 (R/2)) :=
    Finset.univ.analyticOnNhd_fun_prod fun i _ =>
      analyticOnNhd_const.div ((hCal i).1.mono hMono) fun g hg => (hCal i).2 g (hMono hg)
  refine (hK.mul hAnalytic).congr isOpen_ball fun g hg => ?_
  obtain ⟨v, hv, hV⟩ := hS g (hMono hg)
  have he (n : ℕ) : v n = K g * f n g := by
    refine tendsto_nhds_unique (hV n) ?_
    rw [show K g * f n g = ((g/z)^n * K g) * b n by dsimp [f]; ring]
    exact ((hLimit n).const_mul _).congr'
      ((wardOrder_rescale hq D L hL hs hSide ω J hJ g z hz₀ (fun i => (hCal i).2 z hz) u n).mono
        fun _ h => h.symm)
  change K g * (∑' n, f n g) = F g
  rw [← tsum_mul_left, ← hv.tsum_eq]
  exact tsum_congr fun n => (he n).symm

private theorem coord_wardUVMarkLimit {m : ℕ} (A : ℤ → Alg m) (u : Finset (Fin (4*m))) :
    (basis m).coord u (packet7C3UVMarkLimit A) =
      limUnder atTop (fun N : ℤ => (basis m).coord u (A N)) := by
  simp only [packet7C3UVMarkLimit, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    Module.Basis.repr_self_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem wardUV_readout_analytic {m : ℕ} {r : ℝ} (V : ℂ → Alg m)
    (hV : ∀ u, AnalyticOnNhd ℂ (fun g => (basis m).coord u (V g)) (ball 0 r))
    (read : Alg m →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun g => read (V g)) (ball 0 r) := by
  have ha : AnalyticOnNhd ℂ (fun g => ∑ u : Finset (Fin (4*m)),
      (basis m).coord u (V g) * read (basis m u)) (ball 0 r) :=
    Finset.univ.analyticOnNhd_fun_sum fun u _ => (hV u).mul analyticOnNhd_const
  refine ha.congr isOpen_ball fun g _ => ?_
  symm
  calc
    read (V g) = read (∑ u, (basis m).repr (V g) u • basis m u) :=
      congrArg read ((basis m).sum_repr (V g)).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

private theorem wardUVMarks_readout_at_period (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (ht : 0 < packet7InitialRadius D / 2)
    (hSide : 1 ≤ packet7InitialRadius D / 2 * L) {R : ℝ} (hR : 0 < R)
    (ω : Fin 2 → ℤˣ) (J : Fin 2 → (ℝ × ℝ) → ℂ) (hJ : ∀ i, HasCompactSupport (J i))
    (N₀ : ℤ)
    (hVac' : ∀ g ∈ ball (0 : ℂ) R, ∀ N ≥ N₀, ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (x*g) L N) ≠ 0)
    (hDensity : ∀ w : ℤˣ,
      AnalyticOnNhd ℂ (fun g => packet7C3WardInitialDensity D g w) (ball 0 R) ∧
        ∀ g ∈ ball (0 : ℂ) R, packet7C3WardInitialDensity D g w ≠ 0)
    (hOrder : ∀ {q : ℕ}, 0 < q → ∀ (η : Fin q → ℤˣ) (Q : Fin q → (ℝ × ℝ) → ℂ),
      (∀ k, HasCompactSupport (Q k)) →
      ∀ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)), 2 ≤ u.card →
      ∀ g ∈ ball (0 : ℂ) R,
        let C N n := packet7C3WardUVOrder D g L N n η
          (fun k => packet7C3WardPeriodizedFourier D L (Q k)) u
        ∃ B : ℕ → ℝ, Summable B ∧ (∀ᶠ N : ℤ in atTop, ∀ n, ‖C N n‖ ≤ B n) ∧
          ∃ v : ℕ → ℂ, ∀ n, Tendsto (fun N : ℤ => C N n) atTop (𝓝 (v n))) :
    let a i := packet7C3WardPeriodizedFourier D L (J i)
    let A g := packet7C3WardAbsorbedMarks D g L (ω 0) (ω 1) (a 0) (a 1) 0
    ∀ read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ,
      AnalyticOnNhd ℂ (fun g => read (A g).1) (ball 0 (R/2)) ∧
      AnalyticOnNhd ℂ (fun g => read (A g).2.1) (ball 0 (R/2)) ∧
      AnalyticOnNhd ℂ (fun g => read (A g).2.2) (ball 0 (R/2)) := by
  let c := packet7InitialRadius D
  intro a A read
  let B (g : ℂ) (N : ℤ) := (packet7C3WardUVWeight D g L N (ω 0) (ω 1) (a 0) (a 1)).normalizedMarks
  let single (k : Fin 2) (g : ℂ) := if k = 0 then (A g).1 else (A g).2.1
  have hCoord (u : Finset (Fin (4*irDim c L))) :
      (∀ k, AnalyticOnNhd ℂ (fun g => (basis _).coord u (single k g)) (ball 0 (R/2))) ∧
        AnalyticOnNhd ℂ (fun g => (basis _).coord u (A g).2.2) (ball 0 (R/2)) := by
    have hSingle (g : ℂ) (k : Fin 2) :
        (basis _).coord u (single k g) = limUnder atTop (fun N : ℤ =>
          (basis _).coord u (if k = 0 then (B g N).1 else (B g N).2.1)) := by
      by_cases hk : k = 0
      · simp only [single, hk, ite_true, A, packet7C3WardAbsorbedMarks, coord_wardUVMarkLimit, B]
      · simp only [single, hk, ite_false, A, packet7C3WardAbsorbedMarks, coord_wardUVMarkLimit, B]
    have hMixed (g : ℂ) :
        (basis _).coord u (A g).2.2 =
          limUnder atTop (fun N : ℤ => (basis _).coord u (B g N).2.2) :=
      coord_wardUVMarkLimit (fun N => (B g N).2.2) u
    by_cases hu : 2 ≤ u.card
    · have hu' : u.Nonempty := Finset.card_pos.mp (by omega)
      have hSum (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) :
          ∀ᶠ N : ℤ in atTop,
            (∀ k : Fin 2, HasSum (fun n => packet7C3WardUVOrder D g L N n
              (fun _ : Fin 1 => ω k) (fun _ => a k) u)
              ((basis _).coord u (if k = 0 then (B g N).1 else (B g N).2.1))) ∧
            HasSum (fun n => packet7C3WardUVOrder D g L N n ω a u)
              ((basis _).coord u (B g N).2.2) := by
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hGuard := hVac' g hg N hN
        have hN₁ := hGuard 1 (by norm_num [mem_closedBall_zero_iff])
        rw [one_mul] at hN₁
        obtain ⟨h₁, h₂⟩ := packet7C3WardUVPartition_summable_of_vacuum D g L N ω a hGuard
        refine ⟨fun k => wardUVWeight_single_coord_hasSum_of_summable D g L N ω a u hu' k hN₁
          (h₁ k), ?_⟩
        have hm := packet7C3WardUVWeight_mixedLog_hasSum_of_summable D g L N ω a hN₁ h₁ h₂ u
        change HasSum _ ((basis _).coord u
          ((packet7C3WardUVWeight D g L N (ω 0) (ω 1) (a 0) (a 1)).mixedLog -
            algebraMap ℂ _ (scalarPart
              (packet7C3WardUVWeight D g L N (ω 0) (ω 1) (a 0) (a 1)).mixedLog)))
        rwa [map_sub, coord_algebraMap_of_nonempty hu', sub_zero]
      have hSeries {q : ℕ} (hq : 0 < q) (η : Fin q → ℤˣ) (Q : Fin q → (ℝ × ℝ) → ℂ)
          (hQ : ∀ k, HasCompactSupport (Q k)) (F : ℂ → ℂ)
          (V : ℂ → ℤ → ℂ)
          (hF : ∀ g, F g = limUnder atTop (V g))
          (hS : ∀ g ∈ ball (0 : ℂ) R, ∀ᶠ N : ℤ in atTop,
            HasSum (fun n => packet7C3WardUVOrder D g L N n η
              (fun k => packet7C3WardPeriodizedFourier D L (Q k)) u) (V g N)) :
          AnalyticOnNhd ℂ F (ball 0 (R/2)) := by
        apply wardOrder_sum_analytic hq D L hL ht hSide η Q hQ u hR (fun k => hDensity (η k)) F
        intro g hg
        obtain ⟨B₀, hB, hDom, v, hLimit⟩ := hOrder hq η Q hQ u hu g hg
        have hV := (tendsto_tsum_of_dominated_convergence hB hLimit hDom).congr'
          ((hS g hg).mono fun _ h => h.tsum_eq)
        rw [hF g, hV.limUnder_eq]
        exact ⟨v, ((hB.of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
          le_of_tendsto (hLimit n).norm (hDom.mono fun _ h => h n)).of_norm).hasSum, hLimit⟩
      exact ⟨fun k => hSeries (by decide : 0 < 1) (fun _ => ω k) (fun _ => J k)
        (fun _ => hJ k) _ _ (fun g => hSingle g k)
        (fun g hg => (hSum g hg).mono fun _ h => h.1 k),
        hSeries (by decide : 0 < 2) ω J hJ _ _ hMixed
          (fun g hg => (hSum g hg).mono fun _ h => h.2)⟩
    · have hZero (g : ℂ) (N : ℤ) :
          ((basis _).coord u (B g N).1 = 0) ∧ ((basis _).coord u (B g N).2.1 = 0) ∧
            ((basis _).coord u (B g N).2.2 = 0) := by
        by_cases he : u = ∅
        · subst u
          change scalarPart (B g N).1 = 0 ∧ scalarPart (B g N).2.1 = 0 ∧
            scalarPart (B g N).2.2 = 0
          simp only [B, Packet7C3MarkedWeight.normalizedMarks, scalarPart_gmt20NativeLogInsertion,
            map_sub, scalarPart_algebraMap, sub_self, and_self]
        · have hCard : u.card = 1 := by
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
            omega
          have hOdd : ¬ Even u.card := by rw [hCard]; decide
          obtain ⟨h₀, h₁, h₂, hm⟩ := wardSign_uvWeight D g L N (ω 0) (ω 1) (a 0) (a 1)
          obtain ⟨ha, hb, hc⟩ := wardSign_marks _ h₀ h₁ h₂ hm
          exact ⟨wardSign_even_coord ha u hOdd, wardSign_even_coord hb u hOdd,
            wardSign_even_coord hc u hOdd⟩
      refine ⟨fun k => (analyticOnNhd_const (v := (0 : ℂ))).congr isOpen_ball fun g _ => ?_,
        (analyticOnNhd_const (v := (0 : ℂ))).congr isOpen_ball fun g _ => ?_⟩
      · rw [hSingle]
        symm
        apply Tendsto.limUnder_eq
        refine tendsto_const_nhds.congr fun N => ?_
        rcases hZero g N with ⟨h₁, h₂, _⟩
        split <;> simp_all
      · rw [hMixed]
        exact (tendsto_const_nhds.congr fun N => (hZero g N).2.2.symm).limUnder_eq.symm
  exact ⟨wardUV_readout_analytic _ (fun u => by simpa [single] using (hCoord u).1 0) read,
    wardUV_readout_analytic _ (fun u => by simpa [single] using (hCoord u).1 1) read,
    wardUV_readout_analytic _ (fun u => (hCoord u).2) read⟩

/-- The normalized signed UV marks for compactly supported Fourier profiles
have holomorphic fixed-period reads on one disc for the selected chart family. -/
theorem selectedWardUVMarks_readout_analyticOnNhd_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ (ω : Fin 2 → ℤˣ) (J : Fin 2 → (ℝ × ℝ) → ℂ),
        (∀ i, HasCompactSupport (J i)) →
        let a i := packet7C3WardPeriodizedFourier D L (J i)
        let A g := packet7C3WardAbsorbedMarks D g L (ω 0) (ω 1) (a 0) (a 1) 0
        ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
          AnalyticOnNhd ℂ (fun g => read (A g).1) (ball 0 r) ∧
          AnalyticOnNhd ℂ (fun g => read (A g).2.1) (ball 0 r) ∧
          AnalyticOnNhd ℂ (fun g => read (A g).2.2) (ball 0 r) := by
  let lo := s.val / (4 * (1 + b*s.val))
  let K := Icc lo (1/2)
  have hlo : 0 < lo := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ h => hlo.trans_le h.1
  obtain ⟨v, hv, hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_compact_disc K isCompact_Icc hpos
    (s.val^2) (pow_pos s.property 2)
  obtain ⟨d, hd, hCal⟩ := selectedNativeInitialCalibration_analyticOnNhd_on_disc P
  obtain ⟨γ, hγ, hOrder⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff_on_compact
    K isCompact_Icc hpos
  let R := min d (min (v/2) (s.val^2 * γ))
  have hR : 0 < R := lt_min hd (lt_min (half_pos hv) (mul_pos (pow_pos s.property 2) hγ))
  refine ⟨R/2, half_pos hR, ?_⟩
  intro i D c
  let t := c/2
  have htK : t ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have ht : 0 < t := hpos htK
  have hDisc := packet7W4_selectedChart_discriminant_ge P i
  obtain ⟨L₀, N₀, hVac⟩ := hVac D htK hDisc
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1/t),
    eventually_ge_atTop L₀] with L hL hLarge hL₀
  intro ω J hJ
  have hSide : 1 ≤ t*L := ((div_le_iff₀ ht).mp hLarge).trans_eq (mul_comm _ _)
  have hBounds (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) :
      ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    apply (norm_selected_div_discriminant_le P i g).trans_lt
    apply (div_lt_iff₀ (pow_pos s.property 2)).2
    exact ((mem_ball_zero_iff.mp hg).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))).trans_le (mul_comm _ _).le
  have hVac' (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) (N : ℤ) (hN : N₀ ≤ N)
      (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) (3/2 : ℝ)) :
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile c
        packet7Gaussian (x*g) L N) ≠ 0 := by
    apply hVac L hL₀ N hN
    rw [mem_ball_zero_iff, norm_mul]
    have h := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg g)
    exact (h.trans_lt (mul_lt_mul_of_pos_left ((mem_ball_zero_iff.mp hg).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num))).trans (by linarith)
  have hDensity (w : ℤˣ) :
      AnalyticOnNhd ℂ (fun g => packet7C3WardInitialDensity D g w) (ball 0 R) ∧
        ∀ g ∈ ball (0 : ℂ) R, packet7C3WardInitialDensity D g w ≠ 0 := by
    have hsub : ball (0 : ℂ) R ⊆ ball 0 d := ball_subset_ball (min_le_left ..)
    exact ⟨(hCal i w).1.mono hsub, fun g hg => (hCal i w).2 g (hsub hg)⟩
  apply wardUVMarks_readout_at_period D L hL ht hSide hR ω J hJ N₀ hVac' hDensity
  intro q hq η Q hQ u hu g hg
  simpa only [Nat.add_zero] using
    hOrder D htK L hL hSide 0 (by simpa using hq) η Q hQ u hu g (hBounds g hg)

/-- The actual tested terminals are holomorphic on one disc. The common
receiving and carry caps fix the guards before the stop and Fourier tests. -/
theorem selectedTestedWardTerminal_eventually_analyticOnNhd_of_proposition10
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hVacCap : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hCarryCap : s.val ≤ (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose)
    (i₀ : W.weights × DressedSourceParameter s.val b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ (w₁ w₂ : ℤˣ) (J₁ J₂ : (ℝ × ℝ) → ℂ),
        HasCompactSupport J₁ → HasCompactSupport J₂ → ∀ j, ∀ᶠ L : ℝ in atTop,
        AnalyticOnNhd ℂ (fun g => packet7C3WardTestedTerminalScalar D g L w₁ w₂
          (packet7C3WardPeriodizedFourier D L J₁) (packet7C3WardPeriodizedFourier D L J₂) j)
          (ball 0 d) := by
  obtain ⟨a, _, ha, _, hCarry⟩ :=
    (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose_spec.2 P hCarryCap
  obtain ⟨z, hz, hZero⟩ := selectedNativeInitialRatio_differentiableOn_disc P
  obtain ⟨o, ho, hOrdinary⟩ := selectedNativeUV_readout_analyticOnNhd_on_disc P
  obtain ⟨m, hm, hMarks⟩ := selectedWardUVMarks_readout_analyticOnNhd_on_disc P
  obtain ⟨t, ht, hTerminal⟩ :=
    selectedTestedWardTerminal_eventually_analyticOnNhd_of_UV_and_ratios P hsupport hPrinted hVacCap i₀
  obtain ⟨v, hv, hVac⟩ :=
    (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose_spec.2 P hVacCap
  let d := min t (min a (min z (min o (min m v))))
  refine ⟨d, lt_min ht (lt_min ha (lt_min hz (lt_min ho (lt_min hm hv)))), ?_⟩
  intro i D w₁ w₂ J₁ J₂ hJ₁ hJ₂ j
  have hRat (k : ℕ) : AnalyticOnNhd ℂ (fun g => nativeStepRatio D g k) (ball 0 d) := by
    cases k with
    | zero => exact ((hZero i).analyticOnNhd isOpen_ball).mono (ball_subset_ball (by dsimp [d]; simp))
    | succ k =>
      have hSub : ball (0 : ℂ) d ⊆ ball 0 a := ball_subset_ball (by dsimp [d]; simp)
      have h := (((hCarry i).2.1 k).mono hSub).analyticOnNhd isOpen_ball
      intro g hg
      have hSmall := (hVac i).1 g (ball_subset_ball (by dsimp [d]; simp) hg) (k+1)
      have hD : nativeDivisor D g (k+1) ≠ 0 := by
        apply ne_zero_of_norm_sub_one_lt_one
        change ‖1 + nativeStepRatio D g (k+1) - 1‖ < 1
        rw [add_sub_cancel_left]
        exact hSmall.trans_lt (by norm_num)
      have hne : nativeCarry D k g ≠ 0 := inv_ne_zero hD
      have hReconstruct : AnalyticAt ℂ (fun g => (nativeCarry D k g)⁻¹ - 1) g :=
        ((h g hg).inv hne).sub analyticAt_const
      exact hReconstruct.congr
        (Eventually.of_forall fun _ => by simp [nativeCarry, nativeDivisor, nativeStepRatio])
  apply hTerminal i w₁ w₂ J₁ J₂ (r := d) (min_le_left ..) hRat
  filter_upwards [hOrdinary i, hMarks i] with L hOL hML
  intro g hg read
  let ω : Fin 2 → ℤˣ := ![w₁, w₂]
  let J : Fin 2 → (ℝ × ℝ) → ℂ := ![J₁, J₂]
  have hJ (k : Fin 2) : HasCompactSupport (J k) := by fin_cases k <;> assumption
  obtain ⟨h₁, h₂, hMix⟩ := hML ω J hJ read
  have hgO : g ∈ ball (0 : ℂ) o := ball_subset_ball (by dsimp [d]; simp) hg
  have hgM : g ∈ ball (0 : ℂ) m := ball_subset_ball (by dsimp [d]; simp) hg
  exact ⟨hOL read g hgO, h₁ g hgM, h₂ g hgM, hMix g hgM⟩

end TiltedIsing.Impl.Reference.Packet7R1
