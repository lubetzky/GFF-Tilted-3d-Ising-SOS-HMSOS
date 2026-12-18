-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import all TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import TiltedIsing.Impl.Reference.GMT17PureLocalTreeVertex
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Uniform removal of the ordinary UV cutoff on a complex disc -/

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardOrdinaryOrder_mul (G : AdaptedInfraredCutoffData)
    (x g : ℂ) (L : ℝ) (N : ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (r : ℕ) :
    wardOrdinaryOrder G (x*g) L N u r = x^r * wardOrdinaryOrder G g L N u r := by
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let X := substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)
  have hX : substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (x*g) L N) = x • X := by
    unfold X gmt20NativeUVVertex
    dsimp only
    rw [mul_div_assoc, mul_smul, map_smul]
  have hC : gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun _ : Fin r => x • splitAlg X) =
      x^r • gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun _ : Fin r => splitAlg X) := by
    simpa only [Fintype.sum_unique] using cumulant_const_smul_sum (ι := Unit)
      (Matrix.diagonal C) r x (fun _ => splitAlg X)
  unfold wardOrdinaryOrder
  dsimp only
  rw [gmt20NativeUV_stepLogCoefficient_eq_cumulant, gmt20NativeUV_stepLogCoefficient_eq_cumulant]
  change (basis _).coord u (_ • gmt20NativeRestrictModes _ c L (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun _ : Fin r =>
      splitAlg (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian (x*g) L N)))))) = _
  simp only [hX, map_smul, hC, smul_eq_mul]
  ring

private theorem wardUniformOrderSeries {ι : Type*} {l : Filter ι} [l.NeBot]
    (a : ι → ℕ → ℂ) (b : ℕ → ℂ) (B : ℕ → ℝ) (hB : Summable B)
    (ha : ∀ᶠ N in l, ∀ r, ‖a N r‖ ≤ B r)
    (hb : ∀ r, Tendsto (fun N => a N r) l (𝓝 (b r)))
    (m : ℂ → ℂ) (S : Set ℂ) (hm : ∀ g ∈ S, ‖m g‖ ≤ 1) :
    TendstoUniformlyOn (fun N g => ∑' r, m g^(r+1) * a N r)
      (fun g => ∑' r, m g^(r+1) * b r) l S := by
  have hB' (r : ℕ) : ‖b r‖ ≤ B r := le_of_tendsto (hb r).norm (ha.mono fun _ h => h r)
  have hErr : ∀ᶠ N in l, ∀ r, ‖a N r - b r‖ ≤ B r + B r :=
    ha.mono fun _ h r => (norm_sub_le _ _).trans (add_le_add (h r) (hB' r))
  have hEach (r : ℕ) : Tendsto (fun N => ‖a N r - b r‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using ((hb r).sub (tendsto_const_nhds (x := b r))).norm
  have hdom : ∀ᶠ N in l, ∀ r, ‖‖a N r - b r‖‖ ≤ B r + B r :=
    hErr.mono fun _ h r => by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h r
  have hlimit : Tendsto (fun N => ∑' r, ‖a N r - b r‖) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (hB.add hB) hEach hdom
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ha, hlimit.eventually (gt_mem_nhds hε)] with N hN hNε g hg
  have hbase (r : ℕ) : ‖m g ^ (r+1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hm g hg)
  have hmul (r : ℕ) (x : ℂ) : ‖m g^(r+1) * x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbase r)
  have hs (c : ℕ → ℂ) (hc : ∀ r, ‖c r‖ ≤ B r) : Summable (fun r => m g^(r+1) * c r) := by
    have habs : Summable (fun r => ‖m g^(r+1) * c r‖) :=
      hB.of_nonneg_of_le (fun _ => norm_nonneg _) fun r => (hmul r (c r)).trans (hc r)
    exact habs.of_norm
  have hd : Summable (fun r => ‖a N r - b r‖) :=
    (hB.add hB).of_nonneg_of_le (fun _ => norm_nonneg _) fun r =>
      (norm_sub_le _ _).trans (add_le_add (hN r) (hB' r))
  rw [dist_comm, dist_eq_norm, ← (hs (a N) hN).tsum_sub (hs b hB')]
  refine (tsum_of_norm_bounded hd.hasSum fun r => ?_).trans_lt hNε
  rw [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbase r)

private theorem ward_tsum_succ_of_zero (f : ℕ → ℂ) (hf : Summable f) (hzero : f 0 = 0) :
    (∑' r, f r) = ∑' r, f (r+1) := by
  have h := hf.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hzero, zero_add] at h
  exact h.symm

/-- The normalized ordinary logarithm converges in each retained
coordinate uniformly on a complex disc whose radius precedes the
period. This preserves the actual restart as the limiting action. -/
theorem packet7C3WardUVWeight_ordinary_coord_tendstoUniformlyOn (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ R > 0, ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L →
      ∀ u : Finset (Fin (4*irDim c L)),
        TendstoUniformlyOn (fun (N : ℤ) (g : ℂ) => (basis _).coord u
          (logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N)))
          (fun g => (basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))
          atTop (ball 0 R) := by
  intro P c
  let s := c/2
  let K : Set ℝ := {s}
  obtain ⟨hs,k,hk,top,htop⟩ := packet7C3_selectedTopCarrier G
  have hpos : K ⊆ Ioi 0 := fun w hw => (show w = s from hw).symm ▸ hs
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨γ₀,hγ₀,H₀⟩ := nativeUVC3TopVacuumCoefficient_summable_on_compact K isCompact_singleton hpos ε hε hsmall
  obtain ⟨γ₁,hγ₁,H₁⟩ := packet7C3WardUVOrder_shiftedPositiveSeries_cutoff G
  obtain ⟨γ₂,hγ₂,H₂⟩ := packet7C3WardUVWeight_ordinary_coord_tendsto G
  let γ := min γ₀ (min γ₁ γ₂) / 2
  have hγ : 0 < γ := half_pos (lt_min hγ₀ (lt_min hγ₁ hγ₂))
  have hγ₀' : γ < γ₀ := (half_lt_self (lt_min hγ₀ (lt_min hγ₁ hγ₂))).trans_le (min_le_left _ _)
  have hγ₁' : γ < γ₁ := (half_lt_self (lt_min hγ₀ (lt_min hγ₁ hγ₂))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₂' : γ < γ₂ := (half_lt_self (lt_min hγ₀ (lt_min hγ₁ hγ₂))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let Δ : ℂ := P.discriminant
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne'
  let g₀ : ℂ := (γ : ℂ) * Δ
  have hg₀ : g₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne') hΔ
  have hbare : ‖g₀ / Δ‖ = γ := by rw [show g₀ / Δ = (γ : ℂ) from mul_div_cancel_right₀ _ hΔ, Complex.norm_of_nonneg hγ.le]
  refine ⟨‖g₀‖, norm_pos_iff.mpr hg₀, ?_⟩
  intro L hL hside
  let T := s * L
  let positivePeriod : Fact (0 < T) := ⟨mul_pos hs hL⟩
  let N₀ := k + 2
  let A (N : ℤ) v r := wardOrdinaryOrder G g₀ L N v r
  let m (g : ℂ) := g / g₀
  let S := ball (0 : ℂ) ‖g₀‖
  have hm (g : ℂ) (hg : g ∈ S) : ‖m g‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hg₀)]
    exact (mem_ball_zero_iff.mp hg).le
  have hscale (N : ℤ) (g : ℂ) v r : wardOrdinaryOrder G g L N v r = m g^r * A N v r := by
    have he := wardOrdinaryOrder_mul G (m g) g₀ L N v r
    rw [show m g * g₀ = g from div_mul_cancel₀ _ hg₀] at he
    exact he
  have hVac : ∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N ∅ r‖ := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    let M := (N-k-1).toNat
    have hM : 1 ≤ M := by dsimp [M,N₀] at *; omega
    have hIndex : (M : ℤ)+k+1 = N := by dsimp [M,N₀] at *; omega
    have hSum := H₀ ⟨s,rfl⟩ T (mul_pos hs hL) hside top M (g₀ / Δ) (hbare.trans_le hγ₀'.le)
    rw [← hIndex]
    refine (hSum.mul_left ‖(T : ℂ)^2‖).congr fun r => ?_
    change _ = ‖scalarPart _‖
    rw [packet7C3WardUVVacuumOrder_eq_topVacuum G g₀ L hL k hs hk top M hM (htop L hL M) r]
    simp only [norm_mul]
    rfl
  have hPos (v : Finset (Fin (4*irDim c L))) (hv : 2 ≤ v.card) :
      ∃ B : ℕ → ℝ, Summable B ∧ (∀ᶠ N : ℤ in atTop, ∀ r, ‖A N v (r+1)‖ ≤ B r) ∧
        ∃ b : ℕ → ℂ, ∀ r, Tendsto (fun N : ℤ => A N v (r+1)) atTop (𝓝 (b r)) := by
    obtain ⟨B,hB,hdom,b,hb⟩ := H₁ (q := 0) L hL hside 1 (by omega) Fin.elim0 Fin.elim0
      (fun i => Fin.elim0 i) v hv g₀ (hbare.trans_lt hγ₁')
    let a (i : Fin 0) := packet7C3WardPeriodizedFourier G L (Fin.elim0 i)
    have ha : a = Fin.elim0 := Subsingleton.elim _ _
    have he (N : ℤ) (r : ℕ) : A N v (r+1) =
        packet7C3WardUVOrder (q := 0) G g₀ L N (r+1) Fin.elim0 a v := by
      rw [ha]
      exact wardOrdinaryOrder_eq_emptyWord G g₀ L N v (r+1)
    exact ⟨B,hB,hdom.mono (fun N hN r => (he N r).symm ▸ hN r),b,
      fun r => (hb r).congr (fun N => (he N r).symm)⟩
  have hAll : ∀ᶠ N : ℤ in atTop, ∀ v, Summable fun r => ‖A N v r‖ := by
    apply Filter.eventually_all.mpr
    intro v
    by_cases h₀ : v = ∅
    · rwa [h₀]
    by_cases hv : 2 ≤ v.card
    · obtain ⟨B,hB,hdom,_,_⟩ := hPos v hv
      exact hdom.mono fun N hN => (summable_nat_add_iff 1).mp (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hN)
    · have hc₁ : v.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀); omega
      exact (wardOrdinaryOrder_eventually_zero_of_odd G g₀ L hL hside v ⟨0,hc₁⟩).mono
        fun N hN => by simp only [A, hN, norm_zero, summable_zero]
  let W (N : ℤ) (g : ℂ) := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N
  have hlog : ∀ᶠ N : ℤ in atTop, ∀ g ∈ S,
      scalarPart (W N g) ≠ 0 ∧ ∀ v : Finset (Fin (4*irDim c L)), v.Nonempty →
        (basis _).coord v (logNormalized (W N g)) = ∑' r, m g^(r+1) * A N v (r+1) := by
    filter_upwards [hAll] with N hN g hg
    have hSum (v : Finset (Fin (4*irDim c L))) : Summable fun r => ‖wardOrdinaryOrder G g L N v r‖ := by
      apply (hN v).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro r
      rw [hscale, norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hm g hg))
    obtain ⟨hW,hW'⟩ := gmt20NativeUVLog_eq_projectedSeries_of_summable
      P packet7C3UVProfile c packet7Gaussian g L N hSum
    refine ⟨hW, fun v hv => ?_⟩
    let f := wardOrdinaryOrder G g L N v
    have hf : Summable f := (hSum v).of_norm
    have hf₀ : f 0 = 0 := wardOrdinaryOrder_zero G g L N v
    have hfRead : (basis _).coord v (logNormalized (W N g)) = ∑' r, f r := hW' v hv
    exact hfRead.trans ((ward_tsum_succ_of_zero f hf hf₀).trans (tsum_congr fun r => hscale N g v (r+1)))
  intro v
  have hZeroUniform : TendstoUniformlyOn (fun (_ : ℤ) (_ : ℂ) => (0 : ℂ)) (fun _ => 0) atTop S :=
    tendsto_const_nhds.tendstoUniformlyOn_const S
  have hUniform : ∃ b : ℂ → ℂ, TendstoUniformlyOn (fun N g => (basis _).coord v (logNormalized (W N g))) b atTop S := by
    by_cases h₀ : v = ∅
    · refine ⟨fun _ => 0, hZeroUniform.congr ?_⟩
      exact hlog.mono fun N hN g hg => by rw [h₀]; exact (scalarPart_logNormalized (hN g hg).1).symm
    by_cases hv : 2 ≤ v.card
    · obtain ⟨B,hB,hdom,b,hb⟩ := hPos v hv
      refine ⟨_, (wardUniformOrderSeries (fun N r => A N v (r+1)) b B hB hdom hb m S hm).congr ?_⟩
      exact hlog.mono fun N hN g hg => ((hN g hg).2 v (Finset.nonempty_iff_ne_empty.mpr h₀)).symm
    · have hc₁ : v.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h₀); omega
      refine ⟨fun _ => 0, hZeroUniform.congr ?_⟩
      filter_upwards [hlog, wardOrdinaryOrder_eventually_zero_of_odd G g₀ L hL hside v ⟨0,hc₁⟩]
        with N hN hOdd g hg
      change 0 = (basis _).coord v (logNormalized (W N g))
      rw [(hN g hg).2 v (Finset.nonempty_iff_ne_empty.mpr h₀)]
      simp only [A, hOdd, mul_zero, tsum_zero]
  obtain ⟨b,hb⟩ := hUniform
  refine hb.congr_right fun g hg => ?_
  have he : ‖g/Δ‖ < γ₂ := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hΔ)]
    refine (mem_ball_zero_iff.mp hg).trans_le ?_
    rw [show ‖g₀‖ = γ * ‖Δ‖ by rw [norm_mul, Complex.norm_of_nonneg hγ.le]]
    exact mul_le_mul_of_nonneg_right hγ₂'.le (norm_nonneg _)
  exact tendsto_nhds_unique (hb.tendsto_at hg) (H₂ L hL hside g he v)

end TiltedIsing.Impl.Reference
