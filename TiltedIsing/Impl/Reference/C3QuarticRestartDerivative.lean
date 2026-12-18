-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-! # Fixed-period derivative of the ordinary C.3 quartic restart -/

public section

open Filter Metric Asymptotics
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters TiltedIsing.Impl.RG

private theorem firstQuartic_ordinaryOrder_smul
    (G : AdaptedInfraredCutoffData) (g a : ℂ) (L : ℝ) (N : ℤ) (r : ℕ)
    (U : Finset (Fin (4*irDim (packet7InitialRadius G) L))) :
    packet7C3WardUVOrder G (a*g) L N r Fin.elim0 Fin.elim0 U =
      a^r * packet7C3WardUVOrder G g L N r Fin.elim0 Fin.elim0 U := by
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let b := gmt20NativeUVRadius N
  let V t := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian t L N
  have hV : V (a*g) = a • V g := by
    simp only [V, gmt20NativeUVVertex, smul_smul, mul_div_assoc]
  have hX (t : ℂ) (i : Fin (r+0)) :
      Fin.addCases (fun _ : Fin r => V t)
        (fun j : Fin 0 => packet7C3WardTestedDensity G t L N (Fin.elim0 j) (Fin.elim0 j)) i =
        V t := by
    refine Fin.addCases ?_ (fun j => Fin.elim0 j) i
    intro j
    rw [Fin.addCases_left]
  let E := (gmt20NativeRestrictModes b c L).comp phiEmbed
  let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  have h (t : ℂ) :
      packet7C3WardUVOrder G t L N r Fin.elim0 Fin.elim0 U =
        (r.factorial : ℂ)⁻¹ * (basis _).coord U
          (E (gaussianCovarianceJointCumulant C (fun _ : Fin (r+0) => splitAlg (substitute (V t))))) := by
    unfold packet7C3WardUVOrder
    dsimp only
    rw [show (fun i : Fin (r+0) => splitAlg (substitute
        (Fin.addCases (fun _ : Fin r => V t)
          (fun j : Fin 0 => packet7C3WardTestedDensity G t L N (Fin.elim0 j) (Fin.elim0 j)) i))) =
        (fun _ => splitAlg (substitute (V t))) from funext fun i =>
          congrArg (fun X => splitAlg (substitute X)) (hX t i)]
  rw [h, h, hV]
  simp only [map_smul, firstTreeCovarianceCumulant_smul_inputs, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.add_zero, smul_eq_mul]
  ring

private theorem firstQuartic_eventually_cutoff
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L) :
    ∀ᶠ N : ℤ in atTop, irModes c L ⊆ irModes (gmt20NativeUVRadius N) L ∧
      packet7C3UVProfile.cutoff P L N (0, 0) = 1 := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  have hk' : c < (2 : ℝ)^(k : ℤ) := by simpa only [zpow_natCast] using hk
  filter_upwards [eventually_ge_atTop (k : ℤ)] with N hN
  have hc : c < (2 : ℝ)^N := hk'.trans_le (zpow_le_zpow_right₀ (by norm_num) hN)
  have hNc : (2 : ℝ)^N ≤ gmt20NativeUVRadius N :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hRad : 0 < gmt20NativeUVRadius N := by unfold gmt20NativeUVRadius; positivity
  refine ⟨fun n hn => ?_, ?_⟩
  · by_contra hb
    exact (Finset.mem_filter.mp hn).2.not_ge
      ((hc.le.trans hNc).trans (le_planeNorm_of_not_mem_irModes hRad hL hb))
  · unfold GMT20NativeUVProfile.cutoff
    rw [P.chartInv_modeMomentum, zpow_neg]
    exact packet7C3UVProfile.eq_one _ ((inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2^N)).mpr
      (by simpa only [mul_one] using ((Finset.mem_filter.mp h0).2.trans hc).le))

private theorem firstQuartic_hasDerivAt_of_scaledSeries
    {Q : ℂ → ℂ} {b₀ : ℕ → ℂ} {g₀ : ℂ} (hg₀ : 0 < ‖g₀‖) (hb0 : b₀ 0 = g₀)
    (h₀ : Summable b₀)
    (hsum : ∀ g : ℂ, ‖g‖ ≤ ‖g₀‖ → HasSum (fun r => (g/g₀)^(r+1) * b₀ r) (Q g)) :
    HasDerivAt Q 1 0 := by
  have hnorm : Summable (fun r => ‖b₀ (r+1)‖) :=
    (summable_nat_add_iff 1).mpr h₀.norm
  have hbound : (fun g => Q g - g) =O[𝓝 (0 : ℂ)] (fun g => g^2) := by
    apply IsBigO.of_bound (‖g₀‖⁻¹^2 * ∑' r, ‖b₀ (r+1)‖)
    filter_upwards [ball_mem_nhds (0 : ℂ) hg₀] with g hg
    have hg' : ‖g‖ ≤ ‖g₀‖ := (mem_ball_zero_iff.mp hg).le
    let u := g/g₀
    have hu : ‖u‖ ≤ 1 := by dsimp only [u]; rw [norm_div]; exact (div_le_one hg₀).mpr hg'
    have hsumg := hsum g hg'
    have hlead : u^(0+1) * b₀ 0 = g := by
      rw [hb0, zero_add, pow_one, div_mul_cancel₀ _ (norm_pos_iff.mp hg₀)]
    have htail : Summable (fun r => u^(r+1+1) * b₀ (r+1)) :=
      (summable_nat_add_iff 1).mpr hsumg.summable
    have he : Q g - g = ∑' r, u^(r+1+1) * b₀ (r+1) := by
      have htotal := tsum_eq_zero_add' (f := fun r => u^(r+1) * b₀ r) htail
      rw [← hsumg.tsum_eq, htotal, hlead, add_sub_cancel_left]
    have hterm (r : ℕ) : ‖u^(r+1+1) * b₀ (r+1)‖ ≤ ‖u‖^2 * ‖b₀ (r+1)‖ := by
      rw [norm_mul, norm_pow, show r+1+1 = 2+r by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) hu)) (norm_nonneg _)
    rw [he, norm_pow]
    calc
      _ ≤ ∑' r, ‖u^(r+1+1) * b₀ (r+1)‖ := norm_tsum_le_tsum_norm htail.norm
      _ ≤ ∑' r, ‖u‖^2 * ‖b₀ (r+1)‖ := htail.norm.tsum_le_tsum hterm (hnorm.mul_left _)
      _ = _ := by rw [tsum_mul_left, show ‖u‖ = ‖g‖ / ‖g₀‖ by exact norm_div _ _, div_pow,
        div_eq_mul_inv, inv_pow]; ring
  have hzero : Q 0 = 0 := by
    have hz := (hsum 0 (by simpa only [norm_zero] using hg₀.le)).tsum_eq
    simpa only [zero_div, zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero] using hz.symm
  rw [hasDerivAt_iff_isLittleO]
  simpa only [hzero, sub_zero, smul_eq_mul, mul_one] using
    hbound.trans_isLittleO (isLittleO_pow_id (by decide : 1 < 2))

/-- At each admissible period, the bare-normalized quartic of the actual
ordinary UV restart has derivative one at zero in the physical coupling. -/
theorem packet7C3WardUVRestart_quartic_hasDerivAt
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (hside : 1 ≤ (packet7InitialRadius G / 2)*L)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius G) L) :
    HasDerivAt (fun g : ℂ => quarticKernel (packet7InitialRadius G) L
      (gmt20NativeUVRestart (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g L)) 1 0 := by
  classical
  let c := packet7InitialRadius G
  let P := packet7C3Parameters G
  let A := irEquiv c L (⟨(0, 0), h0⟩, 1)
  let B := irEquiv c L (⟨(0, 0), h0⟩, -1)
  let U : Finset (Fin (4 * irDim c L)) := {phiIdx A false, phiIdx A true, phiIdx B false, phiIdx B true}
  have hAB : A ≠ B := by
    intro h
    have he : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c L).injective h)
    exact (by decide : (1 : ℤˣ) ≠ -1) he
  have hU : U.card = 4 := by simp [U, phiIdx_inj, hAB]
  let W (g : ℂ) (N : ℤ) (r : ℕ) :=
    (L : ℂ)^6 * packet7C3WardUVOrder G g L N (r+1) Fin.elim0 Fin.elim0 U
  let Q (g : ℂ) :=
    quarticKernel c L (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)
  have hfirst (g : ℂ) : ∀ᶠ N : ℤ in atTop, W g N 0 = g := by
    filter_upwards [firstQuartic_eventually_cutoff P c L hL h0] with N hN
    dsimp only [W, Nat.zero_add]
    rw [packet7C3WardUVOrder_one_quartic_coord G g L N U hU]
    have h := packet7C3_retainedBareQuartic_eq G g L hL N hN.1 h0 (by rw [hN.2]; exact one_ne_zero)
    dsimp only at h
    rwa [quarticKernel, dite_eq_left h0] at h
  obtain ⟨γ, hγ, H⟩ := packet7C3WardUVRestart_coord_hasSum_orders G
  let g₀ : ℂ := ((P.discriminant * (γ/2) : ℝ) : ℂ)
  have hg₀ : 0 < ‖g₀‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr
    (mul_pos P.discriminant_pos (half_pos hγ)).ne')
  have hγg₀ : ‖g₀ / (P.discriminant : ℂ)‖ < γ := by
    have hd : (P.discriminant : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne'
    rw [show g₀ / (P.discriminant : ℂ) = ((γ/2 : ℝ) : ℂ) from by
      dsimp only [g₀]
      push_cast
      field_simp]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hγ)]
    exact half_lt_self hγ
  have hseries (g : ℂ) (hg : ‖g / (P.discriminant : ℂ)‖ < γ) :
      ∃ b : ℕ → ℂ, (∀ r, Tendsto (fun N => W g N r) atTop (𝓝 (b r))) ∧ HasSum b (Q g) := by
    obtain ⟨b, hb, hsum⟩ := H L hL hside g hg U (by omega)
    refine ⟨fun r => (L : ℂ)^6 * b r, fun r => (hb r).const_mul _, ?_⟩
    have hc₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L := h0
    simpa only [Q, quarticKernel, dite_eq_left hc₀, Module.Basis.coord_apply, U, A, B]
      using hsum.mul_left ((L : ℂ)^6)
  obtain ⟨b₀, hb₀, hsum₀⟩ := hseries g₀ hγg₀
  have hb0 : b₀ 0 = g₀ := tendsto_nhds_unique (hb₀ 0)
    (tendsto_const_nhds.congr' ((hfirst g₀).mono fun _ h => h.symm))
  have hsum (g : ℂ) (hg : ‖g‖ ≤ ‖g₀‖) :
      HasSum (fun r => (g/g₀)^(r+1) * b₀ r) (Q g) := by
    have hγg : ‖g / (P.discriminant : ℂ)‖ < γ := by
      rw [norm_div] at hγg₀ ⊢
      exact (div_le_div_of_nonneg_right hg (norm_nonneg _)).trans_lt hγg₀
    obtain ⟨b, hb, hsum⟩ := hseries g hγg
    convert hsum using 1
    funext r
    apply tendsto_nhds_unique _ (hb r)
    apply ((hb₀ r).const_mul ((g/g₀)^(r+1))).congr
    intro N
    have h := firstQuartic_ordinaryOrder_smul G g₀ (g/g₀) L N (r+1) U
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp hg₀)] at h
    simp only [W, h]
    ring
  exact firstQuartic_hasDerivAt_of_scaledSeries hg₀ hb0 hsum₀.summable hsum

end TiltedIsing.Impl.Reference
