-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVFixedPeriod
import Mathlib.Analysis.Normed.Group.Tannery
public import TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
public import TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusComparison
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroReadout
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Fixed-width coefficientwise UV removal on the covered periods -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann Filter
open scoped ENNReal Topology

private theorem scalarPart_exteriorMap {d : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (e : M →ₗ[ℂ] Gen d) (Y : ExteriorAlgebra ℂ M) :
    scalarPart (ExteriorAlgebra.map e Y) = ExteriorAlgebra.algebraMapInv Y := by
  rw [scalarPart_apply]
  change (ExteriorAlgebra.algebraMapInv.comp (ExteriorAlgebra.map e)) Y = _
  congr 1
  apply ExteriorAlgebra.hom_ext
  ext y
  simp [ExteriorAlgebra.algebraMapInv]

private theorem nativeConnected_scalar_eq
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (F : ℤ × ℤ → ℂ) (hF : gmt20NativeUVTransfer v L = F) (N r : ℕ) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    let X := substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)
    scalarPart (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L (stepLogCoefficient C X r)) =
      (g / (P.discriminant : ℂ))^r * grassmannScalarPart _
        (diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
          (referenceDensityTorusInteraction L hL N 1 F) r) := by
  intro P C X
  let z := g / (P.discriminant : ℂ)
  have hz : referenceDensityTorusInteraction L hL N z (gmt20NativeUVTransfer v L) =
      z • referenceDensityTorusInteraction L hL N 1 F := by
    rw [hF]
    unfold referenceDensityTorusInteraction
    simp only [Finset.smul_sum, smul_smul, one_mul, mul_assoc]
  have h := gmt20NativeUVStepLog_eq_signedBandConnected α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL N r
  dsimp only at h
  rw [hz, referencePlanar_successiveConnected_smul, map_smul] at h
  rw [h, map_smul, smul_eq_mul]
  congr 1
  let e := (gmt20NativeUVExternalGen (irDim (gmt20NativeUVRadius N) L)).comp
    (gmt20NativeUVInverseFieldMap P L hL N)
  let Y := diracSuccessiveConnectedCoefficient [-referenceUV_bandCovariance L hL 0 N N]
    (referenceDensityTorusInteraction L hL N 1 F) r
  change scalarPart (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
    (ExteriorAlgebra.map e Y)) = grassmannScalarPart _ Y
  unfold gmt20NativeRestrictModes
  simp only [scalarPart_exteriorMap, ← scalarPart_apply, grassmannScalarPart_eq_augmentation,
    AlgHom.toLinearMap_apply]

/-- At each large enough fixed period the retained connected series has
a summable cutoff-independent majorant at small coupling. Every
nonempty word has a cutoff limit at each coupling order. -/
theorem gmt20NativeUVWidthGaussian_projectedSeriesControl
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ L : ℝ, max 1 w ≤ L → ∀ g : ℂ, ‖g‖ < R →
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := gmt20NativeUVWidthGaussian w hw
      let A (N : ℤ) (S : Finset (Fin (4 * irDim 2 L))) (r : ℕ) :=
        (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
          (stepLogCoefficient (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N)
            (substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)) r))
      (∀ S, ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ N : ℤ in atTop, ∀ r, ‖A N S r‖ ≤ b r) ∧
      (∀ S, S.Nonempty → ∀ r, ∃ a : ℂ, Tendsto (fun N => A N S r) atTop (𝓝 a)) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ, hκ, H⟩ := referencePlanar_widthTorusComparison w hw
  obtain ⟨ρ, hρ, γ, hγ, K, hK, d, hd, HT⟩ := H ε hε hsmall
  obtain ⟨R₀, hR₀, HV⟩ := gmt20UVWidthGaussian_vacuumCoeffBound w hw
  let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
  let Δ := P.discriminant
  have hΔ₀ : 0 < Δ := P.discriminant_pos'
  refine ⟨min γ R₀ * Δ, mul_pos (lt_min hγ hR₀) hΔ₀, ?_⟩
  intro L hL g hg
  have hT : 0 < L / w := div_pos (lt_of_lt_of_le zero_lt_one ((le_max_left 1 w).trans hL)) hw
  have hT₁ : 1 ≤ L / w := (one_le_div hw).2 ((le_max_right 1 w).trans hL)
  have hs : w * (L / w) = L := mul_div_cancel₀ _ hw.ne'
  have hside : 1 ≤ w * (L / w) := by rw [hs]; exact (le_max_left 1 w).trans hL
  rw [← hs]
  clear hs hL
  let T := L / w
  let l := w*T
  have hl : 0 < l := mul_pos hw hT
  let periodT : Fact (0 < T) := ⟨hT⟩
  let periodL : Fact (0 < l) := ⟨hl⟩
  let v := gmt20NativeUVWidthGaussian w hw
  let V := referencePlanar_widthTorusPotential T w hT hw
  let z := g / (Δ : ℂ)
  have hz : ‖z‖ < min γ R₀ := by
    rw [show ‖z‖ = ‖g‖ / Δ by simp [z, Real.norm_of_nonneg hΔ₀.le], div_lt_iff₀ hΔ₀]
    exact hg
  have hz₁ : ‖z‖ / γ < 1 := (div_lt_one hγ).2 (hz.trans_le (min_le_left _ _))
  have hz₀ : ‖z‖ / R₀ < 1 := (div_lt_one hR₀).2 (hz.trans_le (min_le_right _ _))
  obtain ⟨_, _, _, _, _, _, hV⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  have hV := hV T hT hT₁
  have hf := funext (gmt20NativeUVWidthGaussian_transfer_eq_torus P w T hw hT)
  let B := ENNReal.ofReal (K+d)
  have hA (N : ℕ) : referenceUV_uvNormScale 0 * referenceUV_uvJointMass (ENNReal.ofReal γ)
      (referenceUV_sourceFugacity ρ 0)
      (referenceUV_torusSteinerInputMass l hl V N 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B :=
    ((HT T hT hT₁ hside N γ hγ.le le_rfl).1 0 N le_rfl (by simp)).2
  have hcut (N : ℕ) : referenceUV_torusNormalizedCutoffDifference l hl (N+1) 0 (N+1) N V κ ε ρ
      (ENNReal.ofReal γ) ≤ 2*B*(3/4 : ℝ≥0∞)^N := by
    convert (HT T hT hT₁ hside (N+1) γ hγ.le le_rfl).2 0 N 1 le_rfl (by simp) using 1
    simp only [B, ENNReal.ofReal_mul (show 0 ≤ 2*(K+d) by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_pow (show (0 : ℝ) ≤ 3/4 by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  obtain ⟨K₀, hK₀, hVac⟩ := HV T hT hT₁ hside
  let A (N : ℤ) (S : Finset (Fin (4 * irDim 2 l))) (r : ℕ) :=
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 l
      (stepLogCoefficient (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 l N)
        (substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g l N)) r))
  have hOdd (S : Finset (Fin (4 * irDim 2 l))) (hS : Odd S.card) :
      ∀ᶠ N : ℤ in atTop, ∀ r, A N S r = 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with N hN r
    have hn := gmt20NativeUVStepLog_coord_eq_zero_of_odd α₁ α₂ β₁ β₂ Z hΔ hZ v g l hl V
      hV.continuous hV.even hf N.toNat r S hS
    exact (congrArg (fun n => A n S r = 0) (Int.toNat_of_nonneg hN)).mp hn
  have hBound (S : Finset (Fin (4 * irDim 2 l))) :
      ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ N : ℤ in atTop, ∀ r, ‖A N S r‖ ≤ b r := by
    by_cases hzS : S = ∅
    · subst S
      refine ⟨fun r => K₀ * (‖z‖ / R₀)^r,
        (summable_geometric_of_lt_one (by positivity) hz₀).mul_left K₀, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℤ)] with N hN r
      have hn : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN
      rw [← hn]
      have h := nativeConnected_scalar_eq α₁ α₂ β₁ β₂ Z hΔ hZ v g l hl _ hf N.toNat r
      change A (N.toNat : ℤ) ∅ r = z^r * _ at h
      cases r with
      | zero => simpa [A, stepLogCoefficient, firstSourceOrdinaryLogCoefficient] using hK₀
      | succ r =>
        rw [h, norm_mul, norm_pow, div_pow]
        have hV₀ := hVac N.toNat r
        dsimp only at hV₀
        refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hR₀ _)).2 hV₀)
          (by positivity)).trans_eq ?_
        ring
    · rcases Nat.even_or_odd S.card with he | ho
      · have hS : 2 ≤ S.card ∧ Even S.card := ⟨by
          have hp : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hzS)
          obtain ⟨m, hm⟩ := he
          omega, he⟩
        obtain ⟨M, hM, hb⟩ := gmt20NativeUVStepLog_coord_geometric_of_endpointMass
          α₁ α₂ β₁ β₂ Z hΔ hZ v g l hl V hV.continuous hV.even hf κ ε ρ γ hκ.le hε hγ
          B ENNReal.ofReal_ne_top hA S hS
        refine ⟨fun r => M*(‖z‖/γ)^r, (summable_geometric_of_lt_one (by positivity) hz₁).mul_left M, ?_⟩
        filter_upwards [eventually_ge_atTop (0 : ℤ)] with N hN r
        exact (congrArg (fun n => ‖A n S r‖ ≤ M*(‖z‖/γ)^r) (Int.toNat_of_nonneg hN)).mp (hb N.toNat r)
      · refine ⟨fun _ => 0, summable_zero, ?_⟩
        exact (hOdd S ho).mono fun N hN r => by rw [hN r, norm_zero]
  have hOrder (S : Finset (Fin (4 * irDim 2 l))) (hS : S.Nonempty) (r : ℕ) :
      ∃ a : ℂ, Tendsto (fun N => A N S r) atTop (𝓝 a) := by
    rcases Nat.even_or_odd S.card with he | ho
    · have hp := Finset.card_pos.mpr hS
      have hc : 2 ≤ S.card := by obtain ⟨m, hm⟩ := he; omega
      exact gmt20NativeUVStepLog_coord_tendsto_of_endpointBounds α₁ α₂ β₁ β₂ Z hΔ hZ v g l hl
        V hV.continuous hV.even hf κ ε ρ hκ.le hε hρ (ENNReal.ofReal γ) B
        (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        hA hcut S ⟨hc, he⟩ r
    · exact ⟨0, tendsto_const_nhds.congr' ((hOdd S ho).mono fun N hN => (hN r).symm)⟩
  exact ⟨hBound,hOrder⟩

/-- The actual normalized native logarithm converges coefficientwise on
each fixed real period in the range `L ≥ max 1 w` of the fixed-width
tree estimates. The coupling radius is chosen before the period. -/
theorem gmt20NativeUVWidthGaussian_tendsto_coord
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ L : ℝ, max 1 w ≤ L → ∀ g : ℂ, ‖g‖ < R →
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := gmt20NativeUVWidthGaussian w hw
      ∀ S : Finset (Fin (4 * irDim 2 L)),
        Tendsto (fun N : ℤ => (basis _).coord S
          (logNormalized (gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2 v g L N)))
          atTop (𝓝 ((basis _).coord S (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L))) := by
  obtain ⟨R, hR, H⟩ := gmt20NativeUVWidthGaussian_projectedSeriesControl
    α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  refine ⟨R,hR,?_⟩
  intro L hL g hg P v
  exact gmt20NativeUVRestart_tendsto_coord_of_projectedSeries P gmt20ProjectNativeUVProfile 2 v g L
    (H L hL g hg).1 (H L hL g hg).2

/-- Every nonempty coordinate of the actual UV restart is the sum of the
limits of its retained connected coefficients in the same field units. -/
theorem gmt20NativeUVWidthGaussian_restart_coord_eq_tsum
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ L : ℝ, max 1 w ≤ L → ∀ g : ℂ, ‖g‖ < R →
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := gmt20NativeUVWidthGaussian w hw
      let A (N : ℤ) (S : Finset (Fin (4 * irDim 2 L))) (r : ℕ) :=
        (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
          (stepLogCoefficient (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N)
            (substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)) r))
      ∀ S, S.Nonempty →
        (basis _).coord S (gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L) =
          ∑' r, limUnder atTop (fun N => A N S r) := by
  obtain ⟨R, hR, H⟩ := gmt20NativeUVWidthGaussian_projectedSeriesControl
    α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  refine ⟨R,hR,?_⟩
  intro L hL g hg P v A S hS
  obtain ⟨hBound, hOrder⟩ := H L hL g hg
  have hSum (U : Finset (Fin (4 * irDim 2 L))) :
      ∀ᶠ N : ℤ in atTop, Summable fun r => ‖A N U r‖ := by
    obtain ⟨B, hB, h⟩ := hBound U
    exact h.mono fun N hN => hB.of_nonneg_of_le (fun r => norm_nonneg _) hN
  let W (N : ℤ) := gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2 v g L N
  have hLog : ∀ᶠ N : ℤ in atTop,
      (basis _).coord S (logNormalized (W N)) = ∑' r, A N S r := by
    filter_upwards [Filter.eventually_all.mpr hSum] with N hN
    exact (gmt20NativeUVLog_eq_projectedSeries_of_summable
      P gmt20ProjectNativeUVProfile 2 v g L N hN).2 S hS
  have hLim (r : ℕ) : Tendsto (fun N => A N S r) atTop (𝓝 (limUnder atTop fun N => A N S r)) := by
    obtain ⟨a, ha⟩ := hOrder S hS r
    rwa [ha.limUnder_eq]
  obtain ⟨B, hB, h⟩ := hBound S
  have hConv := (tendsto_tsum_of_dominated_convergence hB hLim h).congr'
    (hLog.mono fun N hN => hN.symm)
  exact tendsto_nhds_unique
    (gmt20NativeUVRestart_tendsto_coord_of_projectedSeries P gmt20ProjectNativeUVProfile 2 v g L
      hBound hOrder S) hConv

private theorem twoPointKernel_tendsto_of_coord
    (c L : ℝ) (V : ℤ → Alg (irDim c L)) (W : Alg (irDim c L))
    (hV : ∀ S, Tendsto (fun N => (basis _).coord S (V N)) atTop (𝓝 ((basis _).coord S W)))
    (n : ℤ × ℤ) (w : ℤˣ) :
    Tendsto (fun N => twoPointKernel c L (V N) n w) atTop (𝓝 (twoPointKernel c L W n w)) := by
  classical
  by_cases hm : n ∈ irModes c L
  · let j := irEquiv c L (⟨n, hm⟩, w)
    simpa only [twoPointKernel, dite_eq_left hm, pairCoeff, Module.Basis.coord_apply, j] using
      ((hV {phiIdx j false, phiIdx j true}).neg.const_mul ((L : ℂ)^2))
  · simpa only [twoPointKernel, dite_eq_right hm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0))

/-- The inner UV limit commutes with the actual four-mode kinetic readout
at each fixed period covered by the coefficientwise theorem. -/
theorem gmt20NativeUVWidthGaussian_tendsto_grad_two
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∀ L : ℝ, max 1 w ≤ L → ∀ g : ℂ, ‖g‖ < R →
      let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
      let v := gmt20NativeUVWidthGaussian w hw
      let V (N : ℤ) := logNormalized (gmt20NativeUVWeight P gmt20ProjectNativeUVProfile 2 v g L N)
      let W := gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L
      Tendsto (fun N => ((finiteLocalValues 2 L (V N)).grad 1).2) atTop
        (𝓝 ((finiteLocalValues 2 L W).grad 1).2) := by
  obtain ⟨R, hR, H⟩ := gmt20NativeUVWidthGaussian_tendsto_coord α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  refine ⟨R, hR, ?_⟩
  intro L hL g hg P v V W
  have h (n : ℤ × ℤ) := twoPointKernel_tendsto_of_coord 2 L V W (H L hL g hg) n 1
  simpa only [finiteLocalValues] using
    (((h (0,0)).sub (h (0,-1))).add (h (-1,0)) |>.sub (h (-1,-1))).const_mul
      ((L : ℂ) / (4 * Real.pi))

/-- There are no radius-two modes on a period at most one. On those periods
the coefficientwise UV problem has only its scalar coordinate. -/
theorem gmt20UV_irModes_two_eq_empty_of_le_one {L : ℝ} (hL : 0 < L) (h₁ : L ≤ 1) :
    irModes 2 L = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  have ha : (1/2 : ℝ) ≤ |(n.1 : ℝ) + 1/2| := by
    by_cases h : 0 ≤ n.1
    · have h' : (0 : ℝ) ≤ n.1 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h' : (n.1 : ℝ) ≤ -1 := by exact_mod_cast (show n.1 ≤ -1 by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hc : 0 ≤ 2 * Real.pi / L := by positivity
  have hp : Real.pi ≤ Real.pi / L :=
    (le_div_iff₀ hL).2 (by nlinarith [Real.pi_pos])
  have hd : Real.pi / L ≤ |(adaptedMode L n).1| := by
    rw [adaptedMode, abs_mul, abs_of_nonneg hc]
    calc
      _ = (2 * Real.pi / L) * (1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hc
  have hπ : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  exact (not_lt_of_ge (hπ.trans (hp.trans (hd.trans (abs_fst_le_planeNorm _)))))
    (Finset.mem_filter.mp hn).2

end TiltedIsing.Impl.Reference

