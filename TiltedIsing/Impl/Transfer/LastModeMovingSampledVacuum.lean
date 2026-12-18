-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumIncomingShell
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkCorrection
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkSeries
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumRemainder
import TiltedIsing.Impl.RG.CriticalFlowGridPrefixWinding
import TiltedIsing.Impl.RG.Elementary
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Vacuum increments on the sampled stopped history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem vacuumPrefixWeight_le (H c : ℝ) (hH : 0 ≤ H) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N V s₀ δ : ℝ), 0 < N → 0 ≤ V → V ≤ H * N ^ 2 →
      0 < s₀ → 0 ≤ δ → ∀ J : ℕ,
      V * ∑ j ∈ Finset.range J, δ * (s₀ * dyadicScale j) ^ 2 *
        Real.exp (-c * Real.sqrt (N * (s₀ * dyadicScale j))) ≤ C * δ := by
  obtain ⟨K, hK⟩ := eq_dyadic_source_sum 2 c (by norm_num) hc
  refine ⟨H * max 0 K, mul_nonneg hH (le_max_left _ _), ?_⟩
  intro N V s₀ δ hN hV hcap hs hδ J
  let R := N * s₀
  let f := dyadicSourceTerm 2 c R
  have hR : 0 ≤ R := mul_nonneg hN.le hs.le
  have hpow (j : ℕ) : dyadicWeight 2 j = (1 / 4 : ℝ) ^ j := by
    rw [dyadicWeight_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
    rw [show (2 : ℝ) * (j : ℝ) = ((2 * j : ℕ) : ℝ) by simp, Real.rpow_natCast,
      pow_mul, ← inv_pow]
    norm_num
  have hn (j : ℕ) : 0 ≤ f j := by dsimp [f, dyadicSourceTerm, dyadicWeight]; positivity
  have hsum : Summable f := by
    refine (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)).of_nonneg_of_le hn ?_
    intro j
    unfold f dyadicSourceTerm
    rw [hpow]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _)
  have hf (j : ℕ) : δ * (s₀ * dyadicScale j)^2 *
      Real.exp (-c * Real.sqrt (N * (s₀ * dyadicScale j))) = (δ * s₀ ^ 2) * f j := by
    have hw : dyadicScale j ^ 2 = dyadicWeight 2 j := by
      unfold dyadicScale dyadicWeight
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [show N * (s₀ * dyadicScale j) = dyadicScale j * R by dsimp [R]; ring]
    simp only [f, dyadicSourceTerm, mul_pow, hw]
    ring
  have htop := hK R hR
  rw [polyDecay_eq_rpow _ _ hR, Real.rpow_neg (by linarith : 0 ≤ 1 + R), Real.rpow_two,
    ← inv_pow] at htop
  have hfinite : (∑ j ∈ Finset.range J, f j) ≤ max 0 K * ((1 + R)⁻¹)^2 :=
    (hsum.sum_le_tsum _ (fun j _ => hn j)).trans
      (htop.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  have hratio : R * (1 + R)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  simp_rw [hf, ← Finset.mul_sum]
  calc
    _ ≤ (H * N ^ 2) * ((δ * s₀ ^ 2) * (max 0 K * ((1 + R)⁻¹)^2)) :=
      mul_le_mul hcap (mul_le_mul_of_nonneg_left hfinite (by positivity))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hn j)) (by positivity)
    _ = H * max 0 K * δ * (R * (1 + R)⁻¹)^2 := by dsimp [R]; ring
    _ ≤ H * max 0 K * δ := by
      apply mul_le_of_le_one_right (by positivity)
      exact pow_le_one₀ (mul_nonneg hR (inv_nonneg.mpr (by linarith))) hratio

set_option backward.isDefEq.respectTransparency false in
/-- Compare the vacuum logarithms of a sequence of balanced incoming charts
with the full planar vacuum density. Only the incoming bounds enter the
comparison, so the estimates also apply after a change of field units
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_vacuumRemainder_of_incomingChartBounds
    (κ b cstar Imax : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
    ∀ (Vcap stopCap rate : ℝ), 0 ≤ Vcap → 0 ≤ stopCap → 0 < rate →
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    ∀ (first : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (basis : InfraredTorusPeriodBasis Γ)
      (N : ℝ), 1 ≤ N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (basis.linear u)) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ (hτ : ∀ w z, ‖τ w z‖ = 1)
        (g : SourceRGNormalizedShells)
        (input : ℕ → JetKernel D.shell.p) (last : ℕ),
      let s j := infraredScale D.shell (first + j)
      let hs : ∀ j, 0 < s j := fun _ => div_pos D.shell.dStar.property (by positivity)
      ∀ (c₁ cΓ cGram Λ ρ M R B : ℝ) (hρ : 0 < ρ), 0 < cGram → 0 ≤ Λ →
      0 ≤ B → 0 ≤ M → Λ * M ≤ 1 → Λ * R ≤ 1 → cΓ ≤ cGram →
      4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 →
      (∀ j < last, cstar ≤ N * s j) →
      (∀ j < last, s j ≤ 1) →
      (∀ j < last, ‖jetAdaptedMomentumInverse D‖ * (4 * s j) < Real.pi) →
      (∀ j, SourceRGShellBounds D (first + j) κ c₁ cΓ (g j)) →
      let J j := finiteVolumeJetBBFUnitPairing Γ τ (g j) (s j) (cGram * s j)
      let G j := fun l m : JetLeg × (ℤ × ℤ) =>
        τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
          jetKernelOneStepUnitPairing (s j) cGram (sourceRGShellPairing D (g j)).value l m
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (L W : ℕ → JetLeg × Q[Γ] → E),
      (∀ j < last, ∀ l m, J j l m = ⟪L j l, W j m⟫_ℂ) →
      (∀ j < last, ∀ l, ‖L j l‖ ≤ 1) → (∀ j < last, ∀ m, ‖W j m‖ ≤ 1) →
      (∀ j l m, Summable (fun z =>
        ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) (s j) z)) →
      (∀ j l m, (∑' z, ‖G j (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight (κ + c) (s j) z) ≤ Λ / (s j) ^ 2) →
      (∀ j < last, ∀ l m, (∑' z, ‖J j (l, z) (m, 0)‖ *
        finiteVolumeJetBBFLineWeight Γ κ (s j) z) ≤ Λ / (s j) ^ 2) →
      let ρ' := (5 / 4 : ℝ) * ρ
      ∀ (hf : ∀ j < last, (input j).FiniteAt κ ρ (s j)),
      (∀ j, (input j).FiniteAt (κ + c) ρ (s j)) →
      (∀ j < last, (input j).FiniteAt (κ + c) ρ' (s j)) →
      (∀ j, ((input j).normAt (κ + c) ρ (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ' (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ (s j)).toReal +
        B * Real.exp (-rate * Real.sqrt (N * s j)) ≤ R) →
      let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
        (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
      let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
        (χ (α j.succ)).compAddMonoidHom Γ.subtype
      ∀ hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1,
      ∀ {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
        (outputMap : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (incoming : ℕ → FiniteVolumeJetChart Γ),
      (∀ j < last, WitnessGridChartBalanced (incoming j)) →
      (∀ j (hj : j < last), ‖incoming j -
        (input j).periodizedChart Γ phase hphase κ ρ (s j) hκ.le hρ (hs j) (hf j hj)‖ ≤
          B * Real.exp (-rate * Real.sqrt (N * s j))) →
      let V : ℝ := Fintype.card Q[Γ]
      V ≤ Vcap * N ^ 2 → N ≤ d →
      let torus j r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
        (finiteVolumeBBFGridCovariance Γ τ grid (g j)) (outputMap j)
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j) (incoming j)) r)
      let planar j r := witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
      let density j := ∑' r, planar j r
      let W := max (250 * (K * c₁ / cGram)) 2
      (∀ j < last, Summable (fun r => ‖torus j r‖)) ∧
      (∀ j, Summable (fun r => ‖planar j r‖)) ∧
      Summable (fun j => ‖density j‖) ∧
      ‖∑' j, density j‖ ≤ (8 / 3) * (s 0) ^ 2 * M ∧
      ‖(∑ j ∈ Finset.range last, ∑' r, torus j r) -
          (V : ℂ) * (∑ j ∈ Finset.range last, density j)‖ ≤ C * (2 * (B + M * (W + 1))) ∧
      (N * s last ≤ stopCap →
        ‖(∑ j ∈ Finset.range last, ∑' r, torus j r) - (V : ℂ) * (∑' j, density j)‖ ≤
          C * (2 * (B + M * (W + 1)))) := by
  obtain ⟨K, c, hK, hc, hcle, hvac⟩ :=
    witnessLastMode_incomingVacuumShell_bound_of_chartError κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro Vcap stopCap rate hVcap hstopCap hrate
  let wind := c * Real.sqrt (b / (4 * Real.sqrt 2))
  let decay := min rate (min wind (Real.log (5 / 4 : ℝ)))
  have hwind : 0 < wind := by dsimp [wind]; positivity
  have hdecay : 0 < decay :=
    lt_min hrate (lt_min hwind (Real.log_pos (by norm_num)))
  obtain ⟨C, hC, hrem⟩ :=
    witnessLastMode_vacuumRemainder_le_of_shellBounds Vcap stopCap decay hVcap hstopCap hdecay
  obtain ⟨Cp, hCp, hprefixSum⟩ := vacuumPrefixWeight_le Vcap decay hVcap hdecay
  refine ⟨C + Cp, by positivity, ?_⟩
  intro D hD first Γ inst basis N hN hshape θ hθ τ hτ g input last s hs
    c₁ cΓ cGram Λ ρ M R B hρ hGram hΛ hB hM hsmall hR hcost hreserve hstop hscale₁ hrad hS J G
    E instE inner L W hJ hL hW hsum hline hquot ρ' hf hb0 hb1 hmass0 hmass1 hmargin
    χ phase hphase d m grid site outputMap incoming hincoming hprefix V hVcapN hd
    torus planar density factor
  have hv (j : ℕ) (hj : j < last) :
      Summable (fun r => ‖torus j r‖) ∧
      ‖(∑' r, torus j r) - (V : ℂ) * density j‖ ≤ V * ((2 * (B + M * (factor + 1))) *
        (s j) ^ 2 * Real.exp (-decay * Real.sqrt (N * s j)) ) := by
    let u := (input j).periodizedChart Γ phase hphase κ ρ (s j) hκ.le hρ (hs j) (hf j hj)
    have herr : ‖incoming j - u‖ ≤ B * Real.exp (-rate * Real.sqrt (N * s j)) :=
      hprefix j hj
    have hnorm : ‖u‖ ≤ ((input j).normAt (κ + c) ρ (s j)).toReal := by
      have hchart := ((input j).periodizedChart_norm_le Γ phase hphase κ ρ (s j)
        hκ.le hρ (hs j) (hf j hj)).2
      have hmono := (input j).normAt_le_of_spatialWeight_le (ρ := ρ) (hs j).le
        (show κ ≤ κ + c by linarith)
      have h := ENNReal.toReal_mono (hb0 j).ne (hchart.trans hmono)
      rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h
      exact h
    have hball : Λ * (‖u‖ + ‖incoming j - u‖) ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((add_le_add hnorm herr).trans (hmargin j hj)) hΛ).trans hR
    have hdecode := witnessGridChartBalanced_iff_decode Γ κ ρ (s j) hρ (hs j)
    have hub := witnessGridChart_periodizedChart_balanced (input j) Γ phase hphase κ ρ
      (s j) hκ.le hρ (hs j) (hf j hj)
    have hρ' : ρ ≤ ρ' := by dsimp only [ρ']; linarith
    obtain ⟨ht, hp, hm, herror⟩ :=
      hvac D hD Γ basis N (zero_lt_one.trans_le hN) hshape θ hθ (first + j) c₁ cΓ cGram (g j) (hrad j hj) (hS j)
        hcost (hstop j hj) (L j) (W j) (hJ j hj) (hL j hj) (hW j hj) Λ hΛ
        (hsum j) (hline j) ρ hρ hGram hreserve grid site (outputMap j)
        (input j) (hb0 j) (hf j hj) (hs j) ρ' hρ' (hb1 j hj) M hM hsmall
        (hmass0 j) (hmass1 j hj) hphase (incoming j) hball (hquot j hj)
        ((hdecode u).mp hub) ((hdecode _).mp (hincoming j hj))
    change Summable (fun r => ‖torus j (r + 1)‖) at ht
    have hzero : torus j 0 = 0 := by
      simp [torus, finiteVolumeBBFGridLogCoefficient, firstSourceOrdinaryLogCoefficient]
    have hfull : Summable (fun r => ‖torus j r‖) := (summable_nat_add_iff 1).mp ht
    have hshift : (∑' r, torus j (r + 1)) = ∑' r, torus j r := by
      simpa only [Finset.sum_range_one, hzero, zero_add, add_comm 1] using
        hfull.of_norm.sum_add_tsum_nat_add 1
    refine ⟨hfull, ?_⟩
    change ‖(∑' r, torus j (r + 1)) - (V : ℂ) * ∑' r, planar j r‖ ≤ _ at herror
    rw [hshift] at herror
    have hr : ρ / ρ' = 4 / 5 := by dsimp only [ρ']; field_simp
    rw [hr] at herror
    let e := Real.exp (-decay * Real.sqrt (N * s j))
    have he (a : ℝ) (ha : decay ≤ a) : Real.exp (-a * Real.sqrt (N * s j)) ≤ e := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _))
    have hwr : Real.exp (-c * Real.sqrt (s j * (b * N / (4 * Real.sqrt 2)))) ≤ e := by
      rw [show s j * (b * N / (4 * Real.sqrt 2)) = (b / (4 * Real.sqrt 2)) * (N * s j) by ring,
        Real.sqrt_mul (by positivity : 0 ≤ b / (4 * Real.sqrt 2)), neg_mul, ← mul_assoc, ← neg_mul]
      exact he wind ((min_le_right _ _).trans (min_le_left _ _))
    have hdr : (4 / 5 : ℝ) ^ (2 * d + 2) ≤ e :=
      (finiteVolumeBBFGrid_degreeReserve_le_winding d N (s j) hN hd (hs j).le
        (hscale₁ j hj)).trans (he _ ((min_le_right _ _).trans (min_le_right _ _)))
    have hpr : ‖incoming j - u‖ ≤ B * e :=
      herr.trans (mul_le_mul_of_nonneg_left (he rate (min_le_left _ _)) hB)
    have hfac : 0 ≤ factor := zero_le_two.trans (le_max_right _ _)
    have hV : 0 ≤ V := Nat.cast_nonneg _
    refine herror.trans ?_
    calc
      _ ≤ (2 * V) * ((s j)^2 * (B * e + M * (factor * e + e))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hpr
            (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hwr hfac) hdr) hM))
            (sq_nonneg _)) (mul_nonneg (by norm_num) hV)
      _ = _ := by dsimp only [e]; ring
  have hGnorm (j : ℕ) (l m : JetLeg) (z : ℤ × ℤ) :
      ‖G j (l, z) (m, 0)‖ =
        ‖jetKernelOneStepUnitPairing (s j) cGram (sourceRGShellPairing D (g j)).value
          (l, z) (m, 0)‖ := by
    simp only [G, norm_mul, hτ, one_mul]
  obtain ⟨hp, hbulk, hbulkSum⟩ := witnessLastMode_bulkVacuumSeries_of_inputBounds D first g input
    κ (κ + c) ρ c₁ cΓ cGram Λ M (add_nonneg hκ.le hc.le) hρ hΛ hM hsmall hcost hreserve
    hS hb0 hmass0 (fun j l m => by simpa only [hGnorm] using hsum j l m)
      (fun j l m => by simpa only [hGnorm] using hline j l m)
  let δ := 2 * (B + M * (factor + 1))
  have hfactor : 0 ≤ factor := zero_le_two.trans (le_max_right _ _)
  have hδM : 2 * M ≤ δ := by dsimp only [δ]; nlinarith [mul_nonneg hM hfactor]
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ 2 * M).trans hδM
  have hscaleDiv (j : ℕ) : s j = s 0 / (2 : ℝ) ^ j := by
    simp only [s, infraredScale, pow_add, pow_zero, mul_one, div_div]
  have hscale (j : ℕ) : s j = s 0 * dyadicScale j := by
    rw [dyadicScale_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
    rw [hscaleDiv, div_eq_mul_inv]
  have hmajor (j : ℕ) : ‖density j‖ ≤ (2 * (s 0) ^ 2 * M) * (1 / 4 : ℝ) ^ j := by
    refine (hbulk j).trans_eq ?_
    change 2 * ((s j) ^ 2 * M) = _
    rw [hscaleDiv]
    rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul, div_eq_mul_inv, ← inv_pow]
    norm_num
    ring
  have hmajorSum : Summable (fun j : ℕ =>
      (2 * (s 0) ^ 2 * M) * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hdensity : ‖∑' j, density j‖ ≤ (8 / 3) * (s 0) ^ 2 * M := by
    refine (norm_tsum_le_tsum_norm hbulkSum).trans
      ((hbulkSum.tsum_le_tsum hmajor hmajorSum).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)]
    ring
  refine ⟨fun j hj => (hv j hj).1, hp, hbulkSum, hdensity, ?_, ?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hlocal := Finset.sum_le_sum (fun j hj => (hv j (Finset.mem_range.mp hj)).2)
    refine hlocal.trans ?_
    rw [← Finset.mul_sum]
    have heq :
        (∑ j ∈ Finset.range last, δ * (s j)^2 * Real.exp (-decay * Real.sqrt (N * s j))) =
          ∑ j ∈ Finset.range last, δ * (s 0 * dyadicScale j)^2 *
            Real.exp (-decay * Real.sqrt (N * (s 0 * dyadicScale j))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hscale j]
    rw [heq]
    have hsum := hprefixSum N V (s 0) δ (zero_lt_one.trans_le hN) (Nat.cast_nonneg _)
      hVcapN (hs 0) hδ last
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hδ)
  intro hlast
  have hlast' : N * (s 0 * dyadicScale last) ≤ stopCap := by
    rwa [← hscale]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp) hδ)
  apply hrem N V (s 0) δ (zero_lt_one.trans_le hN) (Nat.cast_nonneg _)
    hVcapN (hs 0) hδ last hlast' (fun j => ∑' r, torus j r) density hbulkSum
  · intro j hj
    rw [← hscale]
    exact (hv j hj).2
  · intro j
    rw [← hscale]
    exact (hbulk j).trans (by
      calc
        _ = (2 * M) * (s j)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hδM (sq_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- Sum the scalar logarithms of the sampled stopped history relative to
the planar incoming kernels. The winding bound compares the incoming
chart, with its kinetic correction, to the periodized incoming kernel.
The scalar at each step is the one in the exact stopped readout, and
the planar tail contributes to the same remainder (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The constants are uniform over all dispersions with the given common
bound on the inverse adapted coordinate map. Set `first = 1` for the
absorbed shells after the bare annulus. -/
theorem lastMode_sampledVacuumRemainder_of_incomingBounds
    (κ b cstar Imax : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
    ∀ (Vcap stopCap rate : ℝ), 0 ≤ Vcap → 0 ≤ stopCap → 0 < rate →
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    ∀ (first : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (basis : InfraredTorusPeriodBasis Γ)
      (N : ℝ), 1 ≤ N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (basis.linear u)) →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      ∀ (hτ : ∀ w z, ‖τ w z‖ = 1)
        (g : SourceRGNormalizedShells) (ζ : ℕ → ℂ)
        (input : ℕ → JetKernel D.shell.p) (last : ℕ),
      let s j := infraredScale D.shell (first + j)
      let hs : ∀ j, 0 < s j := fun _ => div_pos D.shell.dStar.property (by positivity)
      ∀ (c₁ cΓ cGram Λ ρ M R B : ℝ) (hρ : 0 < ρ), 0 < cGram → 0 ≤ Λ →
      0 ≤ B → 0 ≤ M → Λ * M ≤ 1 → Λ * R ≤ 1 → cΓ ≤ cGram →
      4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 →
      (∀ j < last, cstar ≤ N * s j) →
      (∀ j < last, s j ≤ 1) →
      (∀ j < last, ‖jetAdaptedMomentumInverse D‖ * (4 * s j) < Real.pi) →
      (∀ j, SourceRGShellBounds D (first + j) κ c₁ cΓ (g j)) →
      let J j := finiteVolumeJetBBFUnitPairing Γ τ (g j) (s j) (cGram * s j)
      let G j := fun l m : JetLeg × (ℤ × ℤ) =>
        τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
          jetKernelOneStepUnitPairing (s j) cGram (sourceRGShellPairing D (g j)).value l m
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (L W : ℕ → JetLeg × Q[Γ] → E),
      (∀ j < last, ∀ l m, J j l m = ⟪L j l, W j m⟫_ℂ) →
      (∀ j < last, ∀ l, ‖L j l‖ ≤ 1) → (∀ j < last, ∀ m, ‖W j m‖ ≤ 1) →
      (∀ j l m, Summable (fun z =>
        ‖G j (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) (s j) z)) →
      (∀ j l m, (∑' z, ‖G j (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight (κ + c) (s j) z) ≤ Λ / (s j) ^ 2) →
      (∀ j < last, ∀ l m, (∑' z, ‖J j (l, z) (m, 0)‖ *
        finiteVolumeJetBBFLineWeight Γ κ (s j) z) ≤ Λ / (s j) ^ 2) →
      let ρ' := (5 / 4 : ℝ) * ρ
      ∀ (hf : ∀ j < last, (input j).FiniteAt κ ρ (s j)),
      (∀ j, (input j).FiniteAt (κ + c) ρ (s j)) →
      (∀ j < last, (input j).FiniteAt (κ + c) ρ' (s j)) →
      (∀ j, ((input j).normAt (κ + c) ρ (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ' (s j)).toReal ≤ M) →
      (∀ j < last, ((input j).normAt (κ + c) ρ (s j)).toReal +
        B * Real.exp (-rate * Real.sqrt (N * s j)) ≤ R) →
      let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
        (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
      let phase := fun (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) =>
        (χ (α j.succ)).compAddMonoidHom Γ.subtype
      ∀ hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1,
      ∀ {d m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (site : Fin m ≃ FiniteVolumeBBFGridLeg Γ)
        (t : ℕ → ℂ) (A shift : ℕ → FiniteVolumeJetChart Γ)
        (U₀ : FiniteVolumeJetChart Γ),
      WitnessGridChartBalanced U₀ →
      (∀ j < last, WitnessGridChartBalanced (A j)) →
      (∀ j < last, WitnessGridChartBalanced (shift j)) →
      let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s (fun _ => cGram) hρ hs ζ A shift U₀
      (∀ j (hj : j < last), ‖U j + A j -
        (input j).periodizedChart Γ phase hphase κ ρ (s j) hκ.le hρ (hs j) (hf j hj)‖ ≤
          B * Real.exp (-rate * Real.sqrt (N * s j))) →
      (∀ j < last, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (g j)
        κ ρ (s j) cGram hρ (hs j) (ζ j) (U j + A j) r‖)) →
      let V : ℝ := Fintype.card Q[Γ]
      V ≤ Vcap * N ^ 2 → N ≤ d →
      let torus j r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
        (finiteVolumeBBFGridCovariance Γ τ grid (g j)) (t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
        (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ (s j) (U j + A j)) r)
      let planar j r := witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
      let density j := ∑' r, planar j r
      let W := max (250 * (K * c₁ / cGram)) 2
      (∀ j < last, Summable (fun r => ‖torus j r‖)) ∧
      (∀ j, Summable (fun r => ‖planar j r‖)) ∧
      Summable (fun j => ‖density j‖) ∧
      ‖∑' j, density j‖ ≤ (8 / 3) * (s 0) ^ 2 * M ∧
      ‖(∑ j ∈ Finset.range last, ∑' r, torus j r) -
          (V : ℂ) * (∑ j ∈ Finset.range last, density j)‖ ≤ C * (2 * (B + M * (W + 1))) ∧
      (N * s last ≤ stopCap →
        ‖(∑ j ∈ Finset.range last, ∑' r, torus j r) - (V : ℂ) * (∑' j, density j)‖ ≤
          C * (2 * (B + M * (W + 1)))) := by
  obtain ⟨K, c, hK, hc, hcle, hVac⟩ :=
    lastMode_vacuumRemainder_of_incomingChartBounds κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro Vcap stopCap rate hVcap hstopCap hrate
  obtain ⟨C, hC, hVac⟩ := hVac Vcap stopCap rate hVcap hstopCap hrate
  refine ⟨C, hC, ?_⟩
  intro D hD first Γ inst basis N hN hshape θ hθ τ hτ g ζ input last s hs
    c₁ cΓ cGram Λ ρ M R B hρ hGram hΛ hB hM hsmall hR hcost hreserve hstop hscale₁ hrad hS J G
    E instE inner L W hJ hL hW hsum hline hquot ρ' hf hb0 hb1 hmass0 hmass1 hmargin
    χ phase hphase d m grid site t A shift U₀ hU₀ hA hshift U hprefix horders V hVcapN hd
  have hU (j : ℕ) (hj : j ≤ last) : WitnessGridChartBalanced (U j) := by
    induction j with
    | zero => exact hU₀
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      exact (witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j)) _
        (witnessGridChart_step_balanced Γ d τ (g j) κ ρ (s j) cGram hρ (hs j) (ζ j)
          (U j + A j) ((ih hj'.le).add (hA j hj')) (horders j hj').of_norm)).add (hshift j hj')
  exact hVac D hD first Γ basis N hN hshape θ hθ hτ g input last
    c₁ cΓ cGram Λ ρ M R B hρ hGram hΛ hB hM hsmall hR hcost hreserve hstop hscale₁ hrad hS
    L W hJ hL hW hsum hline hquot hf hb0 hb1 hmass0 hmass1 hmargin hphase grid site (fun j => t j • LinearMap.id)
    (fun j => U j + A j) (fun j hj => (hU j hj.le).add (hA j hj)) hprefix hVcapN hd

end TiltedIsing.Impl.Transfer
