-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeSectors
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWeightedReadout
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeSectors
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNormalizedSlope
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import Mathlib.Tactic

/-! # Uniform bound on the physical anchored second slope

The inverse field scaling of the dimensionless slope test restores
the engineering weights of the physical activity. Summing the rooted
activity cancels the remaining inverse volume.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- The physical slope of the ordered local branch costs a uniform
constant times its input activity. This is the bound for deriving the
scalar ratio on a fixed coupling interval from quadratic activities. -/
theorem norm_averagedOrderedLocal_secondSlope_le_of_spatialActivity {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (w : ℤˣ) {ρ δ : ℝ}, 1 ≤ ρ → 0 ≤ δ →
      ∀ Y : Algebra (taylorJetDim N),
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
      ‖finiteSecondSlope c0 L w (taylorGridAverage c0 L N
        (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true Y)))‖ ≤
      C * δ := by
  obtain ⟨C,hC,hB⟩ := norm_normalizedTaylorSlopeReadout_basis_le hκ
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  refine ⟨C * D, mul_pos hC (by dsimp [D]; positivity), ?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k w ρ δ hρ hδ Y hY
  classical
  let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank true
  let A := (averagedSlope c0 L N w).comp R
  let B := normalizedTaylorSlopeReadout c0 L N k taylorTrimLegLexRank w
  let s := ((2 : ℝ)^k)⁻¹
  let b := monomialBasis (taylorJetDim N)
  let order (g : Fin (2*taylorJetDim N)) := taylorJetDegree ((taylorJetEquiv N).symm (genSite g)).2
  let fieldScale (g : Fin (2*taylorJetDim N)) := taylorJetGeneratorScale N k g
  have hs : 0 < s := by dsimp [s]; positivity
  have hfieldScale (g : Fin (2*taylorJetDim N)) : ‖fieldScale g‖ = Real.sqrt s * s ^ order g := by
    change ‖((Real.sqrt s * s ^ order g : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hprod (S : Finset (Fin (2*taylorJetDim N))) :
      (∏ g ∈ S, ‖fieldScale g‖) = s ^ ((S.card : ℝ) / 2) * s ^ (∑ i ∈ S, order i) := by
    simp only [hfieldScale, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le,
      show (1 / (2 : ℝ)) * S.card = (S.card : ℝ) / 2 by ring]
  have hrel (S : Finset (Fin (2*taylorJetDim N))) :
      (∏ g ∈ S, ‖fieldScale g‖) * ‖B (b S)‖ = (L*s)^2 * ‖A (b S)‖ := by
    have hn : (∏ g ∈ S, ‖fieldScale g‖) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hfieldScale]
      positivity
    have hscale : ‖B (b S)‖ = (L*s)^2 * (∏ g ∈ S, ‖fieldScale g‖)⁻¹ * ‖A (b S)‖ := by
      simp only [B, normalizedTaylorSlopeReadout, LinearMap.smul_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, b, siteScaleBy_monomial, map_smul, smul_eq_mul, A, R, averagedSlope]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_prod]
      simp only [fieldScale, norm_inv, Finset.prod_inv_distrib, s, div_eq_mul_inv]
      ring
    rw [hscale]
    field_simp <;> ring
  have hzero : A (b ∅) = 0 := by
    have h := hrel (∅ : Finset (Fin (2*taylorJetDim N)))
    rw [show B (b ∅) = 0 from normalizedTaylorSlopeReadout_basis_eq_zero_of_card_ne_two
      c0 hL hN hgrid k taylorTrimLegLexRank w ∅ (by simp), norm_zero, mul_zero] at h
    exact norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by positivity))
  change ‖A Y‖ ≤ _
  refine taylorJet_totalReadout_le_of_spatialActivity hL hN k hρ hδ hC.le Y hY A hzero ?_
  intro S _ _
  let E := Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
    Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))))
  have hb := hB c0 hL hN hgrid h00 h10 h01 h11 k S w
  change ‖B (b S)‖ ≤ C * E at hb
  have hnonneg : 0 ≤ ∏ g ∈ S, ‖fieldScale g‖ := Finset.prod_nonneg fun g _ => norm_nonneg (fieldScale g)
  have hm := mul_le_mul_of_nonneg_left hb hnonneg
  rw [hrel, hprod] at hm
  have hD : 0 < (L*s)^2 := by positivity
  have hm := (le_div_iff₀ hD).mpr (by simpa only [mul_comm ((L*s)^2)] using hm)
  dsimp only
  rw [taylorJetDiameterWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change ‖A (b S)‖ ≤ C / L^2 *
    (s ^ ((S.card : ℝ) / 2 - 2) * s ^ (∑ i ∈ S, order i) * E)
  refine hm.trans_eq ?_
  rw [Real.rpow_sub hs, Real.rpow_two]
  field_simp [hL.ne', hs.ne'] <;> ring

end TiltedIsing.Impl.Reference.GMT20Parameters
