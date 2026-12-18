-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectVolume
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedDefectOrder
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import all TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import Mathlib.Tactic

/-! # Absolute summability of the common-grid vacuum defect -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem norm_emptyCoord_ιMulti_le {d m : ℕ} (e : Fin m → GeneratorSpace d) :
    ‖(monomialBasis d).coord ∅ (ExteriorAlgebra.ιMulti ℂ m e)‖ ≤ 1 := by
  cases m with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← algebraMapInv_eq_coord_empty, map_one, norm_one]
  | succ m =>
    rw [coord_ιMulti_eq_zero_of_card_ne e (by simp), norm_zero]
    exact zero_le_one

/-- The signed vacuum defect is absolutely summable under the
volume-normalized tree bound. The empty exterior support is
handled by rooting at an incoming support. -/
theorem summable_empty_taylorSupportDefectOrder_of_activity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ b K D : ℝ, 0 < b ∧ b ≤ cap ∧ 0 < K ∧ 0 < D ∧
      ∀ {L : ℝ} (_hL : 0 < L) {N : ℕ} (_hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ (v : Finset (Fin (2*taylorJetDim N)) → ℂ) {a η δ : ℝ},
        0 < a → 0 < η → 0 ≤ δ →
        let ℓ := L / (2 : ℝ)^k
        let X := fun g : Fin (2*taylorJetDim N) =>
          (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
        let mass S := ENNReal.ofReal ‖v S‖ *
          ENNReal.ofReal ((2 * max 1 ((taylorLiftGramBound P c0)^2))^S.card *
            Real.exp (2*b * Real.sqrt (Metric.diam
              (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))))
        (∀ g, (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
          (mass S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
            rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ*(ℓ/N)^2)) →
        4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a) < 1 →
        ∀ (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) →
          Fin (r+1) → ℝ × ℝ),
        Summable fun r => ‖(monomialBasis (taylorJetDim N)).coord ∅
          (P.taylorSupportDefectOrder c0 L N k z r v (anchor r))‖ := by
  obtain ⟨b,K,D,hb,hbc,hK,hD,hdef⟩ := P.taylorTupleLiftDefect_series_le_of_activity c0 hc hcap hH
  refine ⟨b,K,D,hb,hbc,hK,hD,?_⟩
  intro L hL N hN k z hz hℓ hm v a η δ ha hη hδ ℓ X mass hmass hx anchor
  let p := (monomialBasis (taylorJetDim N)).coord ∅
  let f r := ‖p (P.taylorSupportDefectOrder c0 L N k z r v (anchor r))‖
  have hf := hdef hL hN k hz hℓ hm (fun S => ENNReal.ofReal ‖v S‖) p zero_le_one ha hη hδ
    hmass (fun _ _ _ => norm_emptyCoord_ιMulti_le _) anchor
  have hnorm : (∑' r, ENNReal.ofReal (f r) / ENNReal.ofReal ℓ ^ 2) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun r => ?_).trans_lt (hf.trans_lt ?_)
    · simp only [div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul' (P.ofReal_norm_taylorSupportDefectOrder_readout_le c0 L N k z r v
        (anchor r) p) le_rfl
    · apply lt_top_iff_ne_top.mpr
      have hp : 0 < ℓ := zero_lt_one.trans_le hℓ
      have hℓ₀ : ENNReal.ofReal ℓ ^ 2 ≠ 0 := pow_ne_zero _ (by simp [hp])
      have hden : (1 - 4 * (ENNReal.ofReal (D*δ) / ENNReal.ofReal a)) ≠ 0 := by
        intro h
        exact (not_le_of_gt hx) (tsub_eq_zero_iff_le.mp h)
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.div_ne_top ENNReal.ofReal_ne_top hℓ₀)) ENNReal.ofReal_ne_top))
        (ENNReal.inv_ne_top.mpr hden)
  have hfin : (∑' r, ENNReal.ofReal (f r)) ≠ ⊤ := by
    intro h
    simp_rw [div_eq_mul_inv] at hnorm
    rw [ENNReal.tsum_mul_right, h] at hnorm
    exact hnorm.ne (ENNReal.top_mul (ENNReal.inv_ne_zero.mpr (by simp)))
  simpa only [f, p, ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfin

end TiltedIsing.Impl.Reference.GMT20Parameters
