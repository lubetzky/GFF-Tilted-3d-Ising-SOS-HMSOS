-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorVacuumDefectSeries
import Mathlib.Tactic

/-! # Common-grid planar comparison in the normalized diameter norm

The strong incoming activity pays the spatial and valence reserves
used by both the vacuum and pinned shell bounds.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Small normalized input in the stronger diameter norm gives an
absolutely convergent planar logarithm and a uniform inverse-square
comparison with the torus logarithm in the weaker norm. -/
theorem planarLog_diameterActivity_le_of_small (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {κ ρ H : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) (hH : 0 ≤ H) :
    ∃ b R ε K : ℝ, 0 < b ∧ b ≤ κ ∧ 1 ≤ R ∧ 0 < ε ∧ 0 < K ∧
      ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ, ∀ {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ (Y : Algebra (taylorJetDim N)),
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        TaylorJetWeightedRootedBound L N k R (taylorJetDiameterWeight L N k κ) Y δ →
        ∀ (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) →
          Fin (r+1) → ℝ × ℝ),
        (∀ r U i, (U i).Nonempty → anchor r U i ∈ (U i).image (fun g =>
          (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position)) →
        let ℓ := L / (2 : ℝ)^k
        let m := monomialBasis (taylorJetDim N)
        let C := P.normalizedTaylorJetCov c0 L N k z
        let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z r Y (anchor r)
        (∀ S, Summable fun r => ‖m.coord S (siteLogCoefficient C Y r)‖) →
        (∀ S, Summable fun r => ‖m.coord S (Q r)‖) ∧
          ∀ g, pinnedWeightedActivity ρ (taylorJetDiameterWeight L N k b)
            (siteLogSum C Y - basisTsum m Q) g ≤ ENNReal.ofReal (K * δ / ℓ^2 * (ℓ/N)^2) := by
  classical
  have hcap : 0 < κ/3 := by positivity
  obtain ⟨b,K,D,hb,hbc,hK,hD,hpin⟩ :=
    P.taylorSupportDefectSeries_pinned_le_of_activity c0 hc hcap hH
  obtain ⟨bV,KV,DV,hbV,hbcV,hKV,hDV,hvac⟩ :=
    P.summable_empty_taylorSupportDefectOrder_of_activity c0 hc hcap hH
  let Γ := 2 * max 1 ((taylorLiftGramBound P c0)^2)
  let R := max 1 ((2*ρ * Γ) * Real.exp (1+1))
  let ε := min (1/(8*D)) (1/(8*DV))
  refine ⟨b/2,R,ε,8*K,half_pos hb,by linarith,le_max_left _ _,by dsimp [ε]; positivity,
    by positivity,?_⟩
  intro L hL N hN k z hz hℓ hm Y hY δ hδ hδε hmass anchor hanchor ℓ m C Q htorus
  let X := fun g : Fin (2*taylorJetDim N) =>
    (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
  let diam (S : Finset (Fin (2*taylorJetDim N))) :=
    Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
  let v := m.repr Y
  have hbase : 2*ρ * Γ * Real.exp (1+1) ≤ R := le_max_right _ _
  have hpinMass := P.taylorDefectMass_le_of_diameterBound c0 L N k Y
    (b := b) (η := 1) (zero_le_one.trans hρ) (by linarith) hbase hmass
  have hbaseV : 2*(1/2 : ℝ) * Γ * Real.exp (1+1) ≤ R := by
    refine le_trans ?_ hbase
    have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hΓ) (Real.exp_nonneg _)
  have hvacMass := P.taylorDefectMass_le_of_diameterBound c0 L N k Y
    (b := 4*bV/5) (ρ := 1/2) (η := 1) (by norm_num) (by linarith) hbaseV hmass
  have hratio (D' : ℝ) (hD' : 0 < D') (h : δ ≤ 1/(8*D')) :
      4 * (ENNReal.ofReal (D'*δ) / ENNReal.ofReal 1) ≤ ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_one, div_one, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    have hh := (le_div_iff₀ (by positivity : 0 < 8*D')).mp h
    linarith
  have hpinRatio := hratio D hD (hδε.trans (min_le_left _ _))
  have hvacRatio := (hratio DV hDV (hδε.trans (min_le_right _ _))).trans_lt
    (show ENNReal.ofReal (1/2 : ℝ) < 1 by norm_num)
  have hspatial : 2*(4*bV/5)+4*bV/5/2 = 2*bV := by ring
  have hEmpty :=
    hvac hL hN k hz hℓ hm v (a := 1) (η := 1) zero_lt_one zero_lt_one hδ
      (by simpa only [hspatial, show 2*(1/2 : ℝ) = 1 by norm_num, one_mul] using hvacMass)
      hvacRatio anchor
  have hPin g := (hpin hL hN k hz hℓ hm v (a := 1) (η := 1) hρ zero_lt_one zero_lt_one hδ
    hpinMass hpinRatio g anchor).1
  let weight := taylorJetDiameterWeight L N k (b/2)
  have hweight S : 1 ≤ weight S := by
    unfold weight
    rw [taylorJetDiameterWeight_eq_liftSite, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (half_pos hb).le (Real.sqrt_nonneg _)))
  have hℓp : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hEq : 2 * ((ENNReal.ofReal (1 + (1 : ℝ)⁻¹ + 2/1^2) *
      (ENNReal.ofReal K / ENNReal.ofReal ℓ ^ 2)) * ENNReal.ofReal (δ*(ℓ/N)^2)) =
      ENNReal.ofReal ((8*K) * δ / ℓ^2 * (ℓ/N)^2) := by
    rw [← ENNReal.ofReal_pow hℓp.le, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hℓp),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ 1 + (1 : ℝ)⁻¹ + 2/1^2),
      ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  refine P.planarLog_activity_le_of_defectSeries c0 L N k z Y hY anchor hanchor hρ weight hweight
    ENNReal.ofReal_ne_top htorus hEmpty fun g => ?_
  rw [← hEq]
  have hw : weight = fun S => ENNReal.ofReal (Real.exp ((b/2) * diam S)) :=
    funext fun S => taylorJetDiameterWeight_eq_liftSite L N k (b/2) S
  rw [hw]
  exact hPin g

end TiltedIsing.Impl.Reference.GMT20Parameters
