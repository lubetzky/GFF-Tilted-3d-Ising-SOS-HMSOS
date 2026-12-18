-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarComparison
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedStepBound
import Mathlib.Tactic

/-! # Transport of the normalized shell comparison through localization -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- Diagonal field scaling intertwines the full connected shell
logarithms, with the covariance rescaled by the inverse field factors. -/
theorem siteLogSum_normalizedTaylorJet (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ)
    (Y : Algebra (taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let f := taylorJetGeneratorScale N k
    siteLogSum (P.normalizedTaylorJetCov c0 L N k z) (siteScaleBy f Y) =
      siteScaleBy f (siteLogSum C Y) := by
  intro C f
  let b := monomialBasis (taylorJetDim N)
  apply b.ext_elem
  intro S
  change (monomialBasis (taylorJetDim N)).coord S
    (siteLogSum (P.normalizedTaylorJetCov c0 L N k z) (siteScaleBy (taylorJetGeneratorScale N k) Y)) =
      (monomialBasis (taylorJetDim N)).coord S (siteScaleBy (taylorJetGeneratorScale N k) (siteLogSum C Y))
  simp only [siteLogSum, coord_basisTsum, P.siteLogCoefficient_normalizedTaylorJet c0 L N k z Y,
    coord_siteScaleBy]
  rw [tsum_mul_left]

private theorem siteScaleBy_inv_cancel {d : ℕ} (f : Fin (2*d) → ℂ)
    (hf : ∀ i, f i ≠ 0) (Y : Algebra d) :
    siteScaleBy f (siteScaleBy (fun i => (f i)⁻¹) Y) = Y := by
  let b := monomialBasis d
  apply b.ext_elem
  intro S
  change b.coord S (siteScaleBy f (siteScaleBy (fun i => (f i)⁻¹) Y)) = b.coord S Y
  rw [coord_siteScaleBy, coord_siteScaleBy, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [mul_inv_cancel₀ (hf _), Finset.prod_const_one, one_mul, b]

/-- A normalized pinned difference of two shell logarithms keeps its
inverse-square period factor under ordered trimming and grid averaging.
The second logarithm is supplied in normalized field units. -/
theorem taylorJetDiameterPhysicalActivity_trimPlanarDefect_le_of_pinned
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∃ B : ℝ, 0 < B ∧
      ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
        (L / (2 : ℝ)^(k+1)) / N ≤ H →
        ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 →
        ∀ (T Q : Algebra (taylorJetDim N)) {E : ℝ}, 0 ≤ E →
        let ℓ := L / (2 : ℝ)^k
        let f := taylorJetGeneratorScale N k
        let U := T - siteScaleBy (fun i => (f i)⁻¹) Q
        (∀ g, pinnedWeightedActivity (7*ρ/8) (taylorJetDiameterWeight L N k κ)
          (siteScaleBy f T - Q) g ≤ ENNReal.ofReal (E / ℓ^2 * (ℓ/N)^2)) →
        ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
          (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
            (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false U))) g ≤
          ENNReal.ofReal (B * E / ℓ^2 * (L/N)^2) := by
  obtain ⟨κmax,hκmax,htrim⟩ := taylorJetDiameterPhysicalActivity_trimOrdered_le c0 hc H hH
  refine ⟨κmax,hκmax,fun κ hκ => ?_⟩
  obtain ⟨B,hB,htrim⟩ := htrim κ hκ
  refine ⟨B,hB,?_⟩
  intro k L hL N hN hm ρ hρ ζ hζ T Q E hE ℓ f U hpin g
  have hf (i) : f i ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (taylorJetFieldScale_pos k
      ((taylorJetEquiv N).symm (genSite i)).2).ne'
  have hs : siteScaleBy f U = siteScaleBy f T - Q := by
    dsimp only [U]
    rw [map_sub, siteScaleBy_inv_cancel f hf]
  let δ := E / ℓ^2 * (L/N)^2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hU i : taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) U i ≤ ENNReal.ofReal δ := by
    rw [taylorJetDiameterPhysicalActivity_eq_pinned, hs]
    refine (mul_le_mul' le_rfl (hpin i)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show ℓ / N = (L / N) / (2 : ℝ)^k by dsimp only [ℓ]; rw [div_right_comm]]
    dsimp only [δ]
    rw [div_pow, inv_pow]
    field_simp
  apply taylorJetDiameterPhysicalActivity_gridAverage_le L hN
  intro i
  exact (htrim k hL taylorTrimLegLexRank hN hm hρ ζ hζ U δ hδ hU i).trans_eq
    (by congr 1; dsimp only [δ]; ring)

end TiltedIsing.Impl.Reference.GMT20Parameters
