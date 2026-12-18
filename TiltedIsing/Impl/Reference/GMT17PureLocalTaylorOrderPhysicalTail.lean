-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderMass
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNonlinearActivity
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityStep
import all TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import all TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
import all TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetLog
import TiltedIsing.Impl.Reference.GMT17PureLocalBBFValence
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTree
import Mathlib.Tactic

/-! # Absolute order sum in the physical Taylor norm

The connected part of an order-resolved shell has quadratic activity
after summing absolute coefficients over endpoint orders. The scale
normalization acts before the sum and the rooted cell areas cancel.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem siteMixedLogCoefficient_siteScaleBy {d r : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (f : Fin (2*d) → ℂ) (W : Fin (r+1) → Algebra d) :
    siteMixedLogCoefficient C (fun i => siteScaleBy f (W i)) =
      siteScaleBy f (siteMixedLogCoefficient
        (Matrix.of fun i j => f (siteBlackIndex i) * C i j * f (siteWhiteIndex j)) W) := by
  classical
  rw [siteScaleBy_eq_colourMap]
  simp only [siteMixedLogCoefficient, diagSub_map, map_smul]
  rw [gaussianCovarianceJointCumulant_map_external, referenceUV_covarianceCumulant_linear]
  have hC : (Matrix.of fun i j => ∑ a, ∑ b,
      (if i = a then f (siteBlackIndex i) else 0) * C a b *
        (if j = b then f (siteWhiteIndex j) else 0)) =
      Matrix.of (fun i j => f (siteBlackIndex i) * C i j * f (siteWhiteIndex j)) := by
    ext i j
    simp only [Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [hC]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem siteLogTotalOrderTail_normalized (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ)
    (z : ℂ) (W : ℕ → Algebra (taylorJetDim N)) (m : ℕ) :
    siteLogTotalOrderTail (P.normalizedTaylorJetCov c0 L N k z)
      (fun n => siteScaleBy (taylorJetGeneratorScale N k) (W n)) m =
    siteScaleBy (taylorJetGeneratorScale N k) (siteLogTotalOrderTail
      (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z)) W m) := by
  let f := taylorJetGeneratorScale N k
  let C := P.normalizedTaylorJetCov c0 L N k z
  have hC : (Matrix.of fun i j => f (siteBlackIndex i) * C i j * f (siteWhiteIndex j)) =
      siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z) := by
    ext p q
    simp only [Matrix.of_apply, f, C, normalizedTaylorJetCov, taylorJetGeneratorScale,
      genSite_siteBlackIndex, genSite_siteWhiteIndex, Complex.ofReal_inv]
    field_simp [(taylorJetFieldScale_pos k ((taylorJetEquiv N).symm p).2).ne',
      (taylorJetFieldScale_pos k ((taylorJetEquiv N).symm q).2).ne']
  simp only [siteLogTotalOrderTail, map_sum]
  exact Finset.sum_congr rfl fun u _ => by
    rw [siteMixedLogCoefficient_siteScaleBy, hC]

/-- The actual connected Taylor shell, resolved by endpoint order, has
a summed physical activity bounded by the square of its incoming budget.
The budget is on an even polynomial whose support coefficients dominate
the absolute order sums. The same constants serve every shell. -/
theorem taylorJetDiameterPhysicalActivity_totalOrderTail_le_of_supportMass
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 1 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ k : ℕ, ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ (Y : ℕ → Algebra (taylorJetDim N)) (M : Algebra (taylorJetDim N)),
        (∀ S, (monomialBasis (taylorJetDim N)).repr M S ≠ 0 → Even S.card) →
        (∀ S, (∑' n, ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (Y n) S‖) ≤
          ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr M S‖) →
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ M g ≤ ENNReal.ofReal (δ * (L/N)^2)) →
        ∀ g,
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          (∑' m, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ/8)
            (siteLogTotalOrderTail C Y m) g) ≤ ENNReal.ofReal (K * δ^2 * (L/N)^2) := by
  classical
  obtain ⟨κ₀, D, hκ₀, hD, hrow⟩ := P.normalizedTaylorJetCov_steiner_row_le c0 hc
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρmin := 16 * max 1 γ
  have hρmin : 1 ≤ ρmin := by dsimp [ρmin]; linarith [le_max_left 1 γ]
  refine ⟨2*κ₀, ρmin, by positivity, hρmin, ?_⟩
  intro κ hκ ρ hρ
  obtain ⟨a, ha, hlam, _, hreserve⟩ := dyadicValenceReserve γ ρ hρ
  let ε := a / (8 * D)
  let K := 8 * D / a
  refine ⟨ε, K, by dsimp [ε]; positivity, by dsimp [K]; positivity, ?_⟩
  intro z hz k L hL N hN hm Y M hMe hM δ hδ hδsmall hactivity g
  dsimp only
  let A := ((L / N) / (2 : ℝ)^k)^2
  let C := P.normalizedTaylorJetCov c0 L N k z
  let pos := taylorJetPosition L N k
  let ω := fun g g' => ENNReal.ofReal (referenceUV_steinerEdgeWeight κ₀ (pos g) (pos g'))
  let sw := taylorJetDiameterWeight L N k κ
  let f := taylorJetGeneratorScale N k
  let V := siteScaleBy f M
  have hA : 0 < A := by dsimp [A]; positivity
  have hline (g : Fin (2 * taylorJetDim N)) :
      (∑' g', 2 * genKernel C g g' * ω g g') ≤ ENNReal.ofReal (D / A) := by
    refine (hrow z hz k hL hN hm g).trans (le_of_eq ?_)
    congr 1
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hk : ((2 : ℝ)^k) ≠ 0 := by positivity
    dsimp [A]
    field_simp [hL.ne', hn, hk]
  have hscaled : TaylorJetWeightedRootedBound L N k ρ sw V δ :=
    (taylorJetWeightedRootedBound_iff_diameterActivity L N k κ ρ M δ).mpr hactivity
  let b (S : Finset (Fin (2*taylorJetDim N))) :=
    ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr V S‖ *
      (7 * ρ / 8 + max 1 γ)^S.card) * sw S
  have hmass (g : Fin (2 * taylorJetDim N)) :
      (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
        b S.1 * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤ ENNReal.ofReal (δ * A) := by
    refine (ENNReal.tsum_le_tsum fun S => ?_).trans (hscaled g)
    dsimp only [b]
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
    have hres := hreserve S.1
    simpa only [mul_right_comm, mul_assoc] using
      mul_le_mul' (a := ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr V S.1‖ * sw S.1)
        le_rfl hres
  have hVe S (hS : (monomialBasis (taylorJetDim N)).repr V S ≠ 0) : Even S.card := by
    apply hMe S
    intro he
    apply hS
    rw [← Module.Basis.coord_apply, show V = siteScaleBy f M from rfl, coord_siteScaleBy,
      Module.Basis.coord_apply, he, mul_zero]
  have hVM S : (∑' n, ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr (siteScaleBy f (Y n)) S‖) ≤
        ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr V S‖ := by
    simp only [← Module.Basis.coord_apply, V, coord_siteScaleBy, norm_mul,
      ENNReal.ofReal_mul (norm_nonneg _), ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (hM S)
  have hmono (U S : Finset (Fin (2*taylorJetDim N))) (_ : U.Nonempty) (hUS : U ⊆ S) :
      sw U ≤ sw S := by
    exact diameterWeight_mono L N k hκ.1.le U S hUS
  have hglue (r : ℕ) (τ : Fin (r+1) → Finset (Fin (2*taylorJetDim N)))
      (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2*taylorJetDim N))
      (hx : ∀ j, x j ∈ τ (firstTreeLabelledParent T j)) (hy : ∀ j, y j ∈ τ j.succ) :
      sw (Finset.univ.biUnion τ) ≤ (∏ i, sw (τ i)) * ∏ j, ω (x j) (y j) := by
    have hh := labelledTree_diameterWeight_le κ 1 hκ.1.le zero_le_one T
      (fun i => (τ i).image pos) (pos ∘ x) (pos ∘ y)
      (fun i => Finset.mem_image_of_mem pos (hx i)) (fun i => Finset.mem_image_of_mem pos (hy i))
    simp only [one_mul, Function.comp_apply] at hh
    unfold sw taylorJetDiameterWeight
    rw [Finset.biUnion_image]
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod fun j _ => ?_)
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerEdgeWeight
    calc
      _ ≤ Real.exp (2 * κ₀ * Real.sqrt (dist (pos (x j)) (pos (y j)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ.2 (Real.sqrt_nonneg _))
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _)
        (one_le_pow₀ (by linarith [dist_nonneg (x := pos (x j)) (y := pos (y j))]))
  have htail := tsum_pinned_siteLogTotalOrderTail_spatial_le C
    (P.normalizedTaylorJetGram c0 L N k z false) (P.normalizedTaylorJetGram c0 L N k z true)
    (P.normalizedTaylorJetCov_eq_inner c0 hL.ne' N k z)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz false)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz true)
    (fun n => siteScaleBy f (Y n)) V hVe hVM sw ω hmono hglue hlam ha hline b hmass (fun _ => le_rfl) g
  have hsmall : 4 * (D * δ / a) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * D)).mp hδsmall
    rw [← mul_div_assoc, div_le_iff₀ ha]
    linarith
  let s := ((2 : ℝ)^k)⁻¹
  simp only [taylorJetDiameterPhysicalActivity_eq_pinned, ← siteLogTotalOrderTail_normalized P c0,
    ENNReal.tsum_mul_left]
  have hbound := ofReal_tail_majorant_le A D δ a hA hD hδ ha hsmall
  calc
    _ ≤ ENNReal.ofReal ((s^2)⁻¹) * ENNReal.ofReal (A * (8*D/a) * δ^2) :=
      mul_le_mul' le_rfl (htail.trans (by simpa only [mul_assoc] using hbound))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [s,A,K]
      field_simp

end TiltedIsing.Impl.Reference.GMT20Parameters
