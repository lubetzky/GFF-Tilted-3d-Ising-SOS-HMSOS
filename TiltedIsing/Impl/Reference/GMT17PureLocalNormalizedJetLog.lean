-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries

/-! # Exact normalization of the derivative-site logarithm

The same generator scaling that controls the rooted activity pulls out
of the signed connected coefficients. In particular the scalar coefficient
is identical before and after putting the input into scale units.
-/

public section

open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Field scale attached to a generator in either color. -/
@[expose] noncomputable def taylorJetGeneratorScale (N k : ℕ)
    (g : Fin (2 * taylorJetDim N)) : ℂ :=
  taylorJetFieldScale k ((taylorJetEquiv N).symm (genSite g)).2

private theorem genSite_siteBlackIndex {D : ℕ} (p : Fin D) :
    genSite (siteBlackIndex p) = p := by
  ext
  simp [genSite, siteBlackIndex, p.isLt]

private theorem genSite_siteWhiteIndex {D : ℕ} (p : Fin D) :
    genSite (siteWhiteIndex p) = p := by
  ext
  simp [genSite, siteWhiteIndex]

/-- Exact signed connected coefficient after changing both the interaction
and the covariance to dimensionless units. -/
theorem siteLogCoefficient_normalizedTaylorJet (L : ℝ) (N k : ℕ) (z : ℂ)
    (Y : Algebra (taylorJetDim N)) (n : ℕ) :
    siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z)
      (siteScaleBy (taylorJetGeneratorScale N k) Y) n =
    siteScaleBy (taylorJetGeneratorScale N k)
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z)) Y n) := by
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
  rw [siteLogCoefficient_siteScaleBy]
  exact congrArg (fun X => siteScaleBy f (siteLogCoefficient X Y n)) hC

/-- The scalar part uses the empty product of generator scales. -/
theorem coord_empty_siteLogCoefficient_normalizedTaylorJet (L : ℝ) (N k : ℕ) (z : ℂ)
    (Y : Algebra (taylorJetDim N)) (n : ℕ) :
    (monomialBasis (taylorJetDim N)).coord ∅
        (siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z)
          (siteScaleBy (taylorJetGeneratorScale N k) Y) n) =
      (monomialBasis (taylorJetDim N)).coord ∅
        (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L k z)) Y n) := by
  rw [P.siteLogCoefficient_normalizedTaylorJet, coord_siteScaleBy]
  simp

/-- Each connected series coordinate is summable whenever the dimensionless input
satisfies the small rooted activity bound. The smallness threshold is
chosen before all scales, volumes and grids. -/
theorem summable_taylorJet_log_of_rootedActivity (hc : 0 < c0) :
    ∃ γ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → L ≤ N * (Real.pi / c0) →
      ∀ Y : Algebra (taylorJetDim N),
        (monomialBasis (taylorJetDim N)).repr Y ∅ = 0 →
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card) →
        (∀ g, (∑' S : {S : Finset (Fin (2 * taylorJetDim N)) // g ∈ S},
          ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).repr
            (siteScaleBy (taylorJetGeneratorScale N k) Y) S.1‖ * (1 + max 1 γ)^S.1.card) *
            rootedTreeExpWeight 1 S.1) ≤ ENNReal.ofReal (ε * ((L / N) / 2^k)^2)) →
        ∀ V, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord V
          (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false)
            (taylorJetProbe c0 L N true) (P.shellCovariance c0 L k z)) Y n)‖ := by
  obtain ⟨κ, D, hκ, hD, hrow⟩ := P.normalizedTaylorJetCov_steiner_row_le c0 hc
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ε := 1 / (8 * D)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨γ, ε, hε, ?_⟩
  intro z hz k L hL N hN hm Y hY0 hYeven hδ V
  let C := P.normalizedTaylorJetCov c0 L N k z
  let W := siteScaleBy (taylorJetGeneratorScale N k) Y
  let G := D * ((2 : ℝ)^k)^2 * (N / L)^2
  let δ := ε * ((L / N) / 2^k)^2
  let pos := fun p : Fin (2 * taylorJetDim N) =>
    scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite p)).1.1
  have hgen (g : Fin (2 * taylorJetDim N)) :
      (∑' g', 2 * genKernel C g g') ≤ ENNReal.ofReal G := by
    refine (ENNReal.tsum_le_tsum fun g' => ?_).trans (hrow z hz k hL hN hm g)
    conv_lhs => rw [← mul_one (2 * genKernel C g g')]
    gcongr
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerEdgeWeight
    have h₁ : (1 : ℝ) ≤ (1 + dist (pos g) (pos g'))^2 := by
      nlinarith [dist_nonneg (x := pos g) (y := pos g')]
    have h₂ : (1 : ℝ) ≤ Real.exp (2 * κ * Real.sqrt (dist (pos g) (pos g'))) :=
      Real.one_le_exp (by positivity)
    simpa only [one_mul] using mul_le_mul h₁ h₂ zero_le_one (by positivity)
  have hW0 : (monomialBasis (taylorJetDim N)).repr W ∅ = 0 := by
    rw [← Module.Basis.coord_apply, coord_siteScaleBy]
    simp [hY0]
  have hWeven (U : Finset (Fin (2 * taylorJetDim N)))
      (hU : (monomialBasis (taylorJetDim N)).repr W U ≠ 0) : Even U.card := by
    apply hYeven U
    intro hy
    apply hU
    rw [← Module.Basis.coord_apply, coord_siteScaleBy, Module.Basis.coord_apply, hy, mul_zero]
  have hsmall : 4 * (G * δ / (1 : ℝ)) < 1 := by
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hd : ((2 : ℝ)^k) ≠ 0 := by positivity
    have he : G * δ = 1 / 8 := by
      dsimp [G, δ, ε]
      field_simp [hD.ne', hL.ne', hn, hd]
    rw [he]
    norm_num
  have hn := summable_siteLogCoefficient C
    (P.normalizedTaylorJetGram c0 L N k z false) (P.normalizedTaylorJetGram c0 L N k z true)
    (P.normalizedTaylorJetCov_eq_inner c0 hL.ne' N k z)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz false)
    (P.norm_normalizedTaylorJetGram_le c0 hc hL N k hz true)
    W hW0 hWeven (G := G) (δ := δ) (a := 1)
    (by dsimp [G]; positivity) (by dsimp [δ]; positivity) zero_lt_one hgen
    (by simpa using hδ) hsmall V
  have hf (i : Fin (2 * taylorJetDim N)) : taylorJetGeneratorScale N k i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (taylorJetFieldScale_pos k _).ne'
  have hp : ‖∏ i ∈ V, taylorJetGeneratorScale N k i‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  simp only [C, W, P.siteLogCoefficient_normalizedTaylorJet, coord_siteScaleBy, norm_mul] at hn
  exact (summable_mul_left_iff hp).mp hn

end TiltedIsing.Impl.Reference.GMT20Parameters
