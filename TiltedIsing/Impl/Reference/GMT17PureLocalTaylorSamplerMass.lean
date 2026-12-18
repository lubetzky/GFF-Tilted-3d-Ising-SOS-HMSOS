-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCornerReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTotalMass
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrim
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Sampling a trimmed interaction in the rooted norm

The Taylor order in the actual exterior words gives the finite-size
reserve for the readout of a whole representative. This is the
irrelevant contribution in the anchored decomposition,
following the centered readout of GMT20 Appendix B.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann

/-- The corner readout of a bounded polynomial inherits the Taylor
degree of the words at the sampled valence. The bound is independent
of the sampling mesh. -/
theorem norm_weighted_cornerTaylorReadout_le_of_activity
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L)
    {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (δ * (L/N)^2))
    (U : Finset (Fin (2 * irDim c0 L))) (hU : U.Nonempty)
    (q : Fin U.card → Bool) (mode : Fin U.card → Fin (irDim c0 L))
    (hmode : ∀ j, U.orderEmbOfFin rfl j = phiIdx' (mode j) (q j))
    (hc : ∀ j, ((irEquiv c0 L).symm (mode j)).1.1 ∈
      ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)))
    (gain : ℕ)
    (hgain : ∀ S : Finset (Fin (2 * taylorJetDim N)), S.card = U.card →
      (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      gain ≤ ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) :
    ‖((L : ℂ)^2)^U.card / (L : ℂ)^2 *
      (basis _).coord (U.map (phiEmb _)) (taylorJetReadout c0 L N Y)‖ ≤
      ((U.card.factorial : ℝ) * (((2 : ℝ)^k)⁻¹)^(2 - (U.card : ℝ)/2) *
        (2 * Real.pi * 2^k / L)^gain) * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * δ := by
  classical
  let s := ((2 : ℝ)^k)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  let K := (U.card.factorial : ℝ) * s^(2 - (U.card : ℝ)/2) * (2 * Real.pi * 2^k / L)^gain
  let p : Algebra (taylorJetDim N) →ₗ[ℂ] ℂ :=
    (((L : ℂ)^2)^U.card / (L : ℂ)^2) •
      ((basis _).coord (U.map (phiEmb _))).comp (taylorJetReadout c0 L N).toLinearMap
  have hzero (S : Finset (Fin (2 * taylorJetDim N))) (hS : U.card ≠ S.card) :
      p (monomialBasis (taylorJetDim N) S) = 0 := by
    unfold p
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, taylorJetReadout,
      AlgHom.comp_apply, coord_phiEmbed, SiteCluster.monomialBasis_eq_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
      coord_ιMulti_eq_zero_of_card_ne _ hS, smul_zero]
  change ‖p Y‖ ≤ K * _ * δ
  apply taylorJet_totalReadout_le_of_diameterActivity hL hN k hκ hρ hδ
    (by dsimp [K]; positivity) Y hY p (hzero ∅ (by simpa only [Finset.card_empty] using (Finset.card_pos.mpr hU).ne'))
  intro S _ hS
  dsimp only
  by_cases he : S.card = U.card
  · have h := hgain S he hS
    let leg (i : Fin U.card) :=
      (taylorJetEquiv N).symm (genSite (S.orderEmbOfFin he i))
    let plus (i : Fin U.card) := !(genBlack (S.orderEmbOfFin he i))
    have hdeg : (∑ i, taylorJetDegree (leg i).2) =
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
      let f := fun i : Fin (2 * taylorJetDim N) =>
        taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2
      have hh := congrArg (fun T : Finset (Fin (2 * taylorJetDim N)) => ∑ i ∈ T, f i)
        (Finset.map_orderEmbOfFin_univ S he)
      simpa only [Finset.sum_map, RelEmbedding.coe_toEmbedding, f, leg] using hh
    have hword : (List.ofFn fun i => taylorJetGenerator N (plus i) (leg i)).prod =
        monomialBasis (taylorJetDim N) S := by
      rw [← taylorTrimBasisWord_prod, taylorTrimBasisWord, List.map_ofFn]
      unfold plus leg TaylorTrimLeg.field
      congr 1
      apply List.ext_getElem
      · simp [he]
      · intro j hj hj'
        simp [Finset.orderEmbOfFin_apply]
    have hb := norm_weighted_taylorCornerReadout_word_le_of_gain c0 hL N k hsize
      U leg plus q mode hmode hc gain (by rwa [hdeg])
    rw [hword, hdeg] at hb
    refine hb.trans_eq ?_
    rw [show (S.card : ℝ) = U.card by exact_mod_cast he]
    have hscale : s^(2-(U.card : ℝ)/2) * s^((U.card : ℝ)/2-2) = 1 := by
      rw [← Real.rpow_add hs, show 2-(U.card : ℝ)/2 + ((U.card : ℝ)/2-2) = 0 by ring,
        Real.rpow_zero]
    let Q := s^(∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
    let X := (2 * Real.pi * 2^k / L)^gain
    change (L^2)⁻¹ * (U.card.factorial : ℝ) * (Q * X) =
      ((U.card.factorial : ℝ) * s^(2-(U.card : ℝ)/2) * X) / L^2 *
        (s^((U.card : ℝ)/2-2) * Q)
    rw [div_eq_mul_inv, show ∀ (l m a b x y : ℝ), (m*a*y*l)*(b*x) = (a*b)*(l*m*(x*y)) by
      intros; ring, hscale, one_mul]
  · rw [hzero S (Ne.symm he), norm_zero]
    positivity

end TiltedIsing.Impl.Reference.GMT20Parameters
