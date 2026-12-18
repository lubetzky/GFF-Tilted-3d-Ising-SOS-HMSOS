-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellCovariance
public import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling

/-! # Chiral charge symmetry of the Taylor-site connected terms

The black and white generators of a fixed chirality have reciprocal
weights. Their covariance vanishes across distinct chiralities.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

variable {N : ℕ}

/-- Reciprocal generator weights for the two colors of each chirality. -/
noncomputable def taylorJetChiralWeight (u : ℤˣ → ℂˣ) (i : Fin (2 * taylorJetDim N)) : ℂ :=
  let w := ((taylorJetEquiv N).symm (genSite i)).1.2
  if genBlack i then ↑(u w) else (↑(u w) : ℂ)⁻¹

private theorem taylorJetChiralWeight_black (u : ℤˣ → ℂˣ) (i : Fin (taylorJetDim N)) :
    taylorJetChiralWeight u (siteBlackIndex i) = ↑(u ((taylorJetEquiv N).symm i).1.2) := by
  unfold taylorJetChiralWeight
  have hi : genSite (siteBlackIndex i) = i := by
    apply Fin.ext
    simp [genSite, siteBlackIndex, i.isLt]
  rw [hi]
  simp [genBlack, siteBlackIndex]

private theorem taylorJetChiralWeight_white (u : ℤˣ → ℂˣ) (i : Fin (taylorJetDim N)) :
    taylorJetChiralWeight u (siteWhiteIndex i) = (↑(u ((taylorJetEquiv N).symm i).1.2) : ℂ)⁻¹ := by
  unfold taylorJetChiralWeight
  have hi : ¬taylorJetDim N + i.val < taylorJetDim N := by omega
  have hj : genSite (siteWhiteIndex i) = i := by
    apply Fin.ext
    simp [genSite, siteWhiteIndex, hi]
  rw [hj]
  simp [genBlack, siteWhiteIndex, hi]

/-- A chiral reweighting preserves every signed shell-log coefficient. -/
theorem taylorJetLogCoefficient_chiral (P : GMT20Parameters) (c0 : ℝ) {L : ℝ}
    (hL : L ≠ 0) (hN : 0 < N) (k : ℕ) (z : ℂ) (u : ℤˣ → ℂˣ)
    (Y : Algebra (taylorJetDim N)) (n : ℕ) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    siteLogCoefficient C (siteScaleBy (taylorJetChiralWeight u) Y) n =
      siteScaleBy (taylorJetChiralWeight u) (siteLogCoefficient C Y n) := by
  dsimp only
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  change siteLogCoefficient C (siteScaleBy _ Y) n = _
  rw [siteLogCoefficient_siteScaleBy]
  have h : (Matrix.of fun i j => taylorJetChiralWeight u (siteBlackIndex i) * C i j *
      taylorJetChiralWeight u (siteWhiteIndex j)) = C := by
    ext i j
    obtain ⟨a, rfl⟩ := (taylorJetEquiv N).surjective i
    obtain ⟨b, rfl⟩ := (taylorJetEquiv N).surjective j
    simp only [Matrix.of_apply, taylorJetChiralWeight_black, taylorJetChiralWeight_white,
      Equiv.symm_apply_apply, C, P.taylorJetCov_eq_position c0 hL hN]
    split_ifs with hab
    · rw [hab, mul_right_comm, mul_inv_cancel₀ (Units.ne_zero (u b.1.2)), one_mul]
    · simp
  rw [h]

/-- Chiral symmetry passes to the absolutely summable series. -/
theorem taylorJetLogSum_chiral_of_summable (P : GMT20Parameters) (c0 : ℝ) {L : ℝ}
    (hL : L ≠ 0) (hN : 0 < N) (k : ℕ) (z : ℂ) (u : ℤˣ → ℂˣ)
    (Y : Algebra (taylorJetDim N))
    (hsum : ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z)) Y n)‖) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    siteLogSum C (siteScaleBy (taylorJetChiralWeight u) Y) =
      siteScaleBy (taylorJetChiralWeight u) (siteLogSum C Y) := by
  dsimp only
  unfold siteLogSum
  rw [show siteLogCoefficient _ (siteScaleBy (taylorJetChiralWeight u) Y) =
      _ from funext (P.taylorJetLogCoefficient_chiral c0 hL hN k z u Y)]
  exact (map_basisTsum (monomialBasis (taylorJetDim N)) (monomialBasis (taylorJetDim N))
    (siteScaleBy (taylorJetChiralWeight u)).toLinearMap _ hsum).symm

/-- A nonzero coefficient of an invariant polynomial is neutral for
each separate chiral reweighting. -/
theorem prod_taylorJetChiralWeight_eq_one_of_invariant (Y : Algebra (taylorJetDim N))
    (hY : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).coord S Y ≠ 0) (u : ℤˣ → ℂˣ) :
    ∏ i ∈ S, taylorJetChiralWeight u i = 1 := by
  have h := congrArg ((monomialBasis (taylorJetDim N)).coord S) (hY u)
  rw [coord_siteScaleBy] at h
  exact mul_right_cancel₀ hS (h.trans (one_mul _).symm)

end TiltedIsing.Impl.Reference.GMT20Parameters
