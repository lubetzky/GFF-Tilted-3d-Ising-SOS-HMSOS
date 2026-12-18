-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedDefectSeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNonlinearActivity
import all TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatialRows
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSegment
import Mathlib.Tactic

/-! # Incoming diameter norm for the signed shell comparison

The positive bound uses a valence reserve and a stronger spatial
weight. Both fit in the existing normalized rooted diameter budget.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem rootedTreeExpWeight_one_real {G : Type*} (S : Finset G) :
    rootedTreeExpWeight 1 S = ENNReal.ofReal (Real.exp 1 ^ S.card) := by
  rw [rootedTreeExpWeight, one_mul, ← ENNReal.ofReal_natCast, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity), EReal.exp_coe, ← Real.exp_nat_mul, mul_one]

/-- The normalized quotient diameter weight agrees with the weight
computed using the positions of the lifted shell sites. -/
theorem taylorJetDiameterWeight_eq_liftSite (L : ℝ) (N k : ℕ) (b : ℝ)
    (S : Finset (Fin (2*taylorJetDim N))) :
    let X := fun g : Fin (2*taylorJetDim N) =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
    let diameter := Real.sqrt (Metric.diam
      (↑(S.image (taylorTorusPoint (L / (2 : ℝ)^k) ∘ X)) :
        Set (AddCircle (L / (2 : ℝ)^k) × AddCircle (L / (2 : ℝ)^k))))
    taylorJetDiameterWeight L N k b S = ENNReal.ofReal (Real.exp (b * diameter)) := by
  intro X diameter
  have he : taylorJetPosition L N k = taylorTorusPoint (L / (2 : ℝ)^k) ∘ X := by
    funext g
    simp only [taylorJetPosition, scaleTorusPoint, Function.comp_apply, X, scaleOneTaylorLiftSite,
      taylorTorusPoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv, mul_comm]
  unfold taylorJetDiameterWeight
  rw [he]

/-- The incoming valence radius and spatial exponent pay for the
determinant, the pinned output weights and the exponential counting
reserve when the tree parameter is one. -/
theorem taylorDefectMass_le_of_diameterBound (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ)
    (W : Algebra (taylorJetDim N)) {b κ ρ R η δ : ℝ}
    (hρ : 0 ≤ ρ) (hκ : 2*b+b/2 ≤ κ)
    (hR : (2*ρ * (2 * max 1 ((taylorLiftGramBound P c0)^2))) * Real.exp (η+1) ≤ R)
    (hW : TaylorJetWeightedRootedBound L N k R (taylorJetDiameterWeight L N k κ) W δ) :
    let ℓ := L / (2 : ℝ)^k
    let X := fun g : Fin (2*taylorJetDim N) =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
    let diameter (S : Finset (Fin (2*taylorJetDim N))) :=
      Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
    let mass S := ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr W S‖ * ENNReal.ofReal
      ((2*ρ * (2 * max 1 ((taylorLiftGramBound P c0)^2)))^S.card *
        Real.exp ((2*b+b/2) * diameter S))
    ∀ g, (∑' S : {S : Finset (Fin (2*taylorJetDim N)) // g ∈ S},
      (mass S.1 * ENNReal.ofReal (Real.exp (η * S.1.card))) *
        rootedTreeExpWeight (ENNReal.ofReal 1) S.1) ≤ ENNReal.ofReal (δ*(ℓ/N)^2) := by
  intro ℓ X diameter mass g
  have hh : ℓ / N = (L / N) / (2 : ℝ)^k := by dsimp only [ℓ]; rw [div_right_comm]
  rw [hh]
  refine (ENNReal.tsum_le_tsum (fun S => ?_)).trans (hW g)
  let A := 2*ρ * (2 * max 1 ((taylorLiftGramBound P c0)^2))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let T := S.val
  have hv : 0 ≤ ‖(monomialBasis (taylorJetDim N)).repr W T‖ := norm_nonneg _
  change (ENNReal.ofReal ‖(monomialBasis (taylorJetDim N)).repr W T‖ *
    ENNReal.ofReal (A^T.card * Real.exp ((2*b+b/2) * diameter T)) *
    ENNReal.ofReal (Real.exp (η * T.card))) * rootedTreeExpWeight (ENNReal.ofReal 1) T ≤ _
  rw [ENNReal.ofReal_one, rootedTreeExpWeight_one_real, ← ENNReal.ofReal_mul hv,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    taylorJetDiameterWeight_eq_liftSite, ← ENNReal.ofReal_mul (mul_nonneg hv (pow_nonneg
      ((mul_nonneg hA (Real.exp_nonneg _)).trans hR) _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : Real.exp (η * (T.card : ℝ)) = Real.exp η ^ T.card := by
    rw [mul_comm, Real.exp_nat_mul]
  rw [he]
  calc
    _ = ‖(monomialBasis (taylorJetDim N)).repr W T‖ *
        (A * (Real.exp η * Real.exp 1))^T.card * Real.exp ((2*b+b/2) * diameter T) := by
      simp only [mul_pow]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
          simpa only [Real.exp_add] using hR) _) hv
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _))
      · positivity
      · exact mul_nonneg hv (pow_nonneg ((mul_nonneg hA (Real.exp_nonneg _)).trans hR) _)

end TiltedIsing.Impl.Reference.GMT20Parameters
