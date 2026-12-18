-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
public import TiltedIsing.Impl.Reference.GMT17NativeConnectedSeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries
import all TiltedIsing.Impl.Reference.GMT17NativeMajoranaDoubling
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # The connected order on the charged site algebra

The charged determinant cumulant, divided by its perturbative factorial,
maps to the actual native logarithmic coefficient with the same coupling
and generated ratio. The two charged labels per Majorana are a proof
carrier for the connected estimates.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster
open scoped ENNReal InnerProductSpace

/-- The prepared input with every external generator duplicated into
the charged site algebra. Any integrated generators in the argument are killed. -/
noncomputable def nativeChargedInput (n : ℕ) : Alg (pairCount n) →ₐ[ℂ] Algebra (2 * pairCount n) :=
  ExteriorAlgebra.map ((duplicateMajorana (2 * pairCount n)).comp (slowCoordinates (pairCount n)))

private theorem shiftGen_slow (m : ℕ) (i : Fin (2 * m)) :
    shiftGen (Pi.single (slowIndex m i) 1) =
      Pi.single (slowIndex m i) 1 + Pi.single (fastIndex m i) 1 := by
  rw [← Pi.basisFun_apply, shiftGen, Module.Basis.constr_basis]
  rw [dite_eq_left (show (slowIndex m i).val < 2 * m from i.isLt),
    Pi.basisFun_apply]
  rfl

private theorem shiftGen_fast (m : ℕ) (i : Fin (2 * m)) :
    shiftGen (Pi.single (fastIndex m i) 1) = 0 := by
  rw [← Pi.basisFun_apply, shiftGen, Module.Basis.constr_basis]
  exact dite_eq_right (show ¬ (fastIndex m i).val < 2 * m from fastIndex_not_phi m i)

/-- Splitting the prepared native interaction and then doubling the
generators agrees with the charged diagonal substitution. -/
theorem nativeChargedJoint_substitute (n : ℕ) (U : Alg (pairCount n)) :
    ExteriorAlgebra.map (nativeChargedJoint (pairCount n)) (substitute U) =
      diagSub (2 * pairCount n) (nativeChargedInput n U) := by
  let m := pairCount n
  have h : (ExteriorAlgebra.map (nativeChargedJoint m)).comp substitute =
      (diagSub (2 * m)).comp (nativeChargedInput n) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ (Fin (4 * m))).ext fun i => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      Pi.basisFun_apply]
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) := slow_or_fast m i
    · simp only [substitute, nativeChargedInput, diagSub, ExteriorAlgebra.map_apply_ι, shiftGen_slow]
      congr 1
      rw [map_add]
      let D := duplicateMajorana (2 * m)
      let x : Gen m := Pi.single (slowIndex m i) 1
      let y : Gen m := Pi.single (fastIndex m i) 1
      change (D (fastCoordinates m x), D (slowCoordinates m x)) +
        (D (fastCoordinates m y), D (slowCoordinates m y)) = (D (slowCoordinates m x), D (slowCoordinates m x))
      simp [x, y, slowCoordinates_slow, fastCoordinates_slow, slowCoordinates_fast, fastCoordinates_fast]
    · simp only [substitute, nativeChargedInput, diagSub, ExteriorAlgebra.map_apply_ι, shiftGen_fast]
      let D := duplicateMajorana (2 * m)
      let y : Gen m := Pi.single (fastIndex m i) 1
      change (ExteriorAlgebra.ι ℂ) (nativeChargedJoint m 0) =
        (ExteriorAlgebra.ι ℂ) (D (slowCoordinates m y), D (slowCoordinates m y))
      simp only [y, slowCoordinates_fast, map_zero]
      change 0 = ExteriorAlgebra.ι ℂ (0 : GeneratorSpace (2 * m) × GeneratorSpace (2 * m))
      exact (map_zero _).symm
  exact AlgHom.congr_fun h U

/-- The charged site logarithm gives every actual native connected
coefficient, with the full output field degree and the original sign. -/
theorem nativeLogCoefficient_eq_charged (n j : ℕ) (V : Alg (pairCount n)) (k : ℕ) :
    nativeLogCoefficient n j V k =
      ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
        (siteLogCoefficient (nativeChargedCovariance n (finiteCovariance n j (ratio n V)))
          (nativeChargedInput n (preparedPotential n V)) k) := by
  let C := finiteCovariance n j (ratio n V)
  let D := nativeChargedCovariance n C
  let F := ExteriorAlgebra.map (nativeChargedJoint (pairCount n))
  let P := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
  let U := substitute (preparedPotential n V)
  have hE : majoranaPartialWick n C =
      (P.toLinearMap ∘ₗ externalCovarianceFunctional D) ∘ₗ F.toLinearMap := by
    apply LinearMap.ext
    intro Y
    exact majoranaPartialWick_eq_charged_of_skew n C (finiteCovariance_skew n j _) Y
  change firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    (majoranaPartialWick n C) U) k = _
  rw [hE, externalMomentSeries_comp, ordinaryLogCoefficient_map, nativeChargedJoint_substitute]
  congr 1
  unfold siteLogCoefficient
  rw [firstSourceGaussianRepeatedCumulant_log_coefficient, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_smul]

/-- The existing determinant site estimate transfers to every coordinate
of the actual Majorana logarithm whenever its charged input satisfies
the pinned hypotheses of the estimate. -/
theorem nativeLogCoefficient_summable_of_pinned (n j : ℕ) (V : Alg (pairCount n))
    (u v : Fin (2 * pairCount n) → CorrectGramSpace) {γ G δ a : ℝ}
    (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (hG : 0 ≤ G) (hδ₀ : 0 ≤ δ) (ha : 0 < a)
    (hq : 4 * (G * δ / a) < 1) :
    let C := nativeChargedCovariance n (finiteCovariance n j (ratio n V))
    let W := nativeChargedInput n (preparedPotential n V)
    (∀ s t, C s t = ⟪u s, v t⟫_ℂ) →
    (monomialBasis (2 * pairCount n)).repr W ∅ = 0 →
    (∀ U, (monomialBasis (2 * pairCount n)).repr W U ≠ 0 → Even U.card) →
    (∀ g, (∑' g', 2 * genKernel C g g') ≤ ENNReal.ofReal G) →
    (∀ g, (∑' S : {S : Finset (Fin (2 * (2 * pairCount n))) // g ∈ S},
      ENNReal.ofReal (‖(monomialBasis (2 * pairCount n)).repr W S.1‖ *
        (1 + max 1 γ) ^ S.1.card) * rootedTreeExpWeight (ENNReal.ofReal a) S.1) ≤
          ENNReal.ofReal δ) →
    ∀ U, Summable fun k => ‖(basis (pairCount n)).coord U (nativeLogCoefficient n j V k)‖ := by
  intro C W hgram hW₀ hWeven hrow hW U
  simp only [nativeLogCoefficient_eq_charged]
  exact summable_coord_map (monomialBasis (2 * pairCount n)) (basis (pairCount n))
    (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))).toLinearMap
    (siteLogCoefficient C W) (summable_siteLogCoefficient C u v hgram hu hv W hW₀ hWeven
      hG hδ₀ ha hrow hW hq) U

end TiltedIsing.Impl.Reference.GMT17Native
