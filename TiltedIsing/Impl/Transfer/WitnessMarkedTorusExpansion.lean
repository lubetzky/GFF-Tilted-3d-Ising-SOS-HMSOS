-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEqualDegree
public import TiltedIsing.Impl.Transfer.WitnessMarkedExpansion
public import TiltedIsing.Impl.RG.TruncatedExpectationExternal
import Mathlib.Tactic

/-! # The torus instance of the connected expansion with one marked node

The proof of `prop:witness-first-integration` (the proof of Proposition 5.46 [`prop:witness-first-integration`]): "The coefficient of `t` in the connected expansion has one marked node `U`." This file instantiates the generic identity `gaussian_markedExpansion` on the torus:

* `witnessPatternInput`: the unit pattern input `w_P` of the first step (site generators of the pattern
  word, weights `(c d^{-1/2}, c d^{1/2})`);
* `witnessOrdinaryCoef`, `witnessMarkedCoef`: the signed interaction coefficient and the signed merged
  witness coefficient `b_{x,s}(P) ∏_{e∈P} K_e`;
* `witnessSpatialInteraction_eq_sum`, `witnessSpatialInsertion_eq_sum`: `Z = ∑_P a_P w_P`,
  `X_B = ∑_P b_P w_P`;
* `witnessPatternInput_commute`: the inputs commute (each is an even product of generators);
* `witnessPatternCumulant_coord_odd`: every joint cumulant of the inputs has vanishing odd coordinates
  (colour-charge naturality at `t = -1`, `torusExternalCovarianceFunctional_colourMap`);
* `witnessSpatialKernel_eq_markedConnectedKernel`: `K_c = W₁` (the marked connected kernel), whenever
  `E_C(e^Z)` is a unit and the absolute majorant of the marked expansion is finite.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-- The unit pattern input `w_P` of the first step. -/
def witnessPatternInput {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (c : ℝ) (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (P : RGTorusPattern T) :
    GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d :=
  torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
    (c * Real.sqrt cut.cutoff.d.1) out P 1

/-- The signed interaction coefficient of a torus pattern (patch-sign convention). -/
def witnessOrdinaryCoef {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : RGTorusPattern T) : ℂ :=
  torusFirstTreesPatchInputSign P * rgTorusLabelledCoefficient D β ξ hT w y P

/-- The signed merged witness coefficient `b_{x,s}(P) ∏_{e∈P} K_e` of a torus pattern. -/
def witnessMarkedCoef {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : RGTorusPattern T) : ℂ :=
  torusFirstTreesPatchInputSign P * witnessLabelledCoefficient D marked β hβ ξ hξ T hT x s hs w y P

theorem torusFirstTreesPhysicalSiteInput_eq_smul {T : RGTorusShape} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (P : RGTorusPattern T)
    (z : ℂ) :
    torusFirstTreesPhysicalSiteInput cut y rB rW out P z =
      z • torusFirstTreesPhysicalSiteInput cut y rB rW out P 1 := by
  simp only [torusFirstTreesPhysicalSiteInput, smul_smul, mul_one]

/-- `Z = ∑_P a_P w_P`. -/
theorem witnessSpatialInteraction_eq_sum {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    witnessSpatialInteraction D β ξ hT cut y c out =
      ∑ P, witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y c out P := by
  unfold witnessSpatialInteraction
  rw [Fintype.sum_sum_type]
  have hempty : (∑ e : {e // e ∈ (∅ : Finset (RGTorusEdgeOrbit T))},
      torusFirstTreesPhysicalSiteInput cut y (c / Real.sqrt cut.cutoff.d.1)
        (c * Real.sqrt cut.cutoff.d.1) out
        (torusFirstTreesInputPattern (F := (∅ : Finset (RGTorusEdgeOrbit T))) (Sum.inr e))
        (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern (Sum.inr e)) *
            torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y (Sum.inr e) *
          torusFirstTreesInputSourceFactor (fun _ => 0) (Sum.inr e))) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨e, he⟩ _
    exact absurd he (Finset.notMem_empty e)
  rw [hempty, add_zero]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [torusFirstTreesPhysicalSiteInput_eq_smul]
  simp only [torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
    torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Complex.exp_zero,
    Finset.prod_const_one, mul_one, witnessOrdinaryCoef, witnessPatternInput]

/-- `X_B = ∑_P b_P w_P`. -/
theorem witnessSpatialInsertion_eq_sum {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out =
      ∑ P, witnessMarkedCoef D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y P •
        witnessPatternInput cut y c out P := by
  unfold witnessSpatialInsertion
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [torusFirstTreesPhysicalSiteInput_eq_smul]
  rfl

/-- A product of an even number of generators commutes with every element. -/
theorem list_prod_ι_commute_of_even {M : Type*} [AddCommGroup M] [Module ℂ M] {α : Type*}
    (L : List α) (v : α → M) (hL : Even L.length) (F : ExteriorAlgebra ℂ M) :
    Commute (L.map (fun a => ExteriorAlgebra.ι ℂ (v a))).prod F := by
  have h : (L.map (fun a => ExteriorAlgebra.ι ℂ (v a))).prod =
      ExteriorAlgebra.ιMulti ℂ L.length (fun i => v (L.get i)) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    congr 1
    conv_lhs => rw [← List.ofFn_get L]
    rw [List.map_ofFn]
    rfl
  rw [h]
  exact completeEvenVertex_commute _ hL F

/-- The generator word of a torus pattern has even length (two letters per edge). -/
theorem torusFirstTreesPatternWord_length_even {T : RGTorusShape} (P : RGTorusPattern T) :
    Even (torusFirstTreesPatternWord P).length := by
  unfold torusFirstTreesPatternWord
  generalize P.1.toList = L
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.flatMap_cons, List.length_append]
    exact (show Even (torusFirstTreesPatternEdgeWord e).length by
      simp [torusFirstTreesPatternEdgeWord]).add ih

/-- The pattern inputs commute pairwise. -/
theorem witnessPatternInput_commute {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P Q : RGTorusPattern T) :
    Commute (witnessPatternInput cut y c out P) (witnessPatternInput cut y c out Q) := by
  unfold witnessPatternInput torusFirstTreesPhysicalSiteInput
  rw [one_smul]
  exact list_prod_ι_commute_of_even _ _ (torusFirstTreesPatternWord_length_even P) _

/-- Naturality of the joint cumulant under an algebra map of the inputs intertwined by the Gaussian
functional. -/
theorem gaussianCovarianceJointCumulant_map_of_functional {n d : ℕ} {V : Type*} [Fintype V]
    [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (φ : (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d))
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (hE : ∀ F, externalCovarianceFunctional C (ExteriorAlgebra.map φ F) =
      ExteriorAlgebra.map ψ (externalCovarianceFunctional C F))
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.map φ (X i)) =
      ExteriorAlgebra.map ψ (gaussianCovarianceJointCumulant C X) := by
  have h (I' : Finset V) :
      externalCovarianceFunctional C ((I'.sort (· ≤ ·)).map
          (fun i => ExteriorAlgebra.map φ (X i))).prod =
        ExteriorAlgebra.map ψ (externalCovarianceFunctional C ((I'.sort (· ≤ ·)).map X).prod) := by
    rw [← hE]
    congr 1
    rw [map_list_prod (ExteriorAlgebra.map φ), List.map_map]
    rfl
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant,
    gaussianOccurrenceLift_jointMoment, h, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def]
  · simp

/-- Every joint cumulant of the pattern inputs has vanishing odd coordinates. -/
theorem witnessPatternCumulant_coord_odd {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {V : Type*} [Fintype V] [LinearOrder V] (p : V → RGTorusPattern T)
    (U : Finset (Fin (2 * d))) (hU : Odd U.card) :
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (fun v => witnessPatternInput cut y c out (p v))) = 0 := by
  set C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
  set κ := gaussianCovarianceJointCumulant C (fun v => witnessPatternInput cut y c out (p v))
  have hinv (v : V) : ExteriorAlgebra.map (torusTotalColourMap _ out (-1))
      (witnessPatternInput cut y c out (p v)) = witnessPatternInput cut y c out (p v) :=
    torusPhysicalSiteInput_colourInvariant cut y _ _ out (-1) (by norm_num) (p v) 1
  have hnat := gaussianCovarianceJointCumulant_map_of_functional C
    (torusTotalColourMap _ out (-1)) (gaussianDiagonalScale (torusOutColourWeights out (-1)))
    (torusExternalCovarianceFunctional_colourMap C out (-1) (by norm_num))
    (fun v => witnessPatternInput cut y c out (p v))
  simp only [hinv] at hnat
  have hc := congrArg ((monomialBasis d).coord U) hnat
  rw [initialEndpoint_diagonal_coordinate] at hc
  have hw : (∏ j ∈ U, torusOutColourWeights out (-1) j) = -1 := by
    have : ∀ j ∈ U, torusOutColourWeights out (-1) j = -1 := by
      intro j _
      unfold torusOutColourWeights
      split_ifs <;> norm_num
    rw [Finset.prod_congr rfl this, Finset.prod_const, hU.neg_one_pow]
  change (monomialBasis d).coord U κ = _ * (monomialBasis d).coord U κ at hc
  rw [hw] at hc
  linear_combination hc / 2

set_option backward.isDefEq.respectTransparency false in
/-- The exact spatial kernel of the first-integrated witness insertion is the marked connected kernel
(the proof of Proposition 5.46 [`prop:witness-first-integration`]): `K_c = W₁`. Premises: `E_C(e^Z)` is a unit (supplied torus by torus by the finite first step, `witnessSpatialPartition_isUnit_of_finiteConclusion`) and the absolute majorant of the
marked expansion is finite at some radius `r₀ > 0` (supplied by the tree estimate). -/
theorem witnessSpatialKernel_eq_markedConnectedKernel {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (hunit : IsUnit (externalCovarianceFunctional
      (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out))))
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hmaj : ∀ U : Finset (Fin (2 * d)),
      Summable (fun i : FirstTreeInputTupleIndex (RGTorusPattern T) =>
        (∏ v, (‖witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y (i.2 v)‖ +
          r₀ * ‖witnessMarkedCoef D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y (i.2 v)‖)) *
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
            (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
            (fun v => witnessPatternInput cut y c out (i.2 v)))‖ /
          ((i.1 + 1).factorial : ℝ))) :
    witnessSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out =
      markedConnectedKernel (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
        (witnessPatternInput cut y c out) (witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y)
        (witnessMarkedCoef D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y) := by
  have hexp := gaussian_markedExpansion (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
    (witnessPatternInput cut y c out) (witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y)
    (witnessMarkedCoef D marked β hβ ξ hξ T hT x s hs cut.cutoff.weights y)
    (witnessPatternInput_commute cut y c out)
    (fun i U hU => witnessPatternCumulant_coord_odd cut y c out i.2 U hU) r₀ hr₀ hmaj
  rw [← witnessSpatialInteraction_eq_sum, ← witnessSpatialInsertion_eq_sum] at hexp
  unfold witnessSpatialKernel
  simp only
  rw [hexp, ← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]

end

end TiltedIsing.Impl.Transfer
