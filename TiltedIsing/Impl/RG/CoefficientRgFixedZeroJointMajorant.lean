-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointTerms
public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.FirstTreesCanonicalSummation
import Mathlib.Tactic

/-! # Shared tree domination for the signed first-step series -/

public section

namespace TiltedIsing.Impl.RG

open Filter Grassmann Lozenge
open scoped BigOperators ENNReal Classical Topology

private theorem tupleWeight_le {P X : Type*} {r : ℕ}
    (support : P → Finset X) {activity activity' : P → ℝ≥0∞}
    {k k' : X → X → ℝ≥0∞}
    (hactivity : ∀ p, activity p ≤ activity' p) (hk : ∀ x y, k x y ≤ k' x y)
    (p : Fin (r + 1) → P) :
    firstTreePatternTupleWeight support activity k p ≤
      firstTreePatternTupleWeight support activity' k' p := by
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  apply Finset.sum_le_sum
  intro T _
  apply mul_le_mul' (Finset.prod_le_prod fun i _ => hactivity (p i))
  apply Finset.prod_le_prod
  intro j _
  unfold firstTreeSupportEdge
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hk x y

set_option backward.isDefEq.respectTransparency false in
/-- Common activities, contraction edges and a summable marked leg dominate the
literal signed first-step terms at the chosen output root. The packing used to
estimate each term can vary with the member. The resulting majorant uses one
tree sum, with its logarithmic factorial, for all members. Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgFirstStepSignedTerm_majorant_of_rootedBounds
    {I : Type*} {Y : I → Type*} {C : I → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : ∀ i, FirstStepFamilyData (Y i) (C i))
    (L₀ : ℕ+) (T₀ : I → Dimers.PlaneHoneycombMatching)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) {a c u : ℝ}
    (ha : 0 ≤ a) (ha₁ : 2 * a ≤ 1) (hc : 0 ≤ c) (hu : 0 < u)
    (hae : ∀ i, 2 * a ≤ (C i).externalExponent)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2 * d) → Fin 4) (root : Fin (2 * d))
    (U : Finset (Fin (2 * d))) (hroot : root ∈ U)
    (activity : FirstTreeCanonicalInput → ℝ≥0∞) (k : HexVertex → HexVertex → ℝ≥0∞)
    (leg : HexVertex → ℝ≥0∞) (δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hk : ∀ x y, k x y = k y x)
    (hseries : ∀ x, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      activity k x ≤ δ)
    (hlegsum : (∑' x, leg x) ≠ ⊤)
    (hedge : ∀ i x y, firstStepFamilyEndpointEdges (K i) (2 * a) x y ≤ k x y)
    (hleg : ∀ i (y : Y i) x, firstStepFamilyCommonRootLeg (K i).weights
      ((K i).externalKernel y) (C i).externalExponent (2 * a)
      (colour root, firstTreeOutputCoordinate site root) x ≤ leg x)
    (hactivity : ∀ i (y : Y i) W B,
      FirstStepFamilyGramRepresentation (K i).covariance (K i).weights y
        (3 * (C i).ordinaryMass) u W B →
      (∀ p, firstTreeCanonicalInputCoefficient Q (K i).weights 1 p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L₀ (T₀ i) p).2.2
          (K i).weights).det ≠ 0) ∧
      ∀ p, firstStepFamilyCanonicalNodeActivity Q L₀ (T₀ i) (K i) y 1 a c W B p ≤ activity p) :
    ∃ M : FirstTreeInputTupleIndex FirstTreeCanonicalInput → ℝ, Summable M ∧ ∀ i y p,
      ‖(monomialBasis d).coord U
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T (K i) y 1 c site p)‖ ≤ M p := by
  classical
  let support (p : FirstTreeCanonicalInput) :=
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let majorant (p : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    2 * ((firstTreePatternTupleWeight support activity k p.2 *
      ∑ v, ∑ x ∈ support (p.2 v), leg x) / ((p.1 + 1).factorial : ℝ≥0∞))
  have hmaj : (∑' p, majorant p) ≠ ⊤ := by
    apply ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (ENNReal.mul_ne_top hδ hlegsum))
    rw [ENNReal.tsum_sigma']
    dsimp only [majorant]
    simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact mul_le_mul_of_nonneg_left
      (firstTreePatternMarkedSeries_bound support activity k hk leg δ hseries) bot_le
  refine ⟨fun p => (majorant p).toReal, ENNReal.summable_toReal hmaj, ?_⟩
  intro i y p
  let D := K i
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet, hact⟩ := hactivity i y W B hgram
  have hpoint := firstStepFamilyCanonicalCumulant_spatial_bound Q L₀ (T₀ i) D y 1 a c ha
    (C i).externalExponent_pos.le (hae i) ha₁ hc (D.external_summable y) site hinj colour root
    (3 * (C i).ordinaryMass) u W B hgram p.2
  have hsum : ENNReal.ofReal ‖(monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y 1 c site p)‖ ≤ majorant p := by
    rw [firstStepFamilyCanonicalSourceSeriesTerm_packing_independent Q L₀ L (T₀ i) T,
      firstStepFamilyCanonicalSourceSeriesTerm_coordinate_norm Q L₀ (T₀ i) D y 1 c site hdet]
    let output := fun j => (colour j, firstTreeOutputCoordinate site j)
    let series := firstStepFamilyCanonicalSeriesTerm Q L₀ (T₀ i) D y 1 c site p
    calc
      _ ≤ firstTreeMarkedPolynomialNorm series output a root := by
        unfold firstTreeMarkedPolynomialNorm
        refine le_trans ?_ (Finset.single_le_sum (fun V _ => bot_le) (Finset.mem_univ U))
        simp only [hroot, ite_true]
        apply ENNReal.ofReal_le_ofReal
        have hm : output root ∈ U.image output := Finset.mem_image_of_mem _ hroot
        obtain ⟨tree, _, ht, _⟩ := anchoredTreeLength_attains_minimum (U.image output) ⟨_, hm⟩
        have hlen : 0 ≤ anchoredTreeLength (U.image output) := by
          rw [ht, supportTreeCost]
          apply Finset.sum_nonneg
          intro e _
          induction e using Sym2.inductionOn with
          | hf x y => exact Real.sqrt_nonneg _
        exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha hlen))
      _ ≤ majorant p := by
        dsimp only [series, firstStepFamilyCanonicalSeriesTerm]
        rw [firstTreeMarkedPolynomialNorm_factorial]
        unfold firstTreeMarkedPolynomialNorm
        have hcommon : _ ≤ firstTreePatternTupleWeight support activity k p.2 *
            (2 * ∑ v, ∑ x ∈ support (p.2 v), leg x) :=
          mul_le_mul' (tupleWeight_le support hact (hedge i) p.2)
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => hleg i y x) bot_le)
        apply (ENNReal.div_le_div_right (hpoint.trans hcommon) _).trans_eq
        dsimp only [majorant]
        simp only [div_eq_mul_inv]
        ring
  have hpfinite := ne_top_of_le_ne_top hmaj (ENNReal.le_tsum p)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hpfinite hsum

end TiltedIsing.Impl.RG
