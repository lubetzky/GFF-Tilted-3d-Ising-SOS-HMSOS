-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterRaw
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedCoordinate
import all TiltedIsing.Impl.RG.MovingFirstIntegrationColourBalance
import Mathlib.Tactic

/-! # Ordered jet lift of each positive labelled outer subword -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped ENNReal

/-- A positive labelled subword has the same reflected zero-jet lift as
the ordinary term, with its own signed Taylor support coefficient.
The onsite jet has the empty subword only. -/
theorem vacuumPlanarSpatial_markedEndpoint_eq_zeroJet
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (e : PosWord) :
    let word := e.1 :: e.2
    let F := coefficientRgSourceTupleSupport word.get
    let label (i : Fin word.length) : F := ⟨word.get i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    let k (S : Finset FieldOccurrence) :=
      vacuumPlanarTaylorMultiplicity label * w S (coefficientRgSourceTupleMultiIndex label)
    firstStepOrderedSourceEndpoint w p e =
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel k p) := by
  classical
  intro word F label k
  funext n α x
  rw [vacuumPlanar_orderedSourceEndpoint_eq_multiplicity w a c ρ hρ hw]
  unfold coefficientRgZeroJetRaw coefficientRgTorusFirstStepOrderedBulkKernel
  split_ifs
  · unfold initialEndpoint_orderedSupport k
    dsimp only [label, F, word]
    have hdec : (fun a b : FieldOccurrence => LinearOrder.toDecidableEq a b) =
        (fun a b : FieldOccurrence => instDecidableEqProd a b) :=
      funext fun a => funext fun b => Subsingleton.elim _ _
    rw [hdec]
    ring
  · rfl

/-- The moving mixed unit cumulant preserves the original two-colour
balance at each output support. This is the same identity for a free
source endpoint and for either tag of an interaction endpoint. -/
theorem vacuumPlanarSpatial_markedUnitTerm_unbalanced
    {I : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {d : ℕ} (site : Fin d → Pt)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) (U : Finset (Fin (2*d)))
    (hU : (U.filter (fun j => j.val < d)).card ≠ (U.filter (fun j => ¬ j.val < d)).card) :
    (monomialBasis d).coord U (movingFirstSourceUnitTerm L M K z site i) = 0 := by
  unfold movingFirstSourceUnitTerm
  rw [map_smul]
  suffices h : (monomialBasis d).coord U
      (movingFirstSourceCombinedCumulant L M K z 1 site i.2 1) = 0 by rw [h, smul_zero]
  apply initialEndpoint_coordinate_eq_zero_of_unbalanced _ _ U hU
  unfold movingFirstSourceCombinedCumulant
  rw [← initialEndpoint_cumulant_colourMap _ 2 (by norm_num)]
  congr 1
  funext v
  rw [map_smul, map_list_prod, List.map_map]
  simp only [Function.comp_def, ExteriorAlgebra.map_apply_ι, movingFullVector_scale, map_smul]
  rw [list_prod_scalars]
  have hp := ((firstSourceCombinedWord_perm L M (i.2 v)).map
    (fun x => if x.2 then (2 : ℂ) else (2 : ℂ)⁻¹)).prod_eq
  simp only [List.map_append, List.map_ofFn, List.prod_append, List.prod_ofFn, Function.comp_def,
    ite_true, Bool.false_eq_true, ite_false, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow] at hp
  rw [hp, one_smul]

end TiltedIsing.Impl.RG.Packet3

