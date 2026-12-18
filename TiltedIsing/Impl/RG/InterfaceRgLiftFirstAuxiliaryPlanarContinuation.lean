-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchAlignment
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDiagonalObjects

/-! # Reference independence of the exact planar coefficient -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))

/-- A diagonal reanchoring preserves the exact one-group summands and
their signs, including mark-only sectors. -/
private theorem planarSummand_equiv_diagonalShift_withCost
    (hφ : (T : Set _) ⊆ φ.tiling) (k : ℤ) (t β : ℝ) (L : ℕ) (R : ℝ) :
    let ψ := latticeShiftReference (k, k, k) φ
    ∃ E : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃
        AuxiliaryLiftFirstPlanarSummand U ψ T t β L R,
      ∀ w, (∏ g ∈ (E w).val, (auxiliaryLiftFirstPlanarWindowGas U ψ T t).weight g.val.val) =
          (∏ g ∈ w.val, (auxiliaryLiftFirstPlanarWindowGas U φ T t).weight g.val.val) ∧
        auxiliaryLiftFirstPlanarHighCostMass U ψ T t β L R (E w) =
          auxiliaryLiftFirstPlanarHighCostMass U φ T t β L R w := by
  intro ψ
  have hψ : (T : Set _) ⊆ ψ.tiling := by
    intro e he
    have hz : diagProj (k, k, k) = 0 := by simp [diagProj]
    have hm := (latticeShiftReference_tiling (k, k, k) φ e).mpr (hφ he)
    simpa only [hz, neg_zero, translatedEdge, translateHex, zero_add, add_zero] using hm
  obtain ⟨e, owners, ℓ, d, req, h⟩ := auxiliaryLiftFirst_planarWindowGas_objects_diagonalShift U T φ k
  obtain ⟨F, hF⟩ := auxiliaryLiftFirst_planarWindowGas_rawGroups_of_objectEquiv U T φ ψ t e ℓ d req
    (h t).1 (h t).2.1 (h t).2.2 owners
  exact auxiliaryLiftFirst_planarSummand_equiv_of_rawGroupEquiv U T φ ψ hφ hψ t β L R F hF

/-- A diagonal reanchoring preserves the exact one-group summands and
their signs, including mark-only sectors. -/
theorem auxiliaryLiftFirst_planarSummand_equiv_diagonalShift
    (hφ : (T : Set _) ⊆ φ.tiling) (k : ℤ) (t β : ℝ) (L : ℕ) (R : ℝ) :
    let ψ := latticeShiftReference (k, k, k) φ
    ∃ E : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃
        AuxiliaryLiftFirstPlanarSummand U ψ T t β L R,
      ∀ w, (∏ g ∈ (E w).val, (auxiliaryLiftFirstPlanarWindowGas U ψ T t).weight g.val.val) =
        ∏ g ∈ w.val, (auxiliaryLiftFirstPlanarWindowGas U φ T t).weight g.val.val := by
  obtain ⟨E, hE⟩ := planarSummand_equiv_diagonalShift_withCost U φ T hφ k t β L R
  exact ⟨E, fun w => (hE w).1⟩

/-- Both exact planar envelopes are invariant under a diagonal reanchoring. -/
theorem auxiliaryLiftFirst_planarSplitEnvelope_eq_diagonalShift
    (hφ : (T : Set _) ⊆ φ.tiling) (k : ℤ) (thin : Bool) (t β : ℝ) (L : ℕ) (R : ℝ) :
    let ψ := latticeShiftReference (k, k, k) φ
    auxiliaryLiftFirstPlanarSplitEnvelope U φ T thin t β L R =
      auxiliaryLiftFirstPlanarSplitEnvelope U ψ T thin t β L R := by
  obtain ⟨E, hE⟩ := planarSummand_equiv_diagonalShift_withCost U φ T hφ k t β L R
  exact auxiliaryLiftFirst_planarSplitEnvelope_eq_of_summandEquiv U T φ _ t β L R E hE thin

/-- A diagonal reanchoring leaves both the planar coefficient and the
absolute sum of its one-group summands invariant. -/
theorem auxiliaryLiftFirst_planarCoefficients_eq_diagonalShift
    (hφ : (T : Set _) ⊆ φ.tiling) (k : ℤ) (t β : ℝ) (L : ℕ) (R : ℝ) :
    let ψ := latticeShiftReference (k, k, k) φ
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
      auxiliaryLiftFirstPlanarCoefficient U ψ T t β L R ∧
    auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R =
      auxiliaryLiftFirstPlanarAbsoluteSum U ψ T t β L R := by
  intro ψ
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_planarSummand_equiv_diagonalShift U φ T hφ k t β L R
  constructor
  · unfold auxiliaryLiftFirstPlanarCoefficient
    rw [← E.tsum_eq]
    exact tsum_congr (fun w => (hE w).symm)
  · unfold auxiliaryLiftFirstPlanarAbsoluteSum
    rw [← E.tsum_eq]
    exact tsum_congr (fun w => congrArg (fun x : ℝ => ENNReal.ofReal |x|) (hE w).symm)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- For a connected finite planar tile pattern in two proper references,
-- the signed coefficient and its absolute sum are independent of the
-- choice of containing reference at all temperatures and window scales.
theorem auxiliaryLiftFirst_planarCoefficients_eq_of_continuation
    (ψ : PlanarFootprintReference) (hφ : (T : Set _) ⊆ φ.tiling)
    (hψ : (T : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
      auxiliaryLiftFirstPlanarCoefficient U ψ T t β L R ∧
    auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R =
      auxiliaryLiftFirstPlanarAbsoluteSum U ψ T t β L R := by
  obtain ⟨K, hK⟩ := auxiliaryLiftFirst_planarCoefficients_agree_after_alignment U φ ψ T hφ hψ hconn
  have h := hK t β L R
  have sh := auxiliaryLiftFirst_planarCoefficients_eq_diagonalShift U ψ T hψ (-K) t β L R
  exact ⟨h.1.trans sh.1.symm, h.2.trans sh.2.symm⟩

/-- The exact thin and fat split also depends only on the connected planar pattern. -/
theorem auxiliaryLiftFirst_planarSplitEnvelope_eq_of_continuation
    (ψ : PlanarFootprintReference) (hφ : (T : Set _) ⊆ φ.tiling)
    (hψ : (T : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected)
    (thin : Bool) (t β : ℝ) (L : ℕ) (R : ℝ) :
    auxiliaryLiftFirstPlanarSplitEnvelope U φ T thin t β L R =
      auxiliaryLiftFirstPlanarSplitEnvelope U ψ T thin t β L R := by
  obtain ⟨K, hK⟩ := auxiliaryLiftFirst_planarReferences_align_on_patch φ ψ T hφ hψ hconn
  let ψ' := latticeShiftReference (-K, -K, -K) ψ
  have hψ' : (T : Set _) ⊆ ψ'.tiling := by
    intro e he
    have hz : diagProj (-K, -K, -K) = 0 := by simp [diagProj]
    have hm := (latticeShiftReference_tiling (-K, -K, -K) ψ e).mpr (hψ he)
    simpa only [hz, neg_zero, translatedEdge, translateHex, zero_add, add_zero] using hm
  have agree (c : Cube) (hc : MeetsW (triangleSupport T : Set HexVertex) c) :
      φ.spin c = ψ'.spin c := by
    change φ.spin c = ψ.spin (c + -(K, K, K))
    rw [← sub_eq_add_neg]
    exact hK c hc
  exact (auxiliaryLiftFirst_planarSplitEnvelope_eq_of_patch_agreement U T φ ψ' hφ hψ' agree thin t β L R).trans
    (auxiliaryLiftFirst_planarSplitEnvelope_eq_diagonalShift U ψ T hψ (-K) thin t β L R).symm

end
end TiltedIsing.Impl.RG
