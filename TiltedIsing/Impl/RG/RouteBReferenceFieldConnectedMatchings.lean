-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldHistories
import TiltedIsing.Impl.RG.DiracParityWickGraphs
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost

/-! # Connected matchings with retained field slots -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3 Grassmann

private theorem renormalizedVertexCumulant_eq_connectedMatchings
    {r q f : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (hEven : ∀ j, Even (A.words j).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant A C =
      A.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient C σ else 0 := by
  classical
  unfold renormalizedVertexCumulant
  rw [diracBerezinCumulant_wick_graph_sum A _ _ _ C hEven, Matrix.submatrix_id_id,
    renormalizedExternalVectors_monomial, map_smul]
  simp [Module.Basis.coord_apply]
  left
  apply Finset.sum_congr rfl
  intro σ _
  unfold GaussianOccurrenceFamily.blackVertex GaussianOccurrenceFamily.whiteVertex
  simp only [Fin.natAdd_eq_addNat]

/-- At a fixed retained permutation and fixed internal word, the
compatible histories sum to connected matchings. The ordered exterior
extraction has coefficient one at this nonzero retained degree. -/
theorem packet9RouteB_allocatedFieldHistory_sum_eq_connectedMatchings
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U : SourceWord → Raw) (e : SourceWord)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt)
    (owner : Fin e.length → Fin (r+1)) (π : Equiv.Perm (Fin d.external))
    (z : Fin (d.pairs+d.pairs) → JetLeg × Pt) :
    let A : GaussianOccurrenceFamily (Fin (r+1)) (d.pairs+d.pairs+d.external) := d.family
    let C : Matrix (Fin d.pairs) (Fin d.pairs) ℂ := jetKernelOneStepCovariance G.value z
    let H := sourceRGRawMaskedInput A d.mask (fun j => U (subword e owner j))
    let factor := (((r+1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹) *
      (∏ j, ((subword e owner j).length.factorial : ℂ)) *
      (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
        (jetKernelOneStepDatumNormalization A *
          jetKernelOneStepInputProduct A H (jetKernelOneStepOccurrences z (a ∘ π) (x ∘ π))))
    (∑ h : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      routeBAllocatedFieldHistoryRow G d U e a x (owner,π,z,h)) =
      factor * (A.wickSign * ∑ σ : Equiv.Perm (Fin d.pairs),
        if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient C σ else 0) := by
  classical
  intro A C H factor
  have hEven (j : Fin (r+1)) : Even (A.words j).length := (d.length j).symm ▸ d.even j
  have hHistory :
      (∑ h : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        renormalizedVertexBBFChannel A C h.1.val h.2.val) = renormalizedVertexCumulant A C := by
    rw [renormalizedVertexCumulant_eq_bbf A hEven, Fintype.sum_sigma]
    simp only [Finset.sum_coe_sort]
    exact Finset.sum_coe_sort (wickSpanningTrees (V := Fin (r+1))) (fun S =>
      ∑ h ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        renormalizedVertexBBFChannel A C S h)
  rw [← renormalizedVertexCumulant_eq_connectedMatchings A hEven C, ← hHistory, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [routeBAllocatedFieldHistoryRow, correctionAlternatingHistoryRow,
    correctionRetainedHistoryRow, factor, H, C, A, mul_assoc]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
