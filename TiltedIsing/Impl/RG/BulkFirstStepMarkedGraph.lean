-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedCumulant
public import TiltedIsing.Impl.RG.FirstTreesMarkedGraph
import Mathlib.Tactic

/-! # Actual source-marked cumulants on connected input graphs

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The original input graph and each actual Wick tree
construct the covering traversal. The marks need only lie on the input
vertices, as proved for the physical Taylor coefficients.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Input rooting retains source marks in the spatial weight of an
actual connected Gaussian coefficient. No history-covering plan is a
premise: it is constructed from the connected original input blocks. -/
theorem firstBulkCumulant_source_input_graph_bound
    {r m q d t : ℕ} {A H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d) (u v : Fin q → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (black white : Fin q → A)
    (hb : ∀ i, block (black i) = family.blackVertex i)
    (hw : ∀ j, block (white j) = family.whiteVertex j)
    (f : A → FieldOccurrence) (centre : Fin t → FieldOccurrence)
    (hc : ∀ i, centre i ∈ Finset.univ.image f)
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (hm : marks ⊆ Finset.univ.image f) (a : ℝ) (ha : 0 ≤ a) :
    (∑ U, ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image output))) ≤
      firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) (f ∘ black) (f ∘ white) (2*a)) *
        (((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)) *
          (Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost f e))*
            ∏ i : Fin t, ∑ y, ‖e i y‖*Real.exp (2*a*occurrenceEdgeCost (centre i) (output y)))) := by
  apply firstBulkCumulant_source_input_spatial_bound C family b w e u v heven hgram
    (f ∘ black) (f ∘ white) centre output marks _ a ha
  intro S hS h hh
  have hcompat := (Finset.mem_filter.mp hh).2
  obtain ⟨p,_,hps,hpc⟩ := firstTreeHistory_exists_covering_plan block inputs
    (forestEdgeSetGraph (fun e => e.1.1) (fun e => e.1.2) S)
    (wickSpanningTrees_isTree hS).connected hinput S.toList (fun i j hij => by
      have he : s(i,j) ∈
          (forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
            (fun e => e.1.2) S).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hij
      rw [forestEdgeSetGraph_edgeFinset] at he
      obtain ⟨e,he,heij⟩ := Finset.mem_image.mp he
      exact ⟨e,Finset.mem_toList.mpr he,heij.symm⟩)
    family.blackVertex family.whiteVertex black white hb hw h hcompat f
      (Classical.choice (inferInstance : Nonempty A))
  exact ⟨p,by simpa only [hps] using hm,fun i => by rw [hps]; exact hc i,hpc⟩

end TiltedIsing.Impl.RG
