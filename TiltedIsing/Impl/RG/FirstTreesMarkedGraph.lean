-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesMarkedSpatial
public import TiltedIsing.Impl.RG.FirstTreesHistoryCoverage
public import TiltedIsing.Impl.RG.FirstTreesSupportProducts
import Mathlib.Tactic

/-! # Actual marked cumulants with contraction-specific graph coverage

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Connectedness of the input blocks and the actual
Wick tree construct the traversal; no covering-plan premise remains.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Every actual even-word cumulant has a marked spatial estimate with
its true contracted endpoint distances. The internal graph need only
connect occurrences within each complete input; its edge budget is
explicit and can be absorbed into the node size reserve. -/
theorem firstTreeActualCumulant_marked_graph_bound
    {r m q d t : ℕ} {A H : Type*} [Fintype A] [Nonempty A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H) (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (block : A → Fin (r+1)) (inputs : SimpleGraph A)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (black white : Fin q → A)
    (hb : ∀ i, block (black i) = family.blackVertex i)
    (hw : ∀ j, block (white j) = family.whiteVertex j)
    (f : A → FieldOccurrence) (centre : Fin t → FieldOccurrence)
    (hc : ∀ i, centre i ∈ Finset.univ.image f)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d))
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
        Real.exp (a*anchoredTreeLength (U.image output)) else 0) ≤
      firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) (f ∘ black) (f ∘ white) (2*a)) *
      (((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)) *
        Real.exp (2*a*(∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost f e)) *
          firstTreeMarkedSpatialLegs e centre output root (2*a)) := by
  apply firstTreeActualCumulant_marked_spatial_bound C family b w e u v heven hgram
    (f ∘ black) (f ∘ white) centre output root _ a ha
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
  exact ⟨p,fun i => by rw [hps]; exact hc i,hpc⟩

/-- Support relaxation after spatial charging. Its covariance premise
is a bound on the genuinely weighted entries, not on unweighted entries
after endpoint distances have already been discarded. -/
theorem firstTreeWeightedEndpointSum_le_supportProducts
    {X : Type*} {r q : ℕ} (b w : Fin q → Fin (r+1))
    (C : Matrix (Fin q) (Fin q) ℂ) (black white : Fin q → FieldOccurrence)
    (a : ℝ) (blackSite whiteSite : Fin q → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => (b i,blackSite i)))
    (hw : Function.Injective (fun j => (w j,whiteSite j)))
    (hblack : ∀ i, blackSite i ∈ support (b i))
    (hwhite : ∀ j, whiteSite j ∈ support (w j))
    (hC : ∀ i j, ENNReal.ofReal
      (‖C i j‖*Real.exp (a*occurrenceEdgeCost (black i) (white j))) ≤
        k (blackSite i) (whiteSite j)) :
    ENNReal.ofReal (firstTreeEndpointSum b w (firstTreeWeightedCovariance C black white a)) ≤
      ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent T j)) (support j.succ) := by
  apply firstTreeEndpointSum_le_supportProducts b w _ blackSite whiteSite support k hk
    hb hw hblack hwhite
  intro i j
  simpa only [firstTreeWeightedCovariance,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_comm] using hC i j

end TiltedIsing.Impl.RG
