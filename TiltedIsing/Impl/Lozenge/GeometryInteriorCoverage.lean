-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryCoveragePatches
import Mathlib.Tactic

/-! # Interior coverage of fat supports

Lemma 5.4 [`lem:fat-coverage`]. The geometry holds for every boundary-deleted sampled
patch, hence in particular for the sample selected by the entropy-patch
lemma. The latter's entropy lower bound is not asserted here.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The selected cell packing has at most |S|/(2L²) cells. -/
theorem coveragePacking_card (L : ℕ+) (S : Finset HexVertex) (P : Finset HexCoord)
    (hP : ∀ p ∈ P, cellTriangles L p ⊆ S) :
    P.card * (2*(L:ℕ)^2) ≤ S.card := by
  have hc : (P.biUnion (cellTriangles L)).card = P.card * (2*(L:ℕ)^2) := by
    rw [Finset.card_biUnion]
    · simp
    · intro p _ q _ hpq
      exact coverageCells_disjoint L hpq
  rw [← hc]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨p,hp,hv⟩ := Finset.mem_biUnion.mp hv
  exact hP p hp hv

/-- Summing the O(L) patch-interior losses gives an 8/L relative loss,
the proof of Lemma 5.4 [`lem:fat-coverage`]. -/
theorem coveragePacking_interior_loss (L : ℕ+) (S : Finset HexVertex)
    (P : Finset HexCoord) (hP : ∀ p ∈ P, cellTriangles L p ⊆ S)
    (T : PlaneHoneycombMatching) :
    ((S \ P.biUnion (coveragePlacedInterior L T)).card : ℝ) ≤
      (S \ P.biUnion (cellTriangles L)).card + 8/(L:ℝ)*S.card := by
  have hsub : S \ P.biUnion (coveragePlacedInterior L T) ⊆
      (S \ P.biUnion (cellTriangles L)) ∪
        P.biUnion (fun p => cellTriangles L p \ coveragePlacedInterior L T p) := by
    intro v hv
    obtain ⟨hvS,hvI⟩ := Finset.mem_sdiff.mp hv
    by_cases hc : v ∈ P.biUnion (cellTriangles L)
    · apply Finset.mem_union_right
      obtain ⟨p,hp,hvp⟩ := Finset.mem_biUnion.mp hc
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_sdiff.mpr
        ⟨hvp,fun h => hvI (Finset.mem_biUnion.mpr ⟨p,hp,h⟩)⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvS,hc⟩)
  have hc : (S \ P.biUnion (coveragePlacedInterior L T)).card ≤
      (S \ P.biUnion (cellTriangles L)).card + P.card*(16*(L:ℕ)) := by
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (S \ P.biUnion (cellTriangles L)).card +
          (P.biUnion (fun p => cellTriangles L p \ coveragePlacedInterior L T p)).card := Finset.card_union_le _ _
      _ ≤ (S \ P.biUnion (cellTriangles L)).card +
          ∑ p ∈ P, (cellTriangles L p \ coveragePlacedInterior L T p).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ _ := Nat.add_le_add_left
        ((Finset.sum_le_sum (s := P) fun p _ => coveragePlacedInterior_loss L T p).trans_eq (by simp)) _
  have hpack : (P.card:ℝ)*(2*(L:ℝ)^2) ≤ S.card := by
    exact_mod_cast coveragePacking_card L S P hP
  have hL : 0 < (L:ℝ) := by exact_mod_cast L.pos
  have hcost : (P.card:ℝ)*(16*(L:ℝ)) ≤ 8/(L:ℝ)*S.card := by
    apply (mul_le_mul_iff_right₀ hL).mp
    have he : (L:ℝ)*(8/(L:ℝ)*S.card) = 8*(S.card:ℝ) := by
      field_simp [ne_of_gt hL] <;> ring
    rw [he]
    nlinarith
  have hc' : ((S \ P.biUnion (coveragePlacedInterior L T)).card:ℝ) ≤
      (S \ P.biUnion (cellTriangles L)).card + (P.card:ℝ)*(16*(L:ℝ)) := by exact_mod_cast hc
  linarith

/-- `lem:fat-coverage`, geometric coverage conclusion (Lemma 5.4 [`lem:fat-coverage`]).
For every fixed positive cell side and tolerance, small enough fatness
error and large enough radius give disjoint translates of Q_L missing
at most η|S| vertices. Every boundary-deleted entropy patch may be placed
in those squares; their genuine lattice interiors miss at most
`8(η+L⁻¹)|S|` vertices. Thus this applies to the entropy-selected D_L
without any additional geometric or probabilistic premise. -/
theorem fatCoverage :
    ∀ η : ℝ, 0 < η → ∀ L : ℕ+, ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧
    ∀ (T : Finset (HexVertex × HexVertex)), (∀ e ∈ T, honeycomb.Adj e.1 e.2) →
    ∀ ε R : {x : ℝ // 0 < x}, ε.val ≤ ε₀ → R₀ ≤ R.val →
    IsFat (coveredRegion (T : Set _)) ε R →
    ∃ P : Finset HexCoord,
      (∀ p ∈ P, cellTriangles L p ⊆ triangleSupport T) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (cellTriangles L p) (cellTriangles L q)) ∧
      (((triangleSupport T \ P.biUnion (cellTriangles L)).card:ℝ) ≤ η*(triangleSupport T).card) ∧
      (∀ Q : PlaneHoneycombMatching,
        (((triangleSupport T \ P.biUnion (coveragePlacedInterior L Q)).card:ℝ) ≤
          8*(η + (L:ℝ)⁻¹)*(triangleSupport T).card) ∧
        (∀ p ∈ P, ∀ v ∈ coveragePlacedInterior L Q p,
          v ∈ coveragePlacedPatch L Q p ∧
          ∀ w, honeycomb.Adj v w → w ∈ coveragePlacedPatch L Q p)) := by
  intro η hη L
  obtain ⟨C,hC,hbound⟩ := fatCoverage_boundaryLayerCount
  have hL : 0 < (L:ℝ) := by exact_mod_cast L.pos
  let ε₀ := η/(2*C)
  let R₀ := C*(L:ℝ) + 2*C*(L:ℝ)/η
  refine ⟨ε₀,R₀,by dsimp [ε₀]; positivity,by dsimp [R₀]; positivity,?_⟩
  intro T hT ε R hε hR hfat
  have hLR : C*(L:ℝ) ≤ R.val := by
    dsimp [R₀] at hR
    have ht : 0 ≤ 2*C*(L:ℝ)/η := by positivity
    linarith
  obtain ⟨centers,_,hsub,hdisj,hmiss,_⟩ := hbound L T hT ε R hLR hfat
  let U := diagonalEuclidean ⁻¹' ballUnion centers R.val
  let P := coverageCells L (triangleSupport T) U
  have heps : C*ε.val ≤ η/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hε
    nlinarith
  have hradius : C*((L:ℝ)/R.val) ≤ η/2 := by
    have hh : 2*C*(L:ℝ)/η ≤ R.val := by
      dsimp [R₀] at hR
      nlinarith [hC,hL]
    have hh' := (div_le_iff₀ hη).mp hh
    apply (mul_le_mul_iff_right₀ R.property).mp
    have he : R.val*(C*((L:ℝ)/R.val)) = C*(L:ℝ) := by
      field_simp [ne_of_gt R.property] <;> ring
    rw [he]
    nlinarith
  have hm : ((triangleSupport T \ P.biUnion (cellTriangles L)).card:ℝ) ≤
      η*(triangleSupport T).card := by
    apply hmiss.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  refine ⟨P,hsub,hdisj,hm,?_⟩
  intro Q
  refine ⟨?_,fun p _ v hv => coveragePlacedInterior_neighbors L Q p hv⟩
  have hi := coveragePacking_interior_loss L (triangleSupport T) P hsub Q
  have hc : 0 ≤ ((triangleSupport T).card:ℝ) := by positivity
  have he : 8/(L:ℝ) = 8*(L:ℝ)⁻¹ := by ring
  rw [he] at hi
  nlinarith

end
end TiltedIsing.Impl.Lozenge

/-!
## `lem:fat-coverage`

```lean
theorem fatCoverage :
    ∀ η : ℝ, 0 < η → ∀ L : ℕ+, ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧
    ∀ (T : Finset (HexVertex × HexVertex)), (∀ e ∈ T, honeycomb.Adj e.1 e.2) →
    ∀ ε R : {x : ℝ // 0 < x}, ε.val ≤ ε₀ → R₀ ≤ R.val →
    IsFat (coveredRegion (T : Set _)) ε R →
    ∃ P : Finset HexCoord,
      (∀ p ∈ P, cellTriangles L p ⊆ triangleSupport T) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (cellTriangles L p) (cellTriangles L q)) ∧
      (((triangleSupport T \ P.biUnion (cellTriangles L)).card:ℝ) ≤ η*(triangleSupport T).card) ∧
      (∀ Q : PlaneHoneycombMatching,
        (((triangleSupport T \ P.biUnion (coveragePlacedInterior L Q)).card:ℝ) ≤
          8*(η + (L:ℝ)⁻¹)*(triangleSupport T).card) ∧
        (∀ p ∈ P, ∀ v ∈ coveragePlacedInterior L Q p,
          v ∈ coveragePlacedPatch L Q p ∧
          ∀ w, honeycomb.Adj v w → w ∈ coveragePlacedPatch L Q p))
```

* Every η > 0 and fixed positive side L: the initial `∀ η`, positivity,
  and `∀ L : ℕ+`.
* Sufficiently small ε and sufficiently large R: `∃ ε₀ R₀`, both positive,
  then `ε.val ≤ ε₀` and `R₀ ≤ R.val`. The proof takes
  ε₀ = η/(2C), R₀ = CL + 2CL/η, with the absolute geometric C.
* Source fat support: the actual `coveredRegion` of the finite
  honeycomb lozenge set `T`, valid lozenges `hT`, and `IsFat ... ε R`.
  No extension of T to a full tiling is assumed.
* Support vertices S: `triangleSupport T` on the honeycomb carrier.
* Disjoint translates of Q_L contained in S: the returned cell set `P`,
  its containment clause and pairwise disjointness clause; `cellTriangles`
  is the side-L fundamental-cell square, translated by Lp.
* Miss at most η|S| vertices: the first cardinality inequality.
* Place D_L in each selected square: `coveragePlacedPatch L Q p` is the
  translate of the source boundary-deleted patch `entropyInterior L Q`.
* Genuine interior vertices: `coveragePlacedInterior`; the last clause
  explicitly proves membership and membership of every lattice neighbor.
* At most C(η+L⁻¹)|S| outside interiors: the last cardinality bound,
  with absolute C = 8 independent of every parameter and sample.
* The geometry is proved for EVERY sample `Q`, so in particular for
  the entropy-selected sample. No entropy or pressure estimate is a premise.
* Qualification: this theorem does not claim an unconditional entropy
  lower bound or unconditional existence of an entropy-optimal sample.
  Applying it to a sample satisfying the full `lem:entropy-patch` entropy
  estimate retains that node's dependence on external inputs. The geometric coverage itself does not need those inputs.

-/
