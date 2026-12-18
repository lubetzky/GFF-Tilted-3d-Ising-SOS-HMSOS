-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
public import TiltedIsing.Impl.RG.FirstTreesFastSymmetric
public import TiltedIsing.Impl.RG.FirstTreesPatchSupport
import Mathlib.Tactic

/-! # The complete admissible pattern-tree series is uniformly small

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The original pattern tuples, all thin/fat envelope
choices, every labelled spanning tree and every rooted order factorial
are retained. The reflected supports are precisely those of the
canonical selected matrices, by `firstTreePatchSupport_eq_pattern`.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Combined actual thin/fat size envelopes, before aggregating supports. -/
noncomputable def firstTreeInputPatternActivity {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β K : ℝ) (ξ : Ξ) (pressure : ℝ) (P : RGPlanarPattern) : ℝ≥0∞ :=
  firstTreeThinPatternActivity F β K P + firstTreeFatPatternActivity F β ξ pressure P

theorem firstTreeInputPatternActivity_pushforward {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β K : ℝ) (ξ : Ξ) (pressure : ℝ) :
    firstTreeSupportActivity rgPlanarPatternSupportFinset
      (firstTreeInputPatternActivity F β K ξ pressure) =
        firstTreeInputSupportActivity F β K ξ pressure := by
  funext S
  unfold firstTreeSupportActivity firstTreeInputPatternActivity firstTreeInputSupportActivity
  exact ENNReal.tsum_add

/-- A lattice equivalence preserves each actual support attachment sum
when the common kernel is pulled back along the same map. -/
theorem firstTreeSupportEdge_image {X Y : Type*} [DecidableEq Y] (e : X ≃ Y)
    (k : Y → Y → ℝ≥0∞) (S T : Finset X) :
    firstTreeSupportEdge k (S.image e) (T.image e) =
      firstTreeSupportEdge (fun x y => k (e x) (e y)) S T := by
  unfold firstTreeSupportEdge
  rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_image (fun a _ b _ h => e.injective h)]

/-- Reflection preserves the entire original pattern-tree series, with
all input labels and attachment multiplicities unchanged. -/
theorem firstTreePatternSeries_image {P X Y : Type*} [DecidableEq Y]
    (e : X ≃ Y) (support : P → Finset X) (activity : P → ℝ≥0∞)
    (k : Y → Y → ℝ≥0∞) (x : Y) :
    firstTreePatternSeries (fun p => (support p).image e) activity k x =
      firstTreePatternSeries support activity (fun u v => k (e u) (e v)) (e.symm x) := by
  unfold firstTreePatternSeries
  apply tsum_congr
  intro r
  congr 1
  apply tsum_congr
  intro T
  apply tsum_congr
  intro p
  unfold firstTreePatternParentTerm
  have hmem : x ∈ (support (p 0)).image e ↔ e.symm x ∈ support (p 0) := by
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      rw [← he,e.symm_apply_apply]
      exact hy
    · intro h
      exact Finset.mem_image.mpr ⟨e.symm x,h,e.apply_symm_apply x⟩
  simp only [hmem,firstTreeSupportEdge_image]

/-- With the fixed actual fast kernel, the full original admissible
pattern-tree series is arbitrarily small at every reflected anchor.
This is a sum over actual patterns, not over replacement support labels. -/
theorem firstTreeAdmissiblePatternSeries_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (D : FirstIntegrationCutoff) (hd : D.d.val < firstIntegrationBoundaryScale D.weights) :
    ∃ a G : ℝ, 0 < a ∧ 0 < G ∧
      (∀ x, (∑' y, firstTreeFastEndpointEdges D a x y) ≤ ENNReal.ofReal G) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
        firstTreePatternSeries
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ pressure)
          (firstTreeFastEndpointEdges D a) root ≤ ENNReal.ofReal ε := by
  obtain ⟨a,G,ha,hG,hrow,_⟩ := firstTreeFastEndpointSupportSeries_small F K pressure hP D hd
  let k := fun x y => firstTreeFastEndpointEdges D a
    (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  have hrow' (x : HexVertex) : (∑' y, k x y) ≤ ENNReal.ofReal G := by
    exact (firstTreePatchVertexEquiv.tsum_eq (fun y =>
      firstTreeFastEndpointEdges D a (firstTreePatchVertexEquiv x) y)).le.trans
        (hrow (firstTreePatchVertexEquiv x))
  refine ⟨a,G,ha,hG,hrow,?_⟩
  intro ε hε
  filter_upwards [firstTreeActualLabelledSupportSeries_small F K pressure hP k G hG hrow' ε hε]
    with β hβsmall
  intro hβ ξ hξ root
  apply (firstTreePatternSeries_image firstTreePatchVertexEquiv
    rgPlanarPatternSupportFinset (firstTreeInputPatternActivity F β K ξ pressure)
    (firstTreeFastEndpointEdges D a) root).trans_le
  rw [firstTreePatternSeries_eq_supportSeries,firstTreeInputPatternActivity_pushforward]
  exact hβsmall hβ ξ hξ (firstTreePatchVertexEquiv.symm root)

end TiltedIsing.Impl.RG
