-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletEndpoints
public import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletEndpoints
import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Rows
import TiltedIsing.Impl.Lozenge.TorusHeight
import Mathlib.Tactic

/-! # Source factors on the lifted sampled ultraviolet tree -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped BigOperators Classical

/-- The original black and white sites of the fixed finite source set. -/
@[expose] noncomputable def hmsosSampledUVSourceSupport
    (E : Finset CoefficientRgEdge) : Finset HexVertex :=
  E.biUnion fun e => {(torusFirstStepSourceEdge e).1, (torusFirstStepSourceEdge e).2}

/-- The fixed source footprint has diameter at most half the shape systole
beyond a cutoff chosen before the torus, weight, twist and source amplitude.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceSupport_cutoff (H : ℝ) (hH : 0 < H)
    (E : Finset CoefficientRgEdge) :
    ∃ N : ℕ, ∀ (T : RGTorusShape), N ≤ (T.scale : ℕ) →
      finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst)
        ≤ (T.scale : ℝ) / (12 * H) := by
  obtain ⟨N, hN⟩ := exists_nat_ge
    (finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) * (12 * H))
  refine ⟨N, fun T hT => (le_div_iff₀ (by positivity)).2 (hN.trans ?_)⟩
  exact_mod_cast hT

private theorem sampledUVLiftedChart_injOn_or_weighted
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (P : Fin (r + 1) → Finset HexVertex)
    (hP : ∀ v, (P v).Nonempty) (B : Finset HexVertex)
    (hB : finsetDiam torusFirstStepHexNorm (B.image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    (root : Fin (r + 1)) (a : HexVertex) (ha : a ∈ P root) (hab : a ∈ B)
    (c : ℝ) (hc : 0 ≤ c) :
    let site v := (P v).image Prod.fst
    let line l := finsetPairDist torusFirstStepHexNorm (site (src l)) (site (dst l)) 0
    let diam v := finsetDiam torusFirstStepHexNorm (site v)
    let V := (Finset.univ.biUnion P) ∪ B
    Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (V : Set HexVertex) ∨
      Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) ≤
        (∏ l, Real.exp (c * Real.sqrt (line l))) * ∏ v, Real.exp (c * Real.sqrt (diam v)) := by
  intro site line diam V
  let systole : ℝ := (T.scale : ℝ) / (6 * F.shapeConstant)
  let L := (∑ l, line l) + ∑ v, diam v
  have hsystole : 0 < systole := by
    have hs : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    exact div_pos hs (by have := F.shapeConstant_pos; positivity)
  have hline (l) : 0 ≤ line l :=
    finsetPairDist_nonneg torusFirstStepHexNorm_nonneg _ _ _
  have hdiam (v) : 0 ≤ diam v := finsetDiam_nonneg torusFirstStepHexNorm_nonneg _
  have hL : 0 ≤ L := add_nonneg (Finset.sum_nonneg fun l _ => hline l)
    (Finset.sum_nonneg fun v _ => hdiam v)
  have hB' : finsetDiam torusFirstStepHexNorm (B.image Prod.fst) ≤ systole / 2 := by
    convert hB using 1
    dsimp only [systole]
    ring
  have hpath {u v x y} (hx : x ∈ P u) (hy : y ∈ P v) :
      torusFirstStepHexNorm (x.1 - y.1) ≤ 2 * L := by
    simpa only [site, line, diam, L, sub_zero, add_zero] using
      wickSpanningTree_setPathBound torusFirstStepHexNorm torusFirstStepHexNorm_nonneg
        torusFirstStepHexNorm_add_le torusFirstStepHexNorm_neg S hS src dst hends site
        (fun _ => 0) (fun l => ⟨(hP (src l)).image _, (hP (dst l)).image _⟩)
        u v (Finset.mem_image_of_mem Prod.fst hx) (Finset.mem_image_of_mem Prod.fst hy)
  have hcross {v x y} (hx : x ∈ P v) (hy : y ∈ B) :
      torusFirstStepHexNorm (x.1 - y.1) ≤ 2 * L + systole / 2 := by
    rw [show x.1 - y.1 = (x.1 - a.1) + (a.1 - y.1) by abel]
    exact (torusFirstStepHexNorm_add_le _ _).trans
      (add_le_add (hpath hx ha) ((le_finsetDiam torusFirstStepHexNorm
        (Finset.mem_image_of_mem Prod.fst hab) (Finset.mem_image_of_mem Prod.fst hy)).trans hB'))
  have hbound {x y} (hx : x ∈ V) (hy : y ∈ V) :
      torusFirstStepHexNorm (x.1 - y.1) ≤ 2 * L + systole / 2 := by
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨v, _, hyv⟩ := Finset.mem_biUnion.mp hy
        exact (hpath hxu hyv).trans (by linarith)
      · exact hcross hxu hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨v, _, hyv⟩ := Finset.mem_biUnion.mp hy
        rw [← neg_sub, torusFirstStepHexNorm_neg]
        exact hcross hyv hx
      · exact (le_finsetDiam torusFirstStepHexNorm (Finset.mem_image_of_mem Prod.fst hx)
          (Finset.mem_image_of_mem Prod.fst hy)).trans (hB'.trans (by linarith))
  by_cases hshort : L < systole / 4
  · left
    intro x hx y hy hxy
    obtain ⟨hp, hc'⟩ := (quotientHex_eq_iff _ x y).mp hxy
    by_contra hne
    have hn : x.1 - y.1 ≠ 0 := fun hz => hne (Prod.ext (sub_eq_zero.mp hz) hc')
    have hsys : systole ≤ torusFirstStepHexNorm (x.1 - y.1) :=
      torusFirstStep_systole_momentumNorm F hT _ hp hn
    linarith [hbound hx hy]
  · right
    have hsqrt : Real.sqrt L ≤ (∑ l, Real.sqrt (line l)) + ∑ v, Real.sqrt (diam v) :=
      (real_sqrt_add_le_add_sqrt (Finset.sum_nonneg fun l _ => hline l)
        (Finset.sum_nonneg fun v _ => hdiam v)).trans
        (add_le_add (real_sqrt_sum_le_sum_sqrt Finset.univ line hline)
          (real_sqrt_sum_le_sum_sqrt Finset.univ diam hdiam))
    have hscale : (T.scale : ℝ) / (24 * F.shapeConstant) = systole / 4 := by
      dsimp only [systole]
      ring
    rw [hscale, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum,
      ← mul_add]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (le_of_not_gt hshort)).trans hsqrt) hc)

private theorem sampledUVInputSourceEdges_project {T : RGTorusShape}
    {S : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesPlanarInput)
    (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = q.elim Sum.inl (fun e => Sum.inr e.val)) :
    torusFirstTreesInputSourceEdges q = p.edges.image (rgPlanarEdgeOrbit T) := by
  cases p with
  | inl P =>
    cases q with
    | inl Q =>
      change Sum.inl (torusFirstTrees_projectPlanarPattern T P hi) = Sum.inl Q at hq
      exact (congrArg Subtype.val (Sum.inl.inj hq)).symm
    | inr e => cases hq
  | inr f =>
    cases q with
    | inl Q => cases hq
    | inr e =>
      have he : rgPlanarEdgeOrbit T f.val = e.val := Sum.inr.inj hq
      simp [torusFirstTreesInputSourceEdges, TorusFirstTreesPlanarInput.edges, he]

/-- A specified physical source edge incident to a projected input
determines a period shift of that input. The selected pair lifts to both
original source endpoints. This applies to interaction marks and free
quadratic edges. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedSourceEdge_exists_lift {T : RGTorusShape}
    {S : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesPlanarInput)
    (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = q.elim Sum.inl (fun e => Sum.inr e.val))
    (f : CoefficientRgEdge)
    (hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f) ∈ torusFirstTreesInputSourceEdges q) :
    ∃ e ∈ p.edges, ∃ d : rgPeriodLattice T.basis,
      rgTranslatePlanarEdge d.val e = torusFirstStepSourceEdge f := by
  let g := torusFirstStepSourceEdge f
  have hg : honeycomb.Adj g.1 g.2 := (honeycomb_adj_black_iff f.1 _).mpr ⟨f.2, rfl⟩
  have hgb : g.1.2 = true := rfl
  rw [sampledUVInputSourceEdges_project p q hi hq] at hf
  obtain ⟨e, he, ho⟩ := Finset.mem_image.mp hf
  obtain ⟨he', heb, _, _⟩ := p.edges_spec he
  have hends := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hg he' hgb heb ho.symm
  obtain ⟨hd, _⟩ := (quotientHex_eq_iff _ _ _).mp hends.1
  let d : rgPeriodLattice T.basis := ⟨g.1.1 - e.1.1, hd⟩
  have hblack : translateHex d.val e.1 = g.1 := by
    exact Prod.ext (by change e.1.1 + (g.1.1 - e.1.1) = g.1.1; abel) (heb.trans hgb.symm)
  have hdir : edgeOrientation e.1 e.2 = edgeOrientation g.1 g.2 := congrArg Prod.snd ho
  have ht := lozengeNeighbor_translate d.val e.1 (edgeOrientation e.1 e.2)
  rw [lozengeNeighbor_edgeOrientation he', hblack, hdir, lozengeNeighbor_edgeOrientation hg] at ht
  exact ⟨e, he, d, Prod.ext hblack ht.symm⟩

/-- A marked edge occurrence that disagrees with its projected occurrence
pays the same lifted-tree spatial weight as a source-factor difference.
The root is anchored at an original source site, so the weight is charged
to the tree and its input supports. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceEdge_mem_or_weighted
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (E : Finset CoefficientRgEdge)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hp : ∀ v, (p v).support.Nonempty)
    (root : Fin (r + 1)) (a : HexVertex) (ha : a ∈ (p root).support)
    (ham : a ∈ hmsosSampledUVSourceSupport E) (c : ℝ) (hc : 0 ≤ c)
    (v : Fin (r + 1)) (f : CoefficientRgEdge) (hf : f ∈ E)
    (hproj : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f) ∈
      (p v).edges.image (rgPlanarEdgeOrbit T)) :
    let site u := (p u).support.image Prod.fst
    let line l := finsetPairDist torusFirstStepHexNorm (site (src l)) (site (dst l)) 0
    let diam u := finsetDiam torusFirstStepHexNorm (site u)
    torusFirstStepSourceEdge f ∈ (p v).edges ∨
      Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) ≤
        (∏ l, Real.exp (c * Real.sqrt (line l))) * ∏ u, Real.exp (c * Real.sqrt (diam u)) := by
  intro site line diam
  rcases sampledUVLiftedChart_injOn_or_weighted F T hT S hS src dst hends
      (fun v => (p v).support) hp (hmsosSampledUVSourceSupport E) hE root a ha ham c hc with hV | hw
  · left
    obtain ⟨e, he, ho⟩ := Finset.mem_image.mp hproj
    obtain ⟨hea, heb, he₁, he₂⟩ := (p v).edges_spec he
    have hfa : honeycomb.Adj (torusFirstStepSourceEdge f).1 (torusFirstStepSourceEdge f).2 :=
      (honeycomb_adj_black_iff f.1 _).mpr ⟨f.2, rfl⟩
    have hh := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hea hfa heb rfl ho
    have hsub : (p v).support ⊆
        (Finset.univ.biUnion (fun v => (p v).support)) ∪ hmsosSampledUVSourceSupport E :=
      fun x hx => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩)
    have hf₁ : (torusFirstStepSourceEdge f).1 ∈ hmsosSampledUVSourceSupport E :=
      Finset.mem_biUnion.mpr ⟨f, hf, by simp⟩
    have hf₂ : (torusFirstStepSourceEdge f).2 ∈ hmsosSampledUVSourceSupport E :=
      Finset.mem_biUnion.mpr ⟨f, hf, by simp⟩
    have heq : e = torusFirstStepSourceEdge f := Prod.ext
      (hV (hsub he₁) (Finset.mem_union_right _ hf₁) hh.1)
      (hV (hsub he₂) (Finset.mem_union_right _ hf₂) hh.2)
    exact heq ▸ he
  · exact Or.inr hw

/-- The difference between evaluating a source increment on the torus
and on the actual lifted planar inputs carries the ultraviolet winding
weight. On a short lift it is zero. In the other case the spatial
reserve on the tree lines and the input diameters pays for the sum of
the two marked increments. The marked root is a fixed physical source
site in the lifted tuple. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceIncrement_lift_difference_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hE : finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
      (T.scale : ℝ) / (12 * F.shapeConstant))
    (p : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hp : ∀ v, (p v).support.Nonempty)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (root : Fin (r + 1)) (a : HexVertex) (ha : a ∈ (p root).support)
    (ham : a ∈ hmsosSampledUVSourceSupport E) (c : ℝ) (hc : 0 ≤ c) :
    let site v := (p v).support.image Prod.fst
    let line l := finsetPairDist torusFirstStepHexNorm (site (src l)) (site (dst l)) 0
    let diam v := finsetDiam torusFirstStepHexNorm (site v)
    let q v := (p v).project T (hi v)
    let torus (B : CoefficientRgFiniteSource E) := ∏ v, (q v).elim
      (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
      (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let plane (B : CoefficientRgFiniteSource E) := ∏ v,
      (p v).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    let ΔT := torus A - torus 0
    let ΔP := plane A - plane 0
    Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) * ‖ΔT - ΔP‖ ≤
      ((∏ l, Real.exp (c * Real.sqrt (line l))) * ∏ v, Real.exp (c * Real.sqrt (diam v))) *
        (‖ΔT‖ + ‖ΔP‖) := by
  intro site line diam q torus Eₚ plane ΔT ΔP
  rcases sampledUVLiftedChart_injOn_or_weighted F T hT S hS src dst hends
      (fun v => (p v).support) hp (hmsosSampledUVSourceSupport E) hE root a ha ham c hc with hV | hw
  · let V := (Finset.univ.biUnion fun v => (p v).support) ∪ hmsosSampledUVSourceSupport E
    have hEq (B : CoefficientRgFiniteSource E) : torus B = plane B := by
      apply Finset.prod_congr rfl
      intro v _
      have hsub : (p v).support ⊆ V := fun x hx =>
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩)
      have hsrc e (he : e ∈ E) :
          (torusFirstStepSourceEdge e).1 ∈ V ∧ (torusFirstStepSourceEdge e).2 ∈ V := by
        constructor <;> apply Finset.mem_union_right _
        · exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
      exact sampledUV_project_sourceFactor T E B V hsrc hV (p v) hsub
    rw [show ΔT = ΔP by simp only [ΔT, ΔP, hEq], sub_self, norm_zero, mul_zero]
    positivity
  · exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity))

end TiltedIsing.Impl.Transfer

end
