-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletMarkedHistories
import Mathlib.Tactic

/-! # Rooting the regular ultraviolet source sum at a projected occurrence -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped BigOperators Classical

private theorem sampledUVTranslateInput_edges (z : HexCoord) (p : TorusFirstTreesPlanarInput) :
    (hmsosSampledUVTranslateInput z p).edges = p.edges.image (rgTranslatePlanarEdge z) := by
  cases p with
  | inl P => exact firstBulkTranslatePattern_edges z P
  | inr e => exact (Finset.image_singleton _ _).symm

/-- An occurrence of the specified edge in the projected input pins a unique
common translation of an injective lift. The translation puts both endpoints
at the original source edge. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceEdge_existsUnique_period
    (T : RGTorusShape) (p : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (f : CoefficientRgEdge)
    (hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f) ∈ p.edges.image (rgPlanarEdgeOrbit T)) :
    ∃! z : rgPeriodLattice T.basis,
      torusFirstStepSourceEdge f ∈ (hmsosSampledUVTranslateInput z.val p).edges := by
  let g := torusFirstStepSourceEdge f
  have hg : honeycomb.Adj g.1 g.2 := (honeycomb_adj_black_iff f.1 _).mpr ⟨f.2, rfl⟩
  obtain ⟨e, he, ho⟩ := Finset.mem_image.mp hf
  obtain ⟨hea, heb, he₁, he₂⟩ := p.edges_spec he
  have hends := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hg hea rfl heb ho.symm
  obtain ⟨hd, _⟩ := (quotientHex_eq_iff _ _ _).mp hends.1
  let z : rgPeriodLattice T.basis := ⟨g.1.1 - e.1.1, hd⟩
  have hb : translateHex z.val e.1 = g.1 := by
    exact Prod.ext (by change e.1.1 + (g.1.1 - e.1.1) = g.1.1; abel) heb
  have hdir : edgeOrientation e.1 e.2 = edgeOrientation g.1 g.2 := congrArg Prod.snd ho
  have hw := lozengeNeighbor_translate z.val e.1 (edgeOrientation e.1 e.2)
  rw [lozengeNeighbor_edgeOrientation hea, hb, hdir, lozengeNeighbor_edgeOrientation hg] at hw
  have hz : rgTranslatePlanarEdge z.val e = g := Prod.ext hb hw.symm
  refine ⟨z, ?_, ?_⟩
  · change g ∈ (hmsosSampledUVTranslateInput z.val p).edges
    rw [sampledUVTranslateInput_edges]
    exact Finset.mem_image.mpr ⟨e, he, hz⟩
  intro z' hz'
  change g ∈ (hmsosSampledUVTranslateInput z'.val p).edges at hz'
  rw [sampledUVTranslateInput_edges] at hz'
  obtain ⟨e', he', ht⟩ := Finset.mem_image.mp hz'
  obtain ⟨hea', heb', he₁', he₂'⟩ := p.edges_spec he'
  have ho' : rgPlanarEdgeOrbit T e' = rgPlanarEdgeOrbit T g := by
    rw [← torusFirstStep_periodTranslate_edgeOrbit T z' e' heb', ht]
  have hends' := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hea' hea heb' heb (ho'.trans ho.symm)
  have heq : e' = e := Prod.ext (hi he₁' he₁ hends'.1) (hi he₂' he₂ hends'.2)
  subst e'
  apply Subtype.ext
  exact add_left_cancel (show e.1.1 + z'.val = e.1.1 + z.val from
    congrArg (fun x : HexVertex × HexVertex => x.1.1) (ht.trans hz.symm))

private theorem sampledUV_planarSource_eq_zero_of_absent
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (p : TorusFirstTreesPlanarInput)
    (h : ∀ f ∈ E, torusFirstStepSourceEdge f ∉ p.edges) :
    p.sourceFactor (E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding)
      (A ∘ (Finset.equivMap _ E).symm) =
    p.sourceFactor (E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding)
      ((0 : CoefficientRgFiniteSource E) ∘ (Finset.equivMap _ E).symm) := by
  let pE := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
  have hzero (B : CoefficientRgFiniteSource E) (g : HexVertex × HexVertex) (hg : g ∈ p.edges) :
      torusFirstTreesPlanarSource pE (B ∘ (Finset.equivMap _ E).symm) g = 0 := by
    unfold torusFirstTreesPlanarSource
    apply Finset.sum_eq_zero
    intro t _
    have ht : t.val ∈ E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding := t.property
    obtain ⟨f, hf, he⟩ := Finset.mem_map.mp ht
    have hne : t.val.val ≠ g := by
      intro hh
      have hfg : torusFirstStepSourceEdge f = g :=
        (congrArg (fun a : TorusFirstTreesPlanarSourceEdge => a.val) he).trans hh
      exact h f hf (hfg.symm ▸ hg)
    simp [hne]
  cases hp : p with
  | inl P =>
    unfold TorusFirstTreesPlanarInput.sourceFactor rgPlanarPatternSourceMultiplier
    apply Finset.prod_congr rfl
    intro e he
    have hem : e ∈ p.edges := hp ▸ he
    rw [hzero A e hem, hzero 0 e hem]
  | inr e =>
    have hem : e.val ∈ p.edges := by rw [hp]; exact Finset.mem_singleton_self _
    simpa only [TorusFirstTreesPlanarInput.sourceFactor, pE] using
      congrArg (fun z : ℂ => Complex.exp z - 1) ((hzero A e.val hem).trans (hzero 0 e.val hem).symm)

private theorem sampledUV_planarMark_of_ne {n : ℕ}
    (p : Fin n → TorusFirstTreesPlanarInput) (E : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource E)
    (h : (∏ v, (p v).sourceFactor (E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding)
        (A ∘ (Finset.equivMap _ E).symm)) ≠
      ∏ v, (p v).sourceFactor (E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding)
        ((0 : CoefficientRgFiniteSource E) ∘ (Finset.equivMap _ E).symm)) :
    ∃ v, ∃ f ∈ E, torusFirstStepSourceEdge f ∈ (p v).edges := by
  by_contra! hnone
  exact h (Finset.prod_congr rfl fun v _ => sampledUV_planarSource_eq_zero_of_absent E A (p v) (hnone v))

private theorem sampledUVPeriodMark {T : RGTorusShape}
    (z : rgPeriodLattice T.basis) (p : TorusFirstTreesPlanarInput) (f : CoefficientRgEdge)
    (hf : torusFirstStepSourceEdge f ∈ (hmsosSampledUVTranslateInput z.val p).edges) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f) ∈ p.edges.image (rgPlanarEdgeOrbit T) := by
  rw [sampledUVTranslateInput_edges] at hf
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hf
  have hb := (p.edges_spec he).2.1
  exact Finset.mem_image.mpr ⟨e, he,
    (torusFirstStep_periodTranslate_edgeOrbit T z e hb).symm.trans (congrArg (rgPlanarEdgeOrbit T) heq)⟩

/-- There is a finite set of common translates supporting the planar source
increment. The support bound counts the labelled input–source incidences and
is uniform on the entire source polydisc, including coincident projected
source edges. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceIncrement_period_support {n : ℕ} (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex)) :
    ∃ U : Finset (rgPeriodLattice T.basis), U.card ≤ n * E.card ∧
      ∀ (A : CoefficientRgFiniteSource E) (z : rgPeriodLattice T.basis), z ∉ U →
        let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
        let P (B : CoefficientRgFiniteSource E) := ∏ v,
          (hmsosSampledUVTranslateInput z.val (p v)).sourceFactor Eₚ
            (B ∘ (Finset.equivMap _ E).symm)
        P A = P 0 := by
  let m (vf : Fin n × E) := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge vf.2.val) ∈
    (p vf.1).edges.image (rgPlanarEdgeOrbit T)
  let M := Finset.univ.filter m
  have hpin (vf : M) := hmsosSampledUVSourceEdge_existsUnique_period T (p vf.val.1)
    (hi vf.val.1) vf.val.2.val (Finset.mem_filter.mp vf.property).2
  let z (vf : M) := Classical.choose (hpin vf)
  let U := M.attach.image z
  refine ⟨U, ?_, ?_⟩
  · calc
      U.card ≤ M.attach.card := Finset.card_image_le
      _ = M.card := Finset.card_attach
      _ ≤ n * E.card := by
        simpa [M] using (Finset.card_filter_le (Finset.univ : Finset (Fin n × E)) m)
  · intro A d hd pE P
    by_contra hne
    obtain ⟨v, f, hf, hmem⟩ := sampledUV_planarMark_of_ne
      (fun v => hmsosSampledUVTranslateInput d.val (p v)) E A hne
    have hm : m (v, ⟨f, hf⟩) := sampledUVPeriodMark d (p v) f hmem
    let vf : M := ⟨(v, ⟨f, hf⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    have heq : d = z vf := (Classical.choose_spec (hpin vf)).2 d hmem
    exact hd (Finset.mem_image.mpr ⟨vf, Finset.mem_attach _ _, heq.symm⟩)

private theorem sampledUVTranslateInput_zero (p : TorusFirstTreesPlanarInput) :
    hmsosSampledUVTranslateInput 0 p = p := by
  cases p with
  | inl P =>
    apply congrArg Sum.inl
    apply hmsosRgPlanarEdges_injective
    rw [firstBulkTranslatePattern_edges]
    have hzero : rgTranslatePlanarEdge 0 = id := by
      funext e
      simp [rgTranslatePlanarEdge, translateHex]
    rw [hzero, Finset.image_id]
  | inr e =>
    apply congrArg Sum.inr
    apply Subtype.ext
    simp [rgTranslatePlanarEdge, translateHex]

/-- A nonzero centered coefficient at the positive projected radius yields
a physical mark on the signed torus tuple. Any regular planar lift can
be translated at that occurrence, leaving all projections unchanged.
This choice is made using the radius and the labelled input tuple.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceRoot_exists {n : ℕ} (T : RGTorusShape)
    (E : Finset CoefficientRgEdge) (ρ : ℝ)
    (p : Fin n → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((p v).support : Set HexVertex))
    (q : Fin n → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hproj : ∀ v, (p v).project T (hi v) = (q v).elim Sum.inl (fun e => Sum.inr e.val))
    (hm : hmsosSampledUVTupleSource q (torusFirstStepProjectSources T E fun _ => (ρ : ℂ)) ≠
      hmsosSampledUVTupleSource q 0) :
    ∃ (root : Fin n) (f : E), ∃! z : rgPeriodLattice T.basis,
      torusFirstStepSourceEdge f.val ∈ (hmsosSampledUVTranslateInput z.val (p root)).edges := by
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let B : RGTorusEdgeOrbit T → ℂ := torusFirstStepProjectSources T E fun _ => (ρ : ℂ)
  have hB (e : RGTorusEdgeOrbit T) (he : e ∉ S) : B e = 0 := by
    unfold B torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro f _
    have hf : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f.val) ≠ e := fun h =>
      he (Finset.mem_image.mpr ⟨f.val, f.property, h⟩)
    rw [ite_eq_right hf]
  obtain ⟨v, e, he, _, hq, _⟩ := hmsosSampledUVTupleSource_exists_root_of_ne q B hB hm
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  have hsrc := hmsosSampledUVProjectedSourceEdge_exists_lift (p v) (q v) (hi v) (hproj v) f hq
  obtain ⟨g, hg, d, hd⟩ := hsrc
  have hocc : torusFirstStepSourceEdge f ∈ (hmsosSampledUVTranslateInput d.val (p v)).edges := by
    rw [sampledUVTranslateInput_edges]
    exact Finset.mem_image.mpr ⟨g, hg, hd⟩
  exact ⟨v, ⟨f, hf⟩,
    hmsosSampledUVSourceEdge_existsUnique_period T (p v) (hi v) f (sampledUVPeriodMark d (p v) f hocc)⟩

/-- A nonzero common translate contributing to the physical planar increment
must miss at least one projected occurrence on the pinned lift. Thus it
spends the lifted-tree spatial reserve. The root is pinned at an original
edge, and all amplitudes use this same placement. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceIncrement_offRoot_le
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
    (root : Fin (r + 1)) (f : E) (hf : torusFirstStepSourceEdge f.val ∈ (p root).edges)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) (c : ℝ) (hc : 0 ≤ c)
    (z : rgPeriodLattice T.basis) (hz : z ≠ 0) :
    let site v := (p v).support.image Prod.fst
    let line l := finsetPairDist torusFirstStepHexNorm (site (src l)) (site (dst l)) 0
    let diam v := finsetDiam torusFirstStepHexNorm (site v)
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let shifted (B : CoefficientRgFiniteSource E) := ∏ v,
      (hmsosSampledUVTranslateInput z.val (p v)).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) *
      ‖shifted A - shifted 0‖ ≤
      ((∏ l, Real.exp (c * Real.sqrt (line l))) * ∏ v, Real.exp (c * Real.sqrt (diam v))) *
        hmsosSampledUVProjectedSourceMajorant T E ρ p hi := by
  intro site line diam Eₚ shifted
  let lift v := hmsosSampledUVTranslateInput z.val (p v)
  let hi' v := sampledUVTranslateInput_injective T z (p v) (hi v)
  have ⟨_, hmajor⟩ :=
    hmsosSampledUVSourceIncrements_le_projectedMajorant T E ρ hρ A hA lift hi'
  have hM : hmsosSampledUVProjectedSourceMajorant T E ρ lift hi' =
      hmsosSampledUVProjectedSourceMajorant T E ρ p hi := by
    have hproj (v : Fin (r + 1)) := sampledUVTranslateInput_project T z (p v) (hi v)
    simp only [hmsosSampledUVProjectedSourceMajorant, lift, hproj]
  change ‖shifted A - shifted 0‖ ≤ _ at hmajor
  rw [hM] at hmajor
  by_cases hsame : shifted A = shifted 0
  · rw [hsame, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (norm_nonneg _ |>.trans hmajor)
  obtain ⟨v, g, hg, hmark⟩ := sampledUV_planarMark_of_ne lift E A hsame
  have hproj := sampledUVPeriodMark z (p v) g hmark
  have ha : (torusFirstStepSourceEdge f.val).1 ∈ (p root).support :=
    ((p root).edges_spec hf).2.2.1
  have ham : (torusFirstStepSourceEdge f.val).1 ∈ hmsosSampledUVSourceSupport E :=
    Finset.mem_biUnion.mpr ⟨f.val, f.property, by simp⟩
  rcases hmsosSampledUVSourceEdge_mem_or_weighted F T hT S hS src dst hends
    E hE p hp root (torusFirstStepSourceEdge f.val).1 ha ham c hc v g hg hproj with hg₀ | hcost
  · obtain ⟨d, _, hd⟩ := hmsosSampledUVSourceEdge_existsUnique_period T (p v) (hi v) g hproj
    have hzero : torusFirstStepSourceEdge g ∈ (hmsosSampledUVTranslateInput
        ((0 : rgPeriodLattice T.basis).val) (p v)).edges := by
      simpa only [AddSubgroup.coe_zero, sampledUVTranslateInput_zero] using hg₀
    exact (hz ((hd z hmark).trans (hd 0 hzero).symm)).elim
  · exact (mul_le_mul_of_nonneg_right hcost (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hmajor (by positivity))

/-- The source factor of a projected regular tuple can be compared with the
sum of the planar source factors over all common period translations. The
reference lift is pinned at one original source edge. Every other contributing
translate pays a winding mark, with at most one translate for each labelled
input–source incidence. The planar increments are centered before summation.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSourceIncrement_period_tsum_le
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
    (root : Fin (r + 1)) (f : E) (hf : torusFirstStepSourceEdge f.val ∈ (p root).edges)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ‖A‖ ≤ ρ) (c : ℝ) (hc : 0 ≤ c) :
    let site v := (p v).support.image Prod.fst
    let line l := finsetPairDist torusFirstStepHexNorm (site (src l)) (site (dst l)) 0
    let diam v := finsetDiam torusFirstStepHexNorm (site v)
    let cost := (∏ l, Real.exp (c * Real.sqrt (line l))) * ∏ v, Real.exp (c * Real.sqrt (diam v))
    let q v := (p v).project T (hi v)
    let torus (B : CoefficientRgFiniteSource E) := ∏ v, (q v).elim
      (fun Q => rgTorusPatternSourceMultiplier Q (torusFirstStepProjectSources T E B))
      (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
    let Eₚ := E.map torusFirstTreesPlanarSourceEquiv.symm.toEmbedding
    let shifted (z : rgPeriodLattice T.basis) (B : CoefficientRgFiniteSource E) := ∏ v,
      (hmsosSampledUVTranslateInput z.val (p v)).sourceFactor Eₚ (B ∘ (Finset.equivMap _ E).symm)
    let ΔP z := shifted z A - shifted z 0
    Summable (fun z => ‖ΔP z‖) ∧
      Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant))) *
        ‖(torus A - torus 0) - ∑' z, ΔP z‖ ≤
        (((r + 1 : ℕ) : ℝ) * E.card + 2) *
          (cost * hmsosSampledUVProjectedSourceMajorant T E ρ p hi) := by
  intro site line diam cost q torus Eₚ shifted ΔP
  let Γ := rgPeriodLattice T.basis
  let rate := Real.exp (c * Real.sqrt ((T.scale : ℝ) / (24 * F.shapeConstant)))
  let M := hmsosSampledUVProjectedSourceMajorant T E ρ p hi
  obtain ⟨U, hcard, hU⟩ := hmsosSampledUVSourceIncrement_period_support T E p hi
  have hzero (z : Γ) (hz : z ∉ U) : ΔP z = 0 := sub_eq_zero.mpr (hU A z hz)
  refine ⟨summable_of_ne_finset_zero (s := U) (fun z hz => by rw [hzero z hz, norm_zero]), ?_⟩
  have hsum : (∑' z, ΔP z) = ΔP 0 + ∑ z ∈ U.erase 0, ΔP z := by
    rw [tsum_eq_sum (s := insert 0 U)]
    · calc
        _ = ∑ z ∈ insert 0 (U.erase 0), ΔP z := by rw [Finset.insert_erase_eq_insert]
        _ = _ := Finset.sum_insert (Finset.notMem_erase 0 U)
    · exact fun z hz => hzero z (fun hzU => hz (Finset.mem_insert_of_mem hzU))
  have ⟨hT₀, hP₀⟩ := hmsosSampledUVSourceIncrements_le_projectedMajorant T E ρ hρ A hA p hi
  have hTor : ‖torus A - torus 0‖ ≤ M := hT₀
  have hP : ‖ΔP 0‖ ≤ M := by
    simpa only [ΔP, shifted, AddSubgroup.coe_zero, sampledUVTranslateInput_zero, M] using hP₀
  have ha : (torusFirstStepSourceEdge f.val).1 ∈ (p root).support :=
    ((p root).edges_spec hf).2.2.1
  have ham : (torusFirstStepSourceEdge f.val).1 ∈ hmsosSampledUVSourceSupport E :=
    Finset.mem_biUnion.mpr ⟨f.val, f.property, by simp⟩
  have hbase := hmsosSampledUVSourceIncrement_lift_difference_le F T hT S hS src dst hends E A hE
    p hp hi root (torusFirstStepSourceEdge f.val).1 ha ham c hc
  have hbase' : rate * ‖torus A - torus 0 - ΔP 0‖ ≤ 2 * (cost * M) := by
    refine le_trans ?_ (show cost * (M + M) ≤ _ by rw [← two_mul M, mul_left_comm])
    have H : rate * ‖torus A - torus 0 - ΔP 0‖ ≤
        cost * (‖torus A - torus 0‖ + ‖ΔP 0‖) := by
      simpa only [rate, cost, line, diam, site, torus, q, ΔP, shifted, Eₚ,
        AddSubgroup.coe_zero, sampledUVTranslateInput_zero] using hbase
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add hTor hP) (by unfold cost; positivity))
  have hrem : rate * ‖∑ z ∈ U.erase 0, ΔP z‖ ≤ ((r + 1 : ℕ) : ℝ) * E.card * (cost * M) := by
    calc
      _ ≤ ∑ z ∈ U.erase 0, rate * ‖ΔP z‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
      _ ≤ ∑ _z ∈ U.erase 0, cost * M := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact hmsosSampledUVSourceIncrement_offRoot_le F T hT S hS src dst hends E A hE
          p hp hi root f hf ρ hρ hA c hc z (Finset.ne_of_mem_erase hz)
      _ ≤ _ := by
        have hU' : (U.erase 0).card ≤ (r + 1) * E.card := (Finset.card_erase_le).trans hcard
        rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU')
          (mul_nonneg (by unfold cost; positivity) ((norm_nonneg _).trans hP))
  rw [hsum, ← sub_sub]
  calc
    _ ≤ rate * ‖torus A - torus 0 - ΔP 0‖ + rate * ‖∑ z ∈ U.erase 0, ΔP z‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
    _ ≤ _ := (add_le_add hbase' hrem).trans_eq (by ring)

/-- Split the input-image lattice into relative periods and the common
period at a chosen root. The vertex labels are preserved. The construction
applies before any absolute values are taken in the signed planar sum.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] def hmsosSampledUVPeriodRootEquiv {Γ : Type*} [AddCommGroup Γ] {n : ℕ}
    (root : Fin n) :
    (Fin n → Γ) ≃ ({u : Fin n → Γ // u root = 0} × Γ) where
  toFun u := (⟨fun v => u v - u root, sub_self _⟩, u root)
  invFun u v := u.1.val v + u.2
  left_inv u := funext fun v => sub_add_cancel _ _
  right_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      funext v
      change u.1.val v + u.2 - (u.1.val root + u.2) = u.1.val v
      rw [u.1.property, zero_add, add_sub_cancel_right]
    · exact zero_add u.2 ▸ congrArg (· + u.2) u.1.property

/-- Absolute convergence permits summing the signed planar terms first
over common translations, with all relative input periods held fixed.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPeriodRoot_tsum {Γ : Type*} [AddCommGroup Γ] {n : ℕ}
    (root : Fin n) (k : (Fin n → Γ) → ℂ) (hk : Summable (fun d => ‖k d‖)) :
    (∑' d, k d) =
      ∑' u : {u : Fin n → Γ // u root = 0}, ∑' z : Γ, k (fun v => u.val v + z) := by
  let e := hmsosSampledUVPeriodRootEquiv (Γ := Γ) root
  rw [← e.symm.tsum_eq k]
  have hs : Summable (fun u => ‖k (e.symm u)‖) := e.symm.summable_iff.mpr hk
  have hs' := hs.of_norm
  have hrow (u : {u : Fin n → Γ // u root = 0}) :
      Summable fun z => k (e.symm (u, z)) :=
    hs'.comp_injective (fun _ _ he => congrArg Prod.snd he)
  exact hs'.tsum_prod' hrow

end TiltedIsing.Impl.Transfer

end
