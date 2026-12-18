-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison

/-! # Finite chart reindexing for the first torus integration

A single chart projects a finite collection of rooted pieces without
identifying distinct inputs or output monomials (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge

universe u v

/-- Equal projected black-first dimers have equal projected endpoints. -/
theorem torusFirstTrees_orbitEndpoints_eq_of_blackFirst (T : RGTorusShape)
    {e f : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) (hf : honeycomb.Adj f.1 f.2)
    (heb : e.1.2 = true) (hfb : f.1.2 = true)
    (h : rgPlanarEdgeOrbit T e = rgPlanarEdgeOrbit T f) :
    quotientHex (rgPeriodLattice T.basis) e.1 = quotientHex (rgPeriodLattice T.basis) f.1 ∧
      quotientHex (rgPeriodLattice T.basis) e.2 = quotientHex (rgPeriodLattice T.basis) f.2 := by
  let L := rgPeriodLattice T.basis
  have black (z : HexVertex × HexVertex) (hz : z.1.2 = true) :
      (rgPlanarEdgeOrbit T z).1.val = quotientHex L z.1 := by
    simp [rgPlanarEdgeOrbit, hz, L]
  have white (z : HexVertex × HexVertex) (hz : z.1.2 = true)
      (ha : honeycomb.Adj z.1 z.2) :
      rgTorusEdgeWhiteEndpoint (rgPlanarEdgeOrbit T z) = quotientHex L z.2 := by
    unfold rgTorusEdgeWhiteEndpoint
    rw [black z hz, quotientNeighbor_mk]
    change quotientHex L (lozengeNeighbor z.1 (edgeOrientation z.1 z.2)) = _
    rw [lozengeNeighbor_edgeOrientation ha]
  exact ⟨(black e heb).symm.trans ((congrArg (fun a : RGTorusEdgeOrbit T => a.1.val) h).trans
    (black f hfb)), (white e heb he).symm.trans
    ((congrArg rgTorusEdgeWhiteEndpoint h).trans (white f hfb hf))⟩

private theorem input_eq_of_project_eq (T : RGTorusShape)
    (p q : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      ((p.support ∪ q.support : Finset HexVertex) : Set HexVertex))
    (hp : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (q.support : Set HexVertex))
    (h : TorusFirstTreesPlanarInput.project T p hp = TorusFirstTreesPlanarInput.project T q hq) : p = q := by
  cases p with
  | inl P =>
    cases q with
    | inl Q =>
      change Sum.inl (torusFirstTrees_projectPlanarPattern T P hp) =
        Sum.inl (torusFirstTrees_projectPlanarPattern T Q hq) at h
      have hE := congrArg Subtype.val (Sum.inl.inj h)
      change (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) =
        (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T) at hE
      have hmem (R : RGPlanarPattern) {e} (he : e ∈ rgPlanarPatternEdges R) :
          e.1 ∈ rgPlanarPatternSupportFinset R ∧ e.2 ∈ rgPlanarPatternSupportFinset R :=
        ⟨Finset.mem_biUnion.mpr ⟨e, he, by simp⟩,
          Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩
      change Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (↑(rgPlanarPatternSupportFinset P ∪ rgPlanarPatternSupportFinset Q) : Set HexVertex) at hi
      have hedge {e f} (he : e ∈ rgPlanarPatternEdges P) (hf : f ∈ rgPlanarPatternEdges Q)
          (hef : rgPlanarEdgeOrbit T e = rgPlanarEdgeOrbit T f) : e = f := by
        have he' := P.2.1.mem_toFinset.mp he
        have hf' := Q.2.1.mem_toFinset.mp hf
        have hh := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T (P.1.2.1 _ he') (Q.1.2.1 _ hf')
          (P.blackFirst _ he') (Q.blackFirst _ hf') hef
        exact Prod.ext
          (hi (Finset.mem_union_left _ (hmem P he).1) (Finset.mem_union_right _ (hmem Q hf).1) hh.1)
          (hi (Finset.mem_union_left _ (hmem P he).2) (Finset.mem_union_right _ (hmem Q hf).2) hh.2)
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Subtype.ext
      apply Set.ext
      intro e
      constructor
      · intro he
        have hm : rgPlanarEdgeOrbit T e ∈ (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) :=
          Finset.mem_image.mpr ⟨e, P.2.1.mem_toFinset.mpr he, rfl⟩
        rw [hE] at hm
        obtain ⟨f, hf, hef⟩ := Finset.mem_image.mp hm
        exact hedge (P.2.1.mem_toFinset.mpr he) hf hef.symm ▸ Q.2.1.mem_toFinset.mp hf
      · intro he
        have hm : rgPlanarEdgeOrbit T e ∈ (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T) :=
          Finset.mem_image.mpr ⟨e, Q.2.1.mem_toFinset.mpr he, rfl⟩
        rw [← hE] at hm
        obtain ⟨f, hf, hef⟩ := Finset.mem_image.mp hm
        exact hedge hf (Q.2.1.mem_toFinset.mpr he) hef ▸ P.2.1.mem_toFinset.mp hf
    | inr f => cases h
  | inr e =>
    cases q with
    | inl Q => cases h
    | inr f =>
      change Sum.inr (rgPlanarEdgeOrbit T e.val) = Sum.inr (rgPlanarEdgeOrbit T f.val) at h
      have hh := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T e.property.1 f.property.1
        e.property.2 f.property.2 (Sum.inr.inj h)
      change Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (↑(({e.val.1, e.val.2} : Finset HexVertex) ∪ {f.val.1, f.val.2}) : Set HexVertex) at hi
      exact congrArg Sum.inr (Subtype.ext (Prod.ext
        (hi (by simp) (by simp) hh.1) (hi (by simp) (by simp) hh.2)))

/-- Project an ordered input tuple together with its output monomial. The
pinned leg projects to the image of the planar origin. -/
noncomputable def TorusFirstTreesPlanarRootedIndex.project
    {rootColor : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord)
    (source : Finset HexVertex) (T : RGTorusShape)
    (hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (i.positions source : Set HexCoord)) :
    FirstTreeInputTupleIndex (RGTorusPattern T ⊕ RGTorusEdgeOrbit T) ×
      Finset (QuotientHexVertex (rgPeriodLattice T.basis)) :=
  (i.projectInputs source T hi, i.output.image (quotientHex (rgPeriodLattice T.basis)))

private theorem apply_heq {α β : Type u} {γ : Type v} {f : α → γ} {g : β → γ}
    {x : α} {y : β} (h : HEq f g) (hxy : HEq x y) : f x = g y := by
  cases hxy
  exact congrFun (eq_of_heq h) x

private theorem rootedIndex_eq {rootColor : Bool} {rootCoord : HexCoord} {i j : TorusFirstTreesPlanarRootedIndex rootColor rootCoord}
    (hi : i.inputs = j.inputs) (ho : i.output = j.output) : i = j := by
  cases i
  cases j
  cases hi
  cases ho
  rfl

/-- A finite family of rooted planar pieces and the fixed source positions
fit in a common chart. Projection in this chart is injective on the pieces. -/
theorem torusFirstTrees_finiteRootedIndex_eventually_embeds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    {rootColor : Bool} {rootCoord : HexCoord} (S : Finset (TorusFirstTreesPlanarRootedIndex rootColor rootCoord))
    (source : Finset HexVertex) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hi : ∀ i ∈ S, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T n).basis))
          (i.positions source : Set HexCoord),
        Function.Injective (fun i : {i // i ∈ S} => i.val.project source (T n) (hi i.val i.property)) := by
  let U := S.biUnion (fun i => i.positions source)
  filter_upwards [torusFirstTrees_eventually_injective_planarPositions
    (torusFirstTreesAdmissibleTorusFamily D T hT hscale) U] with n hn
  let L := rgPeriodLattice (T n).basis
  have hsub (i : {i // i ∈ S}) : (i.val.positions source : Set HexCoord) ⊆ U :=
    fun x hx => Finset.mem_biUnion.mpr ⟨i.val, i.property, hx⟩
  have hU : Set.InjOn (quotientHex L) {x : HexVertex | x.1 ∈ U} := by
    intro x hx y hy hxy
    exact Prod.ext (hn hx hy (congrArg Prod.fst hxy)) ((quotientHex_eq_iff L _ _).mp hxy).2
  refine ⟨fun i hi => hn.mono (hsub ⟨i, hi⟩), ?_⟩
  intro i j h
  have hout (i : {i // i ∈ S}) {x : HexVertex} (hx : x ∈ i.val.output) : x.1 ∈ U :=
    hsub i (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _
      (Finset.mem_union_right _ hx), rfl⟩)
  have hinput (i : {i // i ∈ S}) (v : Fin (i.val.inputs.1 + 1)) {x : HexVertex}
      (hx : x ∈ (i.val.inputs.2 v).support) : x.1 ∈ U :=
    hsub i (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩)), rfl⟩)
  have ho : i.val.output = j.val.output := by
    have hsub' : (↑(i.val.output ∪ j.val.output) : Set HexVertex) ⊆ {x | x.1 ∈ U} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hout i hx
      · exact hout j hx
    exact (Finset.image_eq_image_iff_of_injOn (hU.mono hsub')
      Finset.subset_union_left Finset.subset_union_right).mp (congrArg Prod.snd h)
  have ht := congrArg Prod.fst h
  have hr : i.val.inputs.1 = j.val.inputs.1 :=
    congrArg (fun p : FirstTreeInputTupleIndex (RGTorusPattern (T n) ⊕ RGTorusEdgeOrbit (T n)) =>
      p.1) ht
  have hi : i.val.inputs = j.val.inputs := by
    apply Sigma.ext hr
    apply Function.hfunext (congrArg (fun r : ℕ => Fin (r+1)) hr)
    intro v w hvw
    have hp : HEq (i.val.projectInputs source (T n) (hn.mono (hsub i))).2
        (j.val.projectInputs source (T n) (hn.mono (hsub j))).2 := (Sigma.ext_iff.mp ht).2
    have hproj := apply_heq hp hvw
    apply heq_of_eq
    apply input_eq_of_project_eq (T n) _ _ _ _ _ hproj
    apply hU.mono
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hinput i v hx
    · exact hinput j w hx
  exact Subtype.ext (rootedIndex_eq hi ho)

/-- The finite family can use the same injective chart for its distinct
tuple labels, its output monomials, and the exact bulk values of all
projected interaction coefficients (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_finiteRootedIndex_eventually_agrees
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {rootColor : Bool} {rootCoord : HexCoord} (S : Finset (TorusFirstTreesPlanarRootedIndex rootColor rootCoord))
    (source : Finset HexVertex) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hi : ∀ i ∈ S, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T n).basis))
          (i.positions source : Set HexCoord),
        Function.Injective (fun i : {i // i ∈ S} => i.val.project source (T n) (hi i.val i.property)) ∧
        ∀ i (hiS : i ∈ S), ∀ j : Fin (i.inputs.1 + 1),
          (((i.project source (T n) (hi i hiS)).1).2 j).elim
            (D.torusCoefficient β ξ (T n) (hT n)) (fun _ => 0) =
            (i.inputs.2 j).elim (D.planarCoefficient β ξ) (fun _ => 0) := by
  filter_upwards [torusFirstTrees_finiteRootedIndex_eventually_embeds D T hT hscale S source,
    eventually_all.2 (fun i : {i // i ∈ S} =>
      TorusFirstTreesPlanarRootedIndex.eventually_projectedCoefficients
        D T hT hscale β hβ ξ hξ i.val source)] with n hproj hcoef
  obtain ⟨hi, hinj⟩ := hproj
  refine ⟨hi, hinj, fun i hiS j => ?_⟩
  obtain ⟨_, hc⟩ := hcoef ⟨i, hiS⟩
  exact hc j

private theorem finiteInputsInChart (window : Finset HexVertex) :
    {p : TorusFirstTreesPlanarInput | p.support ⊆ window}.Finite := by
  apply Set.finite_preimage_inl_and_inr.mp
  constructor
  · change {P : RGPlanarPattern | rgPlanarPatternSupportFinset P ⊆ window}.Finite
    apply Set.Finite.of_injOn (f := rgPlanarPatternEdges)
      (t := ((window.product window).powerset : Set (Finset (HexVertex × HexVertex))))
    · intro P hP
      apply Finset.mem_powerset.mpr
      intro e he
      exact Finset.mem_product.mpr
        ⟨hP (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩),
          hP (Finset.mem_biUnion.mpr ⟨e, he, by simp⟩)⟩
    · intro P _ Q _ heq
      apply Subtype.ext
      apply Subtype.ext
      apply Set.ext
      intro e
      change e ∈ P.val.val ↔ e ∈ Q.val.val
      simpa only [rgPlanarPatternEdges, Set.Finite.mem_toFinset] using Finset.ext_iff.mp heq e
    · exact Finset.finite_toSet _
  · change {e : {e : HexVertex × HexVertex // honeycomb.Adj e.1 e.2 ∧ e.1.2 = true} |
      ({e.val.1, e.val.2} : Finset HexVertex) ⊆ window}.Finite
    apply Set.Finite.of_injOn (f := Subtype.val) (t := (window.product window : Set _))
    · intro e he
      exact Finset.mem_product.mpr ⟨he (by simp), he (by simp)⟩
    · exact Subtype.val_injective.injOn
    · exact Finset.finite_toSet _

/-- At bounded order and with all inputs and the output contained in one
finite chart, the common rooted expansion has finitely many labels
(the proof of Theorem 5.15 [`thm:torus-first-step`]). Repetitions of input labels are allowed. -/
theorem torusFirstTrees_rootedIndex_finite_inChart
    {rootColor : Bool} {rootCoord : HexCoord} (window : Finset HexVertex) (R : ℕ) :
    {i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord | i.inputs.1 < R ∧
      (∀ j, (i.inputs.2 j).support ⊆ window) ∧ i.output ⊆ window}.Finite := by
  let P := {p : TorusFirstTreesPlanarInput // p.support ⊆ window}
  let U := {Q : Finset HexVertex // Q ∈ window.powerset}
  letI : Fintype P := (finiteInputsInChart window).fintype
  let K := Σ r : Fin R, (Fin (r.val+1) → P) × U
  let f (i : {i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord // i.inputs.1 < R ∧
      (∀ j, (i.inputs.2 j).support ⊆ window) ∧ i.output ⊆ window}) : K :=
    ⟨⟨i.val.inputs.1, i.property.1⟩,
      (fun j => ⟨i.val.inputs.2 j, i.property.2.1 j⟩),
      ⟨i.val.output, Finset.mem_powerset.mpr i.property.2.2⟩⟩
  let g (k : K) : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput × Finset HexVertex :=
    (⟨k.1.val, fun j => (k.2.1 j).val⟩, k.2.2.val)
  have hf : Function.Injective f := by
    intro i j h
    have hg := congrArg g h
    exact Subtype.ext (rootedIndex_eq (congrArg Prod.fst hg) (congrArg Prod.snd hg))
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

end TiltedIsing.Impl.RG
