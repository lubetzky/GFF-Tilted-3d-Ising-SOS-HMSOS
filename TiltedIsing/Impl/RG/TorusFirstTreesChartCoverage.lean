-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesCommonIndex
public import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
import Mathlib.Tactic

/-! # Coverage of bounded torus patterns by a common planar chart -/

public section
open Classical
namespace TiltedIsing.Impl.RG

open Lozenge

private theorem quotient_translate_of_period {Γ : AddSubgroup HexCoord} {d : HexCoord}
    (hd : d ∈ Γ) (x : HexVertex) : quotientHex Γ (translateHex d x) = quotientHex Γ x :=
  (quotientHex_eq_iff Γ _ _).2 ⟨by simpa [translateHex, add_sub_cancel_left] using hd, rfl⟩

/-- A small torus interaction supported in a finite chart with embedded
one-step collar is the projection of a planar interaction supported in
that same chart. This uses the designated small lift, translated by a period. -/
theorem torusFirstTrees_projectPlanarPattern_surj_on_chart
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) (Q : TorusFirstTreesSmallPattern D T)
    (S : Finset HexVertex)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart S : Set HexCoord))
    (hcover : rgTorusPatternSupport Q.val ⊆ S.image (quotientHex (rgPeriodLattice T.basis))) :
    ∃ (P : RGPlanarPattern) (hP : rgPlanarPatternSupportFinset P ⊆ S)
      (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex)),
      torusFirstTrees_projectPlanarPattern T P hi = Q.val := by
  let Γ := rgPeriodLattice T.basis
  let π := quotientHex Γ
  let R := D.planarLift T hT Q.val Q.property
  have hE : (rgPlanarPatternEdges R).image (rgPlanarEdgeOrbit T) = Q.val.val :=
    torusFirstTrees_canonicalLift_edges D T hT Q
  have hproj : ∀ x ∈ rgPlanarPatternSupport R.1, π x ∈ rgTorusPatternSupport Q.val := by
    rintro x ⟨e, he, hx|hx⟩ <;> subst x
    all_goals
      have he' : rgPlanarEdgeOrbit T e ∈ Q.val.val := hE ▸
        Finset.mem_image_of_mem _ (R.2.1.mem_toFinset.mpr he)
      apply Finset.mem_biUnion.mpr
      refine ⟨_, he', ?_⟩
      rw [torusFirstTrees_projectedEdge_support T e (R.1.2.1 e he)]
      simp [π, Γ]
  obtain ⟨⟨x₀, hx₀⟩⟩ := R.2.2.2.nonempty
  obtain ⟨z₀, hz₀, hzq⟩ := Finset.mem_image.mp (hcover (hproj x₀ hx₀))
  let d := z₀.1 - x₀.1
  have hd : d ∈ Γ := ((quotientHex_eq_iff Γ _ _).mp hzq).1
  have hbase : translateHex d x₀ = z₀ := by
    apply Prod.ext
    · change x₀.1 + (z₀.1 - x₀.1) = z₀.1
      abel
    · exact ((quotientHex_eq_iff Γ _ _).mp hzq).2.symm
  have hchart (x : HexVertex) (hx : x ∈ S) :
      x.1 ∈ torusFirstTreesLiftChart S :=
    Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ hx, rfl⟩
  have hneighbor (x : HexVertex) (hx : x ∈ S) (i : Fin 3) :
      (lozengeNeighbor x i).1 ∈ torusFirstTreesLiftChart S :=
    Finset.mem_image.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩), rfl⟩
  have hlocal (x y : HexVertex) (hx : x.1 ∈ torusFirstTreesLiftChart S)
      (hy : y.1 ∈ torusFirstTreesLiftChart S) (h : π x = π y) : x = y :=
    Prod.ext (hinj hx hy (congrArg Prod.fst h)) ((quotientHex_eq_iff Γ _ _).mp h).2
  have hsupport (x : rgPlanarPatternSupport R.1) : translateHex d x.val ∈ S := by
    have hwalk := R.2.2.2.preconnected ⟨x₀, hx₀⟩ x
    rw [SimpleGraph.reachable_eq_reflTransGen] at hwalk
    induction hwalk with
    | refl => rwa [hbase]
    | @tail a b _ hab ih =>
      have hadj : honeycomb.Adj a.val b.val := hab
      let i := edgeOrientation a.val b.val
      have hi : lozengeNeighbor a.val i = b.val := lozengeNeighbor_edgeOrientation hadj
      obtain ⟨z, hz, hzq⟩ := Finset.mem_image.mp (hcover (hproj b.val b.property))
      have hstep : translateHex d b.val = lozengeNeighbor (translateHex d a.val) i := by
        rw [lozengeNeighbor_translateHex, hi]
      have hqz : π (translateHex d b.val) = π z :=
        (quotient_translate_of_period hd _).trans hzq.symm
      rw [hstep] at hqz ⊢
      rwa [hlocal _ z (hneighbor _ ih i) (hchart z hz) hqz]
  let P := firstBulkTranslatePattern d R
  have hs : rgPlanarPatternSupportFinset P ⊆ S := by
    intro x hx
    rw [← Finset.mem_coe, rgPlanarPatternSupportFinset_coe] at hx
    obtain ⟨e, he, hxe⟩ := hx
    change e ∈ (firstBulkTranslatePattern d R).1.1 at he
    rw [firstBulkTranslatePattern_set] at he
    obtain ⟨f, hf, rfl⟩ := he
    rcases hxe with h | h
    · rw [← h]
      exact hsupport ⟨f.1, f, hf, Or.inl rfl⟩
    · rw [← h]
      exact hsupport ⟨f.2, f, hf, Or.inr rfl⟩
  have hi : Set.InjOn π (rgPlanarPatternSupportFinset P : Set HexVertex) :=
    fun x hx y hy h => hlocal x y (hchart x (hs hx)) (hchart y (hs hy)) h
  refine ⟨P, hs, hi, Subtype.ext ?_⟩
  change (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) = Q.val.val
  rw [← hE]
  have hPt : rgPlanarPatternEdges P =
      (rgPlanarPatternEdges R).image (rgTranslatePlanarEdge d) := firstBulkTranslatePattern_edges d R
  rw [hPt, Finset.image_image]
  apply Finset.image_congr
  intro e he
  have hb := R.blackFirst _ (R.2.1.mem_toFinset.mp he)
  change rgPlanarEdgeOrbit T (rgTranslatePlanarEdge d e) = rgPlanarEdgeOrbit T e
  have hb' : (rgTranslatePlanarEdge d e).1.2 = true := hb
  simp only [rgPlanarEdgeOrbit, hb, hb', ite_true]
  apply Prod.ext
  · exact Subtype.ext (quotient_translate_of_period hd _)
  · have h := edgeOrientation_gridTriangleTranslate 1 d e.1 e.2
    have htrans : gridTriangleTranslate 1 d = translateHex d := by
      funext x
      rcases x with ⟨p, b⟩
      change ((p.1 + (1 : ℤ) * d.1, p.2 + (1 : ℤ) * d.2), b) = (p+d,b)
      simp only [one_mul]
      rfl
    simpa only [rgTranslatePlanarEdge, htrans] using h

/-- The free-source summand has the same chart coverage, with its
orientation determined by the quotient edge orbit. -/
theorem torusFirstTrees_liftSourceEdge_on_chart (T : RGTorusShape)
    (e : RGTorusEdgeOrbit T) (S : Finset HexVertex)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart S : Set HexCoord))
    (hcover : rgTorusEdgeOrbitSupport e ⊆ S.image (quotientHex (rgPeriodLattice T.basis))) :
    ∃ f : {f : HexVertex × HexVertex // honeycomb.Adj f.1 f.2 ∧ f.1.2 = true},
      ({f.val.1,f.val.2} : Finset HexVertex) ⊆ S ∧ rgPlanarEdgeOrbit T f.val = e := by
  let Γ := rgPeriodLattice T.basis
  let π := quotientHex Γ
  obtain ⟨b, hb, hbq⟩ := Finset.mem_image.mp (hcover (show e.1.val ∈ rgTorusEdgeOrbitSupport e by
    simp [rgTorusEdgeOrbitSupport]))
  obtain ⟨w, hw, hwq⟩ := Finset.mem_image.mp (hcover
    (show rgTorusEdgeWhiteEndpoint e ∈ rgTorusEdgeOrbitSupport e by simp [rgTorusEdgeOrbitSupport]))
  have hb' : b.2 = true := (congrArg Prod.snd hbq).trans e.1.property
  have hb'' : b = blackVertex b.1 := Prod.ext rfl hb'
  let w' := lozengeNeighbor b e.2
  have hw'q : π w' = π w := by
    dsimp only [w', π]
    rw [← quotientNeighbor_mk, hbq]
    exact hwq.symm
  have hw' : w' = w := by
    have hc : w'.1 ∈ torusFirstTreesLiftChart S :=
      Finset.mem_image.mpr ⟨w', Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b, hb, Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, rfl⟩⟩), rfl⟩
    have hc' : w.1 ∈ torusFirstTreesLiftChart S :=
      Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw, rfl⟩
    exact Prod.ext (hinj hc hc' (congrArg Prod.fst hw'q)) ((quotientHex_eq_iff Γ _ _).mp hw'q).2
  have ha : honeycomb.Adj b w' := by
    rw [hb'']
    exact (honeycomb_adj_black_iff b.1 _).2 ⟨e.2, by simp [w', lozengeNeighbor, hb']⟩
  refine ⟨⟨(b,w'), ha, hb'⟩, ?_, ?_⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hb
    · exact hw' ▸ hw
  · apply Prod.ext
    · apply Subtype.ext
      simpa only [rgPlanarEdgeOrbit, hb', ite_true] using hbq
    · change edgeOrientation b w' = e.2
      have h : edgeOrientation (blackVertex b.1) (lozengeNeighbor (blackVertex b.1) e.2) = e.2 :=
        edgeOrientation_blackNeighbor b.1 e.2
      simpa only [← hb''] using h

/-- Every bounded ordered tuple and its pinned output in the common chart
are recovered by projecting one planar piece, with its label order intact. -/
theorem torusFirstTrees_rootedIndex_surj_on_chart
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) {rootColor : Bool} {rootCoord : HexCoord}
    (i : FirstTreeInputTupleIndex (RGTorusPattern T ⊕ RGTorusEdgeOrbit T))
    (U : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hroot : quotientHex (rgPeriodLattice T.basis) (rootCoord, rootColor) ∈ U)
    (S source : Finset HexVertex) (hsource : source ⊆ S) (hrootS : (rootCoord, rootColor) ∈ S)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart S : Set HexCoord))
    (hU : U ⊆ S.image (quotientHex (rgPeriodLattice T.basis)))
    (hsmall : ∀ j P, i.2 j = Sum.inl P →
      (rgTorusPatternSize P : ℝ) < D.cstar * ((T.scale : ℕ) : ℝ))
    (hcover : ∀ j, (match i.2 j with
      | .inl P => rgTorusPatternSupport P
      | .inr e => rgTorusEdgeOrbitSupport e) ⊆ S.image (quotientHex (rgPeriodLattice T.basis))) :
    ∃ (p : TorusFirstTreesPlanarRootedIndex rootColor rootCoord),
      p.inputs.1 = i.1 ∧ p.output ⊆ S ∧ (∀ j, (p.inputs.2 j).support ⊆ S) ∧
      ∃ hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (p.positions source : Set HexCoord),
        p.project source T hi = (i,U) := by
  let Γ := rgPeriodLattice T.basis
  let π := quotientHex Γ
  have hinputs (j : Fin (i.1+1)) :
      ∃ p : TorusFirstTreesPlanarInput, p.support ⊆ S ∧
        ∃ hi : Set.InjOn π (p.support : Set HexVertex), p.project T hi = i.2 j := by
    have hcov := hcover j
    cases h : i.2 j with
    | inl P =>
      rw [h] at hcov
      obtain ⟨p, hs, hi, hp⟩ := torusFirstTrees_projectPlanarPattern_surj_on_chart D T hT
        ⟨P, hsmall j P h⟩ S hinj hcov
      exact ⟨Sum.inl p, hs, hi, congrArg Sum.inl hp⟩
    | inr e =>
      rw [h] at hcov
      obtain ⟨f, hs, hf⟩ := torusFirstTrees_liftSourceEdge_on_chart T e S hinj hcov
      let p : TorusFirstTreesPlanarInput := .inr f
      have hi : Set.InjOn π (p.support : Set HexVertex) := by
        intro x hx y hy hxy
        exact Prod.ext
          (hinj (Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ (hs hx), rfl⟩)
            (Finset.mem_image.mpr ⟨y, Finset.mem_union_left _ (hs hy), rfl⟩)
            (congrArg Prod.fst hxy))
          ((quotientHex_eq_iff Γ _ _).mp hxy).2
      exact ⟨p, hs, hi, congrArg Sum.inr hf⟩
  choose p hp hpi hproj using hinputs
  let O := S.filter fun x => π x ∈ U
  have hOroot : (rootCoord, rootColor) ∈ O := Finset.mem_filter.mpr ⟨hrootS, hroot⟩
  have hO : O.image π = U := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hU hx)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,hx⟩)
  let I : TorusFirstTreesPlanarRootedIndex rootColor rootCoord := ⟨⟨i.1,p⟩, O, hOroot⟩
  have hsub : (I.positions source : Set HexCoord) ⊆ torusFirstTreesLiftChart S := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have hvS : v ∈ S := by
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_union.mp hv with hv | hv
        · obtain ⟨j, _, hv⟩ := Finset.mem_biUnion.mp hv
          exact hp j hv
        · exact (Finset.mem_filter.mp hv).1
      · exact hsource hv
    exact Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hvS, rfl⟩
  let hi := hinj.mono hsub
  refine ⟨I, rfl, Finset.filter_subset _ _, hp, hi, Prod.ext ?_ hO⟩
  change (⟨i.1, fun j => (p j).project T (hpi j)⟩ :
    FirstTreeInputTupleIndex (RGTorusPattern T ⊕ RGTorusEdgeOrbit T)) = i
  exact (congrArg (Sigma.mk i.1) (funext hproj)).trans (by cases i; rfl)

end TiltedIsing.Impl.RG
