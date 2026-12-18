-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkIndex
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
import Mathlib.Tactic

/-! # Local comparison of planar lifts

A chart for the support and its immediate neighbors prevents a path in a
second lift from leaving the first lift through a seam adjacency. This is
the locality comparison used at Definition 4.3 [`def:rg-admissible`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge
open scoped BigOperators

/-- Planar positions of the triangles in a support and of all their neighbors. -/
noncomputable def torusFirstTreesLiftChart (S : Finset HexVertex) : Finset HexCoord :=
  (S ∪ S.biUnion (fun x => Finset.univ.image (lozengeNeighbor x))).image Prod.fst

private theorem neighbor_of_adj {x y : HexVertex} (h : honeycomb.Adj x y) :
    ∃ i, lozengeNeighbor x i = y := ⟨edgeOrientation x y, lozengeNeighbor_edgeOrientation h⟩

private theorem translate_quotient {L : AddSubgroup HexCoord} {d : HexCoord}
    (hd : d ∈ L) (x : HexVertex) : quotientHex L (translateHex d x) = quotientHex L x := by
  apply (quotientHex_eq_iff L _ _).2
  exact ⟨by simpa [translateHex, add_sub_cancel_left] using hd, rfl⟩

private theorem planarSupport_image_eq_of_edgeImage_eq (T : RGTorusShape)
    (P Q : RGPlanarPattern)
    (h : (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) =
      (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)) :
    quotientHex (rgPeriodLattice T.basis) '' rgPlanarPatternSupport P.1 =
      quotientHex (rgPeriodLattice T.basis) '' rgPlanarPatternSupport Q.1 := by
  let L := rgPeriodLattice T.basis
  suffices aux : ∀ (R : RGPlanarPattern),
      quotientHex L '' rgPlanarPatternSupport R.1 =
      (rgTorusEdgeFamilySupport ((rgPlanarPatternEdges R).image (rgPlanarEdgeOrbit T)) : Set _) by
    rw [aux, aux, h]
  intro R
  ext v
  simp only [Set.mem_image, rgPlanarPatternSupport, Set.mem_ofPred_eq, Finset.mem_coe,
    rgTorusEdgeFamilySupport, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
    refine ⟨rgPlanarEdgeOrbit T e, ⟨e, R.2.1.mem_toFinset.mpr he, rfl⟩, ?_⟩
    rw [torusFirstTrees_projectedEdge_support T e (R.1.2.1 e he)]
    rcases hx with rfl | rfl <;> simp [L]
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    have he' := R.2.1.mem_toFinset.mp he
    rw [torusFirstTrees_projectedEdge_support T e (R.1.2.1 e he')] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨e.1, ⟨e, he', Or.inl rfl⟩, rfl⟩
    · exact ⟨e.2, ⟨e, he', Or.inr rfl⟩, rfl⟩

/-- Two connected black-first presentations projecting to the same edge orbits
are period translates if the first presentation has an embedded neighbor chart. -/
theorem torusFirstStep_planarPeriodTranslate_of_liftChart
    (T : RGTorusShape) (P Q : RGPlanarPattern)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hproj : (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) =
      (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)) :
    ∃! d : rgPeriodLattice T.basis,
      P.1.1 = Set.image (rgTranslatePlanarEdge d.val) Q.1.1 := by
  let L := rgPeriodLattice T.basis
  let S := rgPlanarPatternSupport P.1
  let S' := rgPlanarPatternSupport Q.1
  have himage : quotientHex L '' S = quotientHex L '' S' :=
    planarSupport_image_eq_of_edgeImage_eq T P Q hproj
  have hmem (x : HexVertex) (hx : x ∈ S) :
      x ∈ rgPlanarPatternSupportFinset P := by
    rw [← Finset.mem_coe, rgPlanarPatternSupportFinset_coe]
    exact hx
  have hchart (x : HexVertex) (hx : x ∈ S) :
      x.1 ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) :=
    Finset.mem_image.mpr ⟨x, Finset.mem_union_left _ (hmem x hx), rfl⟩
  have hchartNeighbor (x : HexVertex) (hx : x ∈ S) (i : Fin 3) :
      (lozengeNeighbor x i).1 ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, hmem x hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩), rfl⟩
  have hlocal (x y : HexVertex)
      (hx : x.1 ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P))
      (hy : y.1 ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P))
      (hxy : quotientHex L x = quotientHex L y) : x = y :=
    Prod.ext (hinj hx hy (congrArg Prod.fst hxy)) ((quotientHex_eq_iff L _ _).mp hxy).2
  obtain ⟨⟨p, hp⟩⟩ := P.2.2.2.nonempty
  obtain ⟨q, hq, hqp⟩ := himage ▸ Set.mem_image_of_mem (quotientHex L) hp
  let d := p.1 - q.1
  have hd : d ∈ L := (quotientHex_eq_iff L p q).mp hqp.symm |>.1
  have hbase : translateHex d q = p := by
    apply Prod.ext
    · change q.1 + (p.1 - q.1) = p.1
      abel
    · exact ((quotientHex_eq_iff L _ _).mp hqp).2
  have hsubset : ∀ x ∈ S', translateHex d x ∈ S := by
    suffices hs : ∀ x : S', translateHex d x.val ∈ S from fun x hx => hs ⟨x, hx⟩
    intro x
    have hwalk := Q.2.2.2.preconnected ⟨q, hq⟩ x
    rw [SimpleGraph.reachable_eq_reflTransGen] at hwalk
    induction hwalk with
    | refl => rwa [hbase]
    | @tail a b _ hab ih =>
      have hadj : honeycomb.Adj a.val b.val := hab
      obtain ⟨i, hi⟩ := neighbor_of_adj hadj
      have hqb : quotientHex L b.val ∈ quotientHex L '' S' :=
        Set.mem_image_of_mem _ b.property
      rw [← himage] at hqb
      obtain ⟨z, hz, hzq⟩ := hqb
      have hstep : translateHex d b.val = lozengeNeighbor (translateHex d a.val) i := by
        rw [lozengeNeighbor_translateHex, hi]
      have hqz : quotientHex L (translateHex d b.val) = quotientHex L z :=
        (translate_quotient hd _).trans hzq.symm
      rw [hstep] at hqz ⊢
      rwa [hlocal _ z (hchartNeighbor _ ih i) (hchart z hz) hqz]
  have horbit {e f : HexVertex × HexVertex} (he : e ∈ P.1.1) (hf : f ∈ Q.1.1)
      (hef : rgPlanarEdgeOrbit T e = rgPlanarEdgeOrbit T f) : e = rgTranslatePlanarEdge d f := by
    have hblack (z : HexVertex × HexVertex) (hz : z.1.2 = true) :
        (rgPlanarEdgeOrbit T z).1.val = quotientHex L z.1 := by
      simp [rgPlanarEdgeOrbit, hz, L]
    have hwhite (z : HexVertex × HexVertex) (hz : z.1.2 = true)
        (ha : honeycomb.Adj z.1 z.2) :
        rgTorusEdgeWhiteEndpoint (rgPlanarEdgeOrbit T z) = quotientHex L z.2 := by
      unfold rgTorusEdgeWhiteEndpoint
      rw [hblack z hz, quotientNeighbor_mk]
      change quotientHex L (lozengeNeighbor z.1 (edgeOrientation z.1 z.2)) = _
      rw [lozengeNeighbor_edgeOrientation ha]
    have h₁ : quotientHex L e.1 = quotientHex L f.1 :=
      (hblack e (P.blackFirst e he)).symm.trans
        ((congrArg (fun a : RGTorusEdgeOrbit T => a.1.val) hef).trans (hblack f (Q.blackFirst f hf)))
    have h₂ : quotientHex L e.2 = quotientHex L f.2 :=
      (hwhite e (P.blackFirst e he) (P.1.2.1 e he)).symm.trans
        ((congrArg rgTorusEdgeWhiteEndpoint hef).trans (hwhite f (Q.blackFirst f hf) (Q.1.2.1 f hf)))
    exact Prod.ext
      (hlocal _ _ (hchart _ ⟨e, he, Or.inl rfl⟩)
        (hchart _ (hsubset _ ⟨f, hf, Or.inl rfl⟩))
        (h₁.trans (translate_quotient hd _).symm))
      (hlocal _ _ (hchart _ ⟨e, he, Or.inr rfl⟩)
        (hchart _ (hsubset _ ⟨f, hf, Or.inr rfl⟩))
        (h₂.trans (translate_quotient hd _).symm))
  have htranslate : P.1.1 = Set.image (rgTranslatePlanarEdge d) Q.1.1 := by
    ext e
    constructor
    · intro he
      have hm : rgPlanarEdgeOrbit T e ∈ (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) :=
        Finset.mem_image.mpr ⟨e, P.2.1.mem_toFinset.mpr he, rfl⟩
      rw [hproj] at hm
      obtain ⟨f, hf, hef⟩ := Finset.mem_image.mp hm
      exact ⟨f, Q.2.1.mem_toFinset.mp hf, (horbit he (Q.2.1.mem_toFinset.mp hf) hef.symm).symm⟩
    · rintro ⟨f, hf, rfl⟩
      have hm : rgPlanarEdgeOrbit T f ∈ (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T) :=
        Finset.mem_image.mpr ⟨f, Q.2.1.mem_toFinset.mpr hf, rfl⟩
      rw [← hproj] at hm
      obtain ⟨e, he, hef⟩ := Finset.mem_image.mp hm
      have he' := P.2.1.mem_toFinset.mp he
      rw [← horbit he' hf hef]
      exact he'
  refine ⟨⟨d, hd⟩, htranslate, ?_⟩
  intro delta hdelta
  obtain ⟨⟨q, hq⟩⟩ := Q.2.2.2.nonempty
  obtain ⟨e, he, hqend⟩ := hq
  have he₁ : rgTranslatePlanarEdge delta.val e ∈ P.1.1 :=
    hdelta ▸ Set.mem_image_of_mem _ he
  have he₂ : rgTranslatePlanarEdge d e ∈ P.1.1 :=
    htranslate ▸ Set.mem_image_of_mem _ he
  have hx : (translateHex delta.val e.1).1 ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) :=
    hchart _ ⟨_, he₁, Or.inl rfl⟩
  have hy : (translateHex d e.1).1 ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) :=
    hchart _ ⟨_, he₂, Or.inl rfl⟩
  have hq : quotientHex L (translateHex delta.val e.1) = quotientHex L (translateHex d e.1) :=
    (translate_quotient delta.property _).trans (translate_quotient hd _).symm
  have hid := congrArg Prod.fst (hlocal _ _ hx hy hq)
  change e.1.1 + delta.val = e.1.1 + d at hid
  exact Subtype.ext (add_left_cancel hid)

/-- Two connected black-first presentations projecting to the same edge orbits
are period translates if the first presentation has an embedded neighbor chart. -/
theorem torusFirstTrees_planarTranslationRelated_of_liftChart
    (T : RGTorusShape) (P Q : RGPlanarPattern)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hproj : (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) =
      (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T)) :
    rgPlanarTranslationRelated Q P := by
  obtain ⟨d, he, _⟩ := torusFirstStep_planarPeriodTranslate_of_liftChart T P Q hinj hproj
  exact ⟨d.val, he⟩

private theorem support_injective_of_liftChart (T : RGTorusShape) (P : RGPlanarPattern)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord)) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex) := by
  intro x hx y hy hxy
  have hmem {u : HexVertex} (hu : u ∈ rgPlanarPatternSupportFinset P) :
      u.1 ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) :=
    Finset.mem_image.mpr ⟨u, Finset.mem_union_left _ hu, rfl⟩
  exact Prod.ext (hinj (hmem hx) (hmem hy) (congrArg Prod.fst hxy))
    ((quotientHex_eq_iff _ _ _).mp hxy).2

private theorem edgeOrbit_injective_of_support_injective (T : RGTorusShape)
    (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    Set.InjOn (rgPlanarEdgeOrbit T) (rgPlanarPatternEdges P : Set (HexVertex × HexVertex)) := by
  intro e he f hf hef
  have he' := P.2.1.mem_toFinset.mp he
  have hf' := P.2.1.mem_toFinset.mp hf
  let q := quotientHex (rgPeriodLattice T.basis)
  have hEnds (a : HexVertex × HexVertex) (ha : a ∈ P.1.1) :
      rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T a) = {q a.1, q a.2} :=
    torusFirstTrees_projectedEdge_support T a (P.1.2.1 a ha)
  have hs : ({q e.1, q e.2} : Finset _) = {q f.1, q f.2} := by
    rw [← hEnds e he', ← hEnds f hf', hef]
  have hm : q e.1 ∈ ({q f.1, q f.2} : Finset _) := by rw [← hs]; simp
  have hmem {a : HexVertex × HexVertex} (ha : a ∈ P.1.1) {x : HexVertex}
      (hx : a.1 = x ∨ a.2 = x) : x ∈ (rgPlanarPatternSupportFinset P : Set HexVertex) := by
    rw [rgPlanarPatternSupportFinset_coe]
    exact ⟨a, ha, hx⟩
  apply P.1.2.2 e he' f hf'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  cases hm with
  | inl h => exact Or.inl (hi (hmem he' (Or.inl rfl)) (hmem hf' (Or.inl rfl)) h)
  | inr h => exact Or.inr (Or.inl (hi (hmem he' (Or.inl rfl)) (hmem hf' (Or.inr rfl)) h))

/-- A source assignment transported into an embedded chart gives exactly
the same multiplier on the planar pattern and its projected torus pattern. -/
theorem torusFirstTrees_projectedPattern_sourceMultiplier
    (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (A : RGTorusEdgeOrbit T → ℂ) (B : HexVertex × HexVertex → ℂ)
    (hA : ∀ e ∈ rgPlanarPatternEdges P, A (rgPlanarEdgeOrbit T e) = B e) :
    rgTorusPatternSourceMultiplier (torusFirstTrees_projectPlanarPattern T P hi) A =
      rgPlanarPatternSourceMultiplier P B := by
  unfold rgTorusPatternSourceMultiplier rgPlanarPatternSourceMultiplier
  change (∏ e ∈ (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T), Complex.exp (A e)) = _
  rw [Finset.prod_image (edgeOrbit_injective_of_support_injective T P hi)]
  apply Finset.prod_congr rfl
  intro e he
  rw [hA e he]

/-- On an embedded neighbor chart, the common-bulk equality applies to
the given lift, independently of which lift the admissible family chose. -/
theorem torusFirstTrees_projectedCoefficient_of_liftChart
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hsmall : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) : ℝ) <
      D.cstar * (T.scale : ℝ)) :
    D.torusCoefficient β ξ T hT (torusFirstTrees_projectPlanarPattern T P hi) =
      D.planarCoefficient β ξ P := by
  let Q := torusFirstTrees_projectPlanarPattern T P hi
  have he := torusFirstTrees_canonicalLift_edges D T hT ⟨Q, hsmall⟩
  have htrans := torusFirstTrees_planarTranslationRelated_of_liftChart T P
    (D.planarLift T hT Q hsmall) hchart he.symm
  exact (D.common_bulk_coefficients β hβ ξ hξ T hT Q hsmall).trans
    (D.planar_translation_invariant β hβ ξ hξ _ _ htrans)

/-- A fixed black-first planar pattern gives its bulk coefficient on every
sufficiently large torus in the admissible sequence. The comparison
uses a chart of the pattern and its neighbors, without fixing the positional
translation of the chosen lift. -/
theorem torusFirstTrees_eventually_projectedCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (P : RGPlanarPattern) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice (T n).basis))
        (rgPlanarPatternSupportFinset P : Set HexVertex),
        D.torusCoefficient β ξ (T n) (hT n) (torusFirstTrees_projectPlanarPattern (T n) P hi) =
          D.planarCoefficient β ξ P := by
  have hchart := torusFirstTrees_eventually_injective_planarPositions
    (torusFirstTreesAdmissibleTorusFamily D T hT hscale)
    (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P))
  have hs := (tendsto_atTop.1 hscale) (((rgPlanarPatternSize P : ℝ) + 1) / D.cstar)
  filter_upwards [hchart, hs] with n hinj hn
  let hi := support_injective_of_liftChart (T n) P hinj
  let Q := torusFirstTrees_projectPlanarPattern (T n) P hi
  have hcard : rgTorusPatternSize Q ≤ rgPlanarPatternSize P := by
    rw [← rgPlanarPatternEdges_card]
    exact Finset.card_image_le
  have hsmall : (rgTorusPatternSize Q : ℝ) < D.cstar * ((T n).scale : ℝ) := by
    have hle := (div_le_iff₀ D.cstar_pos).mp hn
    rw [mul_comm] at hle
    exact (show (rgTorusPatternSize Q : ℝ) ≤ rgPlanarPatternSize P by exact_mod_cast hcard).trans_lt
      (lt_of_lt_of_le (lt_add_one _) hle)
  exact ⟨hi, torusFirstTrees_projectedCoefficient_of_liftChart
    D (T n) (hT n) β hβ ξ hξ P hi hinj hsmall⟩

/-- In the joint chart of a fixed rooted input tuple, every interaction
coefficient agrees eventually with its planar value. The same chart includes
the output support and the given source positions (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem TorusFirstTreesPlanarRootedIndex.eventually_projectedCoefficients
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {rootColor : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord)
    (source : Finset HexVertex) :
    ∀ᶠ n : ℕ in atTop,
      ∃ hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice (T n).basis))
          (i.positions source : Set HexCoord),
        ∀ j : Fin (i.inputs.1 + 1),
          ((i.projectInputs source (T n) hi).2 j).elim
            (fun Q => D.torusCoefficient β ξ (T n) (hT n) Q) (fun _ => 0) =
          (i.inputs.2 j).elim (D.planarCoefficient β ξ) (fun _ => 0) := by
  let input := i.inputs.2
  have hlocal (j : Fin (i.inputs.1 + 1)) :
      ∀ᶠ n : ℕ in atTop,
        ∀ hj : Set.InjOn (quotientHex (rgPeriodLattice (T n).basis))
            ((input j).support : Set HexVertex),
          ((input j).project (T n) hj).elim
            (fun Q => D.torusCoefficient β ξ (T n) (hT n) Q) (fun _ => 0) =
          (input j).elim (D.planarCoefficient β ξ) (fun _ => 0) := by
    generalize input j = p
    cases p with
    | inl P =>
      filter_upwards [torusFirstTrees_eventually_projectedCoefficient
        D T hT hscale β hβ ξ hξ P] with n hn
      obtain ⟨hj, hcoef⟩ := hn
      intro _
      exact hcoef
    | inr e =>
      exact Eventually.of_forall fun _ _ => rfl
  filter_upwards [torusFirstTrees_planarRootedIndex_eventually_embeds
    (torusFirstTreesAdmissibleTorusFamily D T hT hscale) i source,
    eventually_all.2 hlocal] with n hi hn
  exact ⟨hi, fun j => hn j (i.inputSupport_injective source _ hi j)⟩

/-- A fixed finite connected-expansion product, with its actual projected
interaction coefficients, converges uniformly in the unitary twist. The
kernel factors are expressed in the local gauge at their planar displacements. -/
theorem torusFirstTrees_projectedLocalProduct_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {ι : Type*} {κ : Type} [Fintype ι] [Fintype κ]
    (P : ι → RGPlanarPattern)
    (cutoff : TorusFirstStepCutoff) (factor : κ → TorusFirstTreesPlanarKernelFactor)
    (ε : ℝ) (hε : 0 < ε) :
    let Γ n := rgPeriodLattice (T n).basis
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ hi : ∀ i, Set.InjOn (quotientHex (Γ n))
          (rgPlanarPatternSupportFinset (P i) : Set HexVertex),
        ∀ (τ : AddChar (Γ n) ℂ), (∀ γ, ‖τ γ‖ = 1) →
          ‖(∏ i, (D.torusCoefficient β ξ (T n) (hT n)
              (torusFirstTrees_projectPlanarPattern (T n) (P i) (hi i)) : ℂ)) *
            (∏ j, firstStepTwistedImageSum (Γ n) τ ((factor j).kernel cutoff)
              (factor j).displacement) -
            (∏ i, (D.planarCoefficient β ξ (P i) : ℂ)) *
              (∏ j, (factor j).kernel cutoff (factor j).displacement)‖ < ε := by
  intro Γ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
    torusFirstTrees_eventually_projectedCoefficient
      D T hT hscale β hβ ξ hξ (P i))
  let c : ℂ := ∏ i, (D.planarCoefficient β ξ (P i) : ℂ)
  obtain ⟨N₁, hN₁⟩ := torusFirstTrees_localKernelProduct_uniform_of_localCoefficient
    cutoff (torusFirstTreesAdmissibleTorusFamily D T hT hscale) factor
    (fun _ => c) c (Eventually.of_forall fun _ => rfl) ε hε
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn
  choose hi hcoef using hN₀ n ((le_max_left _ _).trans hn)
  refine ⟨hi, fun τ hτ => ?_⟩
  simp_rw [hcoef]
  exact hN₁ n ((le_max_right _ _).trans hn) τ hτ

end TiltedIsing.Impl.RG
