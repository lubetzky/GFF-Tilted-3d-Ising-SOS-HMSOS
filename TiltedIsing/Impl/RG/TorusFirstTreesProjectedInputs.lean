-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesCommonIndex
public import TiltedIsing.Impl.RG.TorusFirstTreesOrdinaryChartEnvelope
import Mathlib.Tactic

/-! # Transport the fixed source polydisc into the projected chart -/

public section
open Classical
namespace TiltedIsing.Impl.RG

open Lozenge

/-- A physical planar source edge in the common input index. -/
abbrev TorusFirstTreesPlanarSourceEdge :=
  {e : HexVertex × HexVertex // honeycomb.Adj e.1 e.2 ∧ e.1.2 = true}

/-- The same source variables, carried to their quotient orbits. Using
the finite sum makes this defined on every quotient. The chart
identification below uses exactly the projected variable when orbits
are distinct. -/
@[expose] noncomputable def torusFirstTreesProjectedSource (T : RGTorusShape)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (A : F → ℂ) (q : RGTorusEdgeOrbit T) : ℂ :=
  ∑ f : F, if rgPlanarEdgeOrbit T f.val.val = q then A f else 0

/-- Projection transports the source polydisc exactly when the fixed
source edges embed. -/
theorem torusFirstTrees_projectedSource_norm_le
    (T : RGTorusShape) (F : Finset TorusFirstTreesPlanarSourceEdge)
    (A : F → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ∀ f, ‖A f‖ ≤ ρ)
    (hi : Function.Injective (fun f : F => rgPlanarEdgeOrbit T f.val.val)) :
    ∀ q, ‖torusFirstTreesProjectedSource T F A q‖ ≤ ρ := by
  intro q
  by_cases h : ∃ f : F, rgPlanarEdgeOrbit T f.val.val = q
  · obtain ⟨f,hf⟩ := h
    unfold torusFirstTreesProjectedSource
    have he (e : F) : rgPlanarEdgeOrbit T e.val.val = q ↔ e = f := by
      rw [← hf, hi.eq_iff]
    simp_rw [he]
    have hsum := Fintype.sum_ite_eq' f A
    convert hA f using 2
    · convert hsum using 1
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = f <;> simp [hx]
  · simp only [not_exists] at h
    simpa [torusFirstTreesProjectedSource, h] using hρ

/-- An embedded queried edge gets its original value when it is a
specified source, and zero otherwise. -/
theorem torusFirstTrees_projectedSource_apply_of_injective
    (T : RGTorusShape) (F : Finset TorusFirstTreesPlanarSourceEdge)
    (A : F → ℂ) (e : TorusFirstTreesPlanarSourceEdge)
    (hi : ∀ f ∈ F, rgPlanarEdgeOrbit T f.val = rgPlanarEdgeOrbit T e.val → f = e) :
    torusFirstTreesProjectedSource T F A (rgPlanarEdgeOrbit T e.val) =
      if he : e ∈ F then A ⟨e,he⟩ else 0 := by
  unfold torusFirstTreesProjectedSource
  by_cases h : e ∈ F
  · rw [dite_eq_left h]
    have he (f : F) :
        rgPlanarEdgeOrbit T f.val.val = rgPlanarEdgeOrbit T e.val ↔ f = ⟨e,h⟩ :=
      ⟨fun hf => Subtype.ext (hi f.val f.property hf), fun hf => hf ▸ rfl⟩
    simp_rw [he]
    convert Fintype.sum_ite_eq' ⟨e,h⟩ A using 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x = ⟨e,h⟩ <;> simp [hx]
  · rw [dite_eq_right h]
    have he (f : F) : rgPlanarEdgeOrbit T f.val.val ≠ rgPlanarEdgeOrbit T e.val :=
      fun hf => h (hi f.val f.property hf ▸ f.property)
    simp [he]

/-- The underlying set of original paired edges of one common input. -/
@[expose] noncomputable def TorusFirstTreesPlanarInput.edges :
    TorusFirstTreesPlanarInput → Finset (HexVertex × HexVertex)
  | .inl P => rgPlanarPatternEdges P
  | .inr e => {e.val}

theorem TorusFirstTreesPlanarInput.edges_spec (p : TorusFirstTreesPlanarInput)
    {e : HexVertex × HexVertex} (he : e ∈ p.edges) :
    honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧ e.1 ∈ p.support ∧ e.2 ∈ p.support := by
  cases p with
  | inl P =>
    change e ∈ rgPlanarPatternEdges P at he
    have h := P.2.1.mem_toFinset.mp he
    exact ⟨P.1.2.1 _ h, P.blackFirst _ h,
      Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩⟩
  | inr q =>
    change e ∈ ({q.val} : Finset (HexVertex × HexVertex)) at he
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨q.property.1, q.property.2, by simp [TorusFirstTreesPlanarInput.support],
      by simp [TorusFirstTreesPlanarInput.support]⟩

/-- One finite planar enumeration for both colours of all original sites
needed by the common piece. -/
@[expose] noncomputable def torusFirstTreesChartCoordinate (S : Finset HexCoord) :
    Fin (Fintype.card {x // x ∈ S}) → HexCoord :=
  fun i => ((Fintype.equivFin {x // x ∈ S}).symm i).val

/-- Encode each black–white pair on the same finite chart used for the
whole tuple. Short chart coordinates retain the exact original edge order. -/
@[expose] noncomputable def TorusFirstTreesPlanarInput.edgesInChart
    (p : TorusFirstTreesPlanarInput) (S : Finset HexCoord)
    (hp : p.support.image Prod.fst ⊆ S) :
    List (Fin (Fintype.card {x // x ∈ S}) × Fin (Fintype.card {x // x ∈ S})) :=
  (p.edges.toList.attach).map fun e =>
    ((Fintype.equivFin {x // x ∈ S}) ⟨e.val.1.1, hp (Finset.mem_image_of_mem _
        (p.edges_spec (Finset.mem_toList.mp e.property)).2.2.1)⟩,
     (Fintype.equivFin {x // x ∈ S}) ⟨e.val.2.1, hp (Finset.mem_image_of_mem _
        (p.edges_spec (Finset.mem_toList.mp e.property)).2.2.2)⟩)

private theorem chart_edge_ends (p : TorusFirstTreesPlanarInput) (S : Finset HexCoord)
    (hp : p.support.image Prod.fst ⊆ S) (e : {e // e ∈ p.edges.toList}) :
    let ix := (Fintype.equivFin {x // x ∈ S})
    let b := ix ⟨e.val.1.1, hp (Finset.mem_image_of_mem _
      (p.edges_spec (Finset.mem_toList.mp e.property)).2.2.1)⟩
    let w := ix ⟨e.val.2.1, hp (Finset.mem_image_of_mem _
      (p.edges_spec (Finset.mem_toList.mp e.property)).2.2.2)⟩
    (blackVertex (torusFirstTreesChartCoordinate S b),
      whiteVertex (torusFirstTreesChartCoordinate S w)) = e.val := by
  intro ix b w
  have h := p.edges_spec (Finset.mem_toList.mp e.property)
  have hW : e.val.2.2 = false := by
    rcases h.1 with h₁ | h₂
    · exact h₁.2.1
    · exact False.elim (Bool.false_ne_true (h₂.2.1.symm.trans h.2.1))
  apply Prod.ext
  · exact Prod.ext (congrArg Subtype.val (ix.symm_apply_apply _)) h.2.1.symm
  · exact Prod.ext (congrArg Subtype.val (ix.symm_apply_apply _)) hW.symm

/-- Encoding the edges in the chart retains every original pair and
its orientation. -/
theorem TorusFirstTreesPlanarInput.edgesInChart_recover
    (p : TorusFirstTreesPlanarInput) (S : Finset HexCoord)
    (hp : p.support.image Prod.fst ⊆ S) :
    ((p.edgesInChart S hp).map (fun e =>
      (blackVertex (torusFirstTreesChartCoordinate S e.1),
        whiteVertex (torusFirstTreesChartCoordinate S e.2)))) = p.edges.toList := by
  unfold TorusFirstTreesPlanarInput.edgesInChart
  rw [List.map_map]
  calc
    _ = p.edges.toList.attach.map Subtype.val := by
      apply List.map_congr_left
      intro e _
      exact chart_edge_ends p S hp e
    _ = p.edges.toList := List.attach_map_subtype_val _

/-- Every pair in the common finite chart is an original honeycomb
edge, even in the source-only summand. -/
theorem TorusFirstTreesPlanarInput.edgesInChart_adj
    (p : TorusFirstTreesPlanarInput) (S : Finset HexCoord)
    (hp : p.support.image Prod.fst ⊆ S) (e : Fin _ × Fin _)
    (he : e ∈ p.edgesInChart S hp) :
    honeycomb.Adj (blackVertex (torusFirstTreesChartCoordinate S e.1))
      (whiteVertex (torusFirstTreesChartCoordinate S e.2)) := by
  have hm := List.mem_map_of_mem (f := fun e =>
    (blackVertex (torusFirstTreesChartCoordinate S e.1),
      whiteVertex (torusFirstTreesChartCoordinate S e.2))) he
  rw [p.edgesInChart_recover S hp] at hm
  exact (p.edges_spec (Finset.mem_toList.mp hm)).1

/-- The ordered chart edges project to the complete torus interaction or
the complete free-source pair. The arbitrary enumeration of a quotient
finset is compared by permutation of whole pairs. -/
theorem TorusFirstTreesPlanarInput.edgesInChart_project_perm
    (p : TorusFirstTreesPlanarInput) (S : Finset HexCoord)
    (hp : p.support.image Prod.fst ⊆ S) (T : RGTorusShape)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)) :
    let P := (p.project T hi).elim id torusFirstTreesFreeSourcePattern
    (((p.edgesInChart S hp).map fun e =>
      rgPlanarEdgeOrbit T (blackVertex (torusFirstTreesChartCoordinate S e.1),
        whiteVertex (torusFirstTreesChartCoordinate S e.2)))).Perm P.val.toList := by
  intro P
  let orbit := rgPlanarEdgeOrbit T
  have hmap : (p.edges.image orbit) = P.val := by
    cases p <;> rfl
  have h : ((p.edgesInChart S hp).map fun e => orbit
      (blackVertex (torusFirstTreesChartCoordinate S e.1),
        whiteVertex (torusFirstTreesChartCoordinate S e.2))) = p.edges.toList.map orbit := by
    rw [← p.edgesInChart_recover S hp, List.map_map]
    rfl
  rw [h]
  have hinj : ∀ a ∈ p.edges.toList, ∀ b ∈ p.edges.toList, orbit a = orbit b → a = b := by
    intro a ha b hb hab
    obtain ⟨haa, hba, ha₁, ha₂⟩ := p.edges_spec (Finset.mem_toList.mp ha)
    obtain ⟨hbb, hbb', hb₁, hb₂⟩ := p.edges_spec (Finset.mem_toList.mp hb)
    obtain ⟨h₁,h₂⟩ := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T haa hbb hba hbb' hab
    exact Prod.ext (hi ha₁ hb₁ h₁) (hi ha₂ hb₂ h₂)
  apply List.perm_of_nodup_nodup_toFinset_eq
    ((List.nodup_map_iff_inj_on (Finset.nodup_toList _)).2 hinj) (Finset.nodup_toList _)
  rw [Finset.toList_toFinset, ← hmap]
  ext e
  simp [Finset.mem_image]

/-- Extend the fixed source coordinates by zero on the planar edge carrier. -/
@[expose] noncomputable def torusFirstTreesPlanarSource
    (F : Finset TorusFirstTreesPlanarSourceEdge) (A : F → ℂ)
    (e : HexVertex × HexVertex) : ℂ :=
  ∑ f : F, if f.val.val = e then A f else 0

/-- One interaction or free-source factor calculated on its original
planar edges. All input sorts use the same finite set of sources. -/
@[expose] noncomputable def TorusFirstTreesPlanarInput.sourceFactor
    (F : Finset TorusFirstTreesPlanarSourceEdge) (A : F → ℂ) :
    TorusFirstTreesPlanarInput → ℂ
  | .inl P => rgPlanarPatternSourceMultiplier P (torusFirstTreesPlanarSource F A)
  | .inr e => Complex.exp (torusFirstTreesPlanarSource F A e.val)-1

/-- In an injective chart the entire source factor, including all
inactive edges and the source-only subtraction, is transported
exactly to the corresponding torus input. -/
theorem TorusFirstTreesPlanarInput.project_sourceFactor_eq
    (T : RGTorusShape) (p : TorusFirstTreesPlanarInput)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (A : F → ℂ)
    (V : Finset HexVertex) (hp : p.support ⊆ V)
    (hF : ∀ f ∈ F, f.val.1 ∈ V ∧ f.val.2 ∈ V)
    (hV : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (V : Set HexVertex)) :
    let h := hV.mono hp
    let a := torusFirstTreesProjectedSource T F A
    (p.project T h).elim (fun P => rgTorusPatternSourceMultiplier P a)
      (fun e => Complex.exp (a e)-1) = p.sourceFactor F A := by
  intro h a
  let O := rgPlanarEdgeOrbit T
  have heq (e : HexVertex × HexVertex) (he : e ∈ p.edges) (f : F) :
      O f.val.val = O e ↔ f.val.val = e := by
    obtain ⟨hadj,hb,h₁,h₂⟩ := p.edges_spec he
    have hf := hF f.val f.property
    constructor
    · intro hE
      have hh := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T
        f.val.property.1 hadj f.val.property.2 hb hE
      exact Prod.ext (hV hf.1 (hp h₁) hh.1) (hV hf.2 (hp h₂) hh.2)
    · intro hE
      rw [hE]
  have hquery (e : HexVertex × HexVertex) (he : e ∈ p.edges) :
      a (O e) = torusFirstTreesPlanarSource F A e := by
    unfold a torusFirstTreesProjectedSource torusFirstTreesPlanarSource
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f.val.val = e
    · simp [hf,O]
    · have hne := (heq e he f).not.mpr hf
      simp [O] at hne
      simp [O,hf,hne]
  have hinj : Set.InjOn O (p.edges : Set (HexVertex × HexVertex)) := by
    intro e he f hf hef
    obtain ⟨hea,heb,he₁,he₂⟩ := p.edges_spec he
    obtain ⟨hfa,hfb,hf₁,hf₂⟩ := p.edges_spec hf
    have hh := torusFirstTrees_orbitEndpoints_eq_of_blackFirst T hea hfa heb hfb hef
    exact Prod.ext (h he₁ hf₁ hh.1) (h he₂ hf₂ hh.2)
  cases p with
  | inl P =>
    change (∏ e ∈ (rgPlanarPatternEdges P).image O, Complex.exp (a e)) =
      ∏ e ∈ rgPlanarPatternEdges P, Complex.exp (torusFirstTreesPlanarSource F A e)
    change Set.InjOn O (rgPlanarPatternEdges P : Set (HexVertex × HexVertex)) at hinj
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun e he => congrArg Complex.exp (hquery e he)
  | inr e =>
    change Complex.exp (a (O e.val)) - 1 =
      Complex.exp (torusFirstTreesPlanarSource F A e.val) - 1
    rw [hquery _ (Finset.mem_singleton_self _)]

end TiltedIsing.Impl.RG
