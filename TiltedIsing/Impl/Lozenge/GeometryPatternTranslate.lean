-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMatchingFiber
public import TiltedIsing.Impl.Lozenge.GeometryNormalize

/-!
# Translating lozenge matching fibers

§3.1.2 [`sec:fattening`] counts actual patterns modulo translations. The grid-normalizing
translation acts simultaneously on every class matching and on their union.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Translating both endpoints preserves the orientation in §3.1.2 [`sec:fattening`]. -/
theorem edgeOrientation_gridTriangleTranslate (n : ℕ+) (d : HexCoord) (v w : HexVertex) :
    edgeOrientation (gridTriangleTranslate n d v) (gridTriangleTranslate n d w) =
      edgeOrientation v w := by
  rcases v with ⟨⟨x, y⟩, b⟩
  rcases w with ⟨⟨z, t⟩, c⟩
  cases b <;> simp [edgeOrientation, gridTriangleTranslate, honeycombNeighborCoord,
    Prod.ext_iff] <;> split_ifs <;> simp_all <;> omega

/-- Translating both triangles preserves honeycomb incidence. -/
theorem honeycomb_adj_gridTriangleTranslate (n : ℕ+) (d : HexCoord)
    (v w : HexVertex) :
    honeycomb.Adj (gridTriangleTranslate n d v) (gridTriangleTranslate n d w) ↔
      honeycomb.Adj v w := by
  have hf (v w : HexVertex) :
      honeycombForward (gridTriangleTranslate n d v) (gridTriangleTranslate n d w) ↔
        honeycombForward v w := by
    rcases v with ⟨⟨x, y⟩, b⟩
    rcases w with ⟨⟨z, t⟩, c⟩
    simp only [honeycombForward, gridTriangleTranslate, Prod.mk.injEq]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro i
    fin_cases i <;> simp [honeycombNeighborCoord, Prod.ext_iff] <;> omega
  exact or_congr (hf v w) (hf w v)

/-- Translation on the existing unordered lozenge carrier, §3.1.2 [`sec:fattening`]. -/
def translateLozengePattern (n : ℕ+) (d : HexCoord) (P : Finset (Sym2 HexVertex)) :
    Finset (Sym2 HexVertex) := P.image (Sym2.map (gridTriangleTranslate n d))

@[simp] theorem translateLozengePattern_add (n : ℕ+) (d e : HexCoord)
    (P : Finset (Sym2 HexVertex)) :
    translateLozengePattern n d (translateLozengePattern n e P) =
      translateLozengePattern n (d + e) P := by
  simp only [translateLozengePattern, Finset.image_image]
  congr 1
  funext a
  induction a using Sym2.ind with
  | _ v w => simp [Function.comp_def]

@[simp] theorem translateLozengePattern_zero (n : ℕ+) (P : Finset (Sym2 HexVertex)) :
    translateLozengePattern n 0 P = P := by
  have hf : Sym2.map (gridTriangleTranslate n 0) = id := by
    funext a
    induction a using Sym2.ind with
    | _ v w => simp
  simp [translateLozengePattern, hf]

/-- Translating the pattern translates exactly its triangle support. -/
theorem lozengePatternSupport_translate (n : ℕ+) (d : HexCoord)
    (P : Finset (Sym2 HexVertex)) :
    lozengePatternSupport (translateLozengePattern n d P) =
      translateTriangleSupport n d (lozengePatternSupport P) := by
  classical
  ext v
  obtain ⟨w, rfl⟩ := (gridTriangleTranslate_bijective n d).2 v
  rw [mem_translateTriangleSupport]
  simp only [lozengePatternSupport, translateLozengePattern, Finset.mem_biUnion,
    Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨f, hf, rfl⟩, hv⟩
    refine ⟨f, hf, ?_⟩
    induction f using Sym2.ind with
    | _ x y =>
      simpa only [Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.mem_insert,
        Finset.mem_singleton, (gridTriangleTranslate_bijective n d).1.eq_iff] using hv
  · rintro ⟨e, he, hv⟩
    refine ⟨Sym2.map (gridTriangleTranslate n d) e, ⟨e, he, rfl⟩, ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      simpa only [Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.mem_insert,
        Finset.mem_singleton, (gridTriangleTranslate_bijective n d).1.eq_iff] using hv

/-- Translations preserve actual partial matchings and their overlap agreement. -/
theorem IsLozengeMatching.translate {P : Finset (Sym2 HexVertex)}
    (hP : IsLozengeMatching P) (n : ℕ+) (d : HexCoord) :
    IsLozengeMatching (translateLozengePattern n d P) := by
  classical
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    have h := hP.1 f hf
    induction f using Sym2.ind with
    | _ v w => exact (honeycomb_adj_gridTriangleTranslate n d v w).mpr h
  · intro e he f hf hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    have hab : a ≠ b := fun h => hne (congrArg _ h)
    have hd := hP.2 a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨w, rfl⟩ := (gridTriangleTranslate_bijective n d).2 v
    have hm (a : Sym2 HexVertex) :
        gridTriangleTranslate n d w ∈ (Sym2.map (gridTriangleTranslate n d) a).toFinset ↔
          w ∈ a.toFinset := by
      induction a using Sym2.ind with
      | _ x y =>
        simp only [Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.mem_insert,
          Finset.mem_singleton, (gridTriangleTranslate_bijective n d).1.eq_iff]
    exact Finset.disjoint_left.mp hd ((hm a).mp hv) ((hm b).mp hw)

/-- Translation of a matching patch to its translated support. -/
def SixUnionPatternOnSupport.translate {V : Finset HexVertex}
    (P : SixUnionPatternOnSupport V) (n : ℕ+) (d : HexCoord) :
    SixUnionPatternOnSupport (translateTriangleSupport n d V) :=
  ⟨translateLozengePattern n d P.val, P.property.1.translate n d,
    by rw [lozengePatternSupport_translate, P.property.2]⟩

/-- Translation is an equivalence between the actual supported triangle types. -/
def supportVertexTranslation (n : ℕ+) (d : HexCoord) (V : Finset HexVertex) :
    SupportVertex V ≃ SupportVertex (translateTriangleSupport n d V) where
  toFun v := ⟨gridTriangleTranslate n d v.val,
    Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩
  invFun w := ⟨gridTriangleTranslate n (-d) w.val, by
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp w.property
    rw [← he]
    simpa using hv⟩
  left_inv v := by apply Subtype.ext; simp
  right_inv w := by apply Subtype.ext; simp

/-- The candidate count is invariant under the normalization translation. -/
theorem blackVertexCount_translate (n : ℕ+) (d : HexCoord) (V : Finset HexVertex) :
    blackVertexCount (translateTriangleSupport n d V) = blackVertexCount V := by
  classical
  symm
  apply Finset.card_bij (fun v _ => supportVertexTranslation n d V v)
  · intro v hv
    simpa [blackSupportVertices, supportVertexTranslation, gridTriangleTranslate] using hv
  · intro v hv w hw h
    exact (supportVertexTranslation n d V).injective h
  · intro w hw
    obtain ⟨v, rfl⟩ := (supportVertexTranslation n d V).surjective w
    refine ⟨v, ?_, rfl⟩
    simpa [blackSupportVertices, supportVertexTranslation, gridTriangleTranslate] using hw

/-- The induced matching graph translates edge for edge. -/
theorem sixUnionPatternGraph_translate_adj {V : Finset HexVertex}
    (P : SixUnionPatternOnSupport V) (n : ℕ+) (d : HexCoord) (v w : SupportVertex V) :
    (sixUnionPatternGraph (P.translate n d)).Adj
      (supportVertexTranslation n d V v) (supportVertexTranslation n d V w) ↔
      (sixUnionPatternGraph P).Adj v w := by
  classical
  change Sym2.map (gridTriangleTranslate n d) s(v.val, w.val) ∈
    P.val.image (Sym2.map (gridTriangleTranslate n d)) ↔ s(v.val, w.val) ∈ P.val
  exact Finset.mem_image.trans ⟨fun ⟨e, he, h⟩ =>
    (Sym2.map.injective (gridTriangleTranslate_bijective n d).1 h) ▸ he,
      fun h => ⟨_, h, rfl⟩⟩

/-- Exceptional selections translate exactly, with the same fixed orientation. -/
theorem sixUnionPatternExceptions_translate {V : Finset HexVertex}
    (P : SixUnionPatternOnSupport V) (n : ℕ+) (d : HexCoord) (o : Fin 3) :
    sixUnionPatternExceptions (P.translate n d) o = sixUnionPatternExceptions P o := by
  classical
  let e := supportVertexTranslation n d V
  have hm (v : SupportVertex V) :
      e v ∈ matchingOrientationBlackVertices (sixUnionPatternMatching (P.translate n d)).val o ↔
        v ∈ matchingOrientationBlackVertices (sixUnionPatternMatching P).val o := by
    simp only [matchingOrientationBlackVertices, Finset.mem_filter, blackSupportVertices,
      Finset.mem_attach, true_and]
    have hv₀ : v ∈ V.attach := Finset.mem_attach V v
    have hv₁ : e v ∈ (translateTriangleSupport n d V).attach :=
      Finset.mem_attach _ (e v)
    simp only [hv₀, hv₁, true_and]
    have hcolor : (e v).val.2 = v.val.2 := rfl
    rw [hcolor]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨w, hw, ho⟩
      obtain ⟨u, rfl⟩ := e.surjective w
      refine ⟨u, (sixUnionPatternGraph_translate_adj P n d v u).mp hw, ?_⟩
      exact (edgeOrientation_gridTriangleTranslate n d v.val u.val).symm.trans ho
    · rintro ⟨w, hw, ho⟩
      refine ⟨e w, (sixUnionPatternGraph_translate_adj P n d v w).mpr hw, ?_⟩
      exact (edgeOrientation_gridTriangleTranslate n d v.val w.val).trans ho
  unfold sixUnionPatternExceptions
  symm
  apply Finset.card_bij (fun v _ => e v)
  · intro v hv
    exact (hm v).mpr hv
  · intro v hv w hw h
    exact e.injective h
  · intro w hw
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨v, (hm v).mp hw, rfl⟩

/-- All classes and the remainder translate simultaneously, preserving the common
exceptional budget and every overlap agreement, §3.1.2 [`sec:fattening`]. -/
noncomputable def SixUnionPatternFiber.translate {V : Fin 6 → Finset HexVertex}
    {V₀ : Finset HexVertex} {o : Fin 6 → Fin 3} {m : ℕ}
    (Z : SixUnionPatternFiber V V₀ o m) (n : ℕ+) (d : HexCoord) :
    SixUnionPatternFiber (fun i => translateTriangleSupport n d (V i))
      (translateTriangleSupport n d V₀) o m := by
  classical
  refine ⟨translateLozengePattern n d Z.val, Z.property.1.translate n d, ?_⟩
  obtain ⟨P, P₀, hZ, hm⟩ := Z.property.2
  refine ⟨(fun i => (P i).translate n d), P₀.translate n d, ?_, ?_⟩
  · simp only [hZ, translateLozengePattern, Finset.image_union, Finset.biUnion_image,
      SixUnionPatternOnSupport.translate]
  · simpa only [sixUnionPatternExceptions_translate] using hm

@[simp] theorem SixUnionPatternFiber.translate_val {V : Fin 6 → Finset HexVertex}
    {V₀ : Finset HexVertex} {o : Fin 6 → Fin 3} {m : ℕ}
    (Z : SixUnionPatternFiber V V₀ o m) (n : ℕ+) (d : HexCoord) :
    (Z.translate n d).val = translateLozengePattern n d Z.val := by
  rfl

/-- A whole-cell translation is an ordinary lattice translation of lozenges. -/
theorem translateLozengePattern_as_unit (n : ℕ+) (d : HexCoord)
    (P : Finset (Sym2 HexVertex)) :
    translateLozengePattern n d P =
      translateLozengePattern 1 ((n : ℤ) * d.1, (n : ℤ) * d.2) P := by
  unfold translateLozengePattern
  rw [gridTriangleTranslate_as_unit n d]

/-- Translation orbits of actual lozenge patterns, §3.1.2 [`sec:fattening`]. -/
def lozengePatternTranslationSetoid : Setoid (Finset (Sym2 HexVertex)) where
  r P Q := ∃ d : HexCoord, translateLozengePattern 1 d P = Q
  iseqv := ⟨fun P => ⟨0, by simp⟩, by
    rintro P Q ⟨d, rfl⟩
    exact ⟨-d, by simp⟩,
    by
      rintro P Q S ⟨d, rfl⟩ ⟨e, rfl⟩
      exact ⟨e + d, by simp⟩⟩

end TiltedIsing.Impl.Lozenge
