-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryCount

import Mathlib.Tactic

/-!
# Translation normalization for support codes

§3.1.2 [`sec:fattening`] counts support shapes up to translation. A grid translation by `d`
acts on the triangle coordinates by `n d`; it preserves colors, ownership,
and the budgets for recorded cells and fine triangles.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Translation by whole side-`n` cells, on the existing triangle carrier
(§3.1.2 [`sec:fattening`]). -/
def gridTriangleTranslate (n : ℕ+) (d : HexCoord) (v : HexVertex) : HexVertex :=
  ((v.1.1 + (n : ℤ) * d.1, v.1.2 + (n : ℤ) * d.2), v.2)

@[simp] theorem gridTriangleTranslate_zero (n : ℕ+) (v : HexVertex) :
    gridTriangleTranslate n 0 v = v := by
  rcases v with ⟨⟨x, y⟩, b⟩
  simp [gridTriangleTranslate]

@[simp] theorem gridTriangleTranslate_add (n : ℕ+) (d e : HexCoord) (v : HexVertex) :
    gridTriangleTranslate n d (gridTriangleTranslate n e v) =
      gridTriangleTranslate n (d + e) v := by
  ext <;> simp [gridTriangleTranslate] <;> ring

/-- Grid translation is bijective on triangles. -/
theorem gridTriangleTranslate_bijective (n : ℕ+) (d : HexCoord) :
    Function.Bijective (gridTriangleTranslate n d) := by
  have hinv (v : HexVertex) :
      gridTriangleTranslate n (-d) (gridTriangleTranslate n d v) = v := by simp
  exact ⟨Function.LeftInverse.injective hinv,
    fun v => ⟨gridTriangleTranslate n (-d) v, by simp⟩⟩

/-- Owning cells translate by the same grid displacement, §3.1.2 [`sec:fattening`]. -/
@[simp] theorem supportCell_gridTriangleTranslate (n : ℕ+) (d : HexCoord) (v : HexVertex) :
    supportCell n (gridTriangleTranslate n d v) = supportCell n v + d := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  ext <;> simp [supportCell, gridTriangleTranslate, Int.add_mul_ediv_left, hn]

/-- Translation of finite cell sets, §3.1.2 [`sec:fattening`]. -/
def translateSupportCells (d : HexCoord) (P : Finset HexCoord) : Finset HexCoord :=
  P.image (fun p => p + d)

/-- Translation of finite triangle supports, §3.1.2 [`sec:fattening`]. -/
def translateTriangleSupport (n : ℕ+) (d : HexCoord) (V : Finset HexVertex) :
    Finset HexVertex := V.image (gridTriangleTranslate n d)

@[simp] theorem mem_translateTriangleSupport (n : ℕ+) (d : HexCoord)
    (V : Finset HexVertex) (v : HexVertex) :
    gridTriangleTranslate n d v ∈ translateTriangleSupport n d V ↔ v ∈ V := by
  exact Finset.mem_image.trans ⟨fun ⟨w, hw, heq⟩ =>
    (gridTriangleTranslate_bijective n d).1 heq ▸ hw, fun h => ⟨v, h, rfl⟩⟩

@[simp] theorem translateTriangleSupport_add (n : ℕ+) (d e : HexCoord)
    (V : Finset HexVertex) :
    translateTriangleSupport n d (translateTriangleSupport n e V) =
      translateTriangleSupport n (d + e) V := by
  simp [translateTriangleSupport, Finset.image_image, Function.comp_def]

@[simp] theorem translateTriangleSupport_zero (n : ℕ+) (V : Finset HexVertex) :
    translateTriangleSupport n 0 V = V := by
  change V.image (gridTriangleTranslate n 0) = V
  simpa only [show gridTriangleTranslate n 0 = id from funext (gridTriangleTranslate_zero n)] using (Finset.image_id (s := V))

@[simp] theorem card_translateTriangleSupport (n : ℕ+) (d : HexCoord)
    (V : Finset HexVertex) : (translateTriangleSupport n d V).card = V.card :=
  Finset.card_image_of_injective _ (gridTriangleTranslate_bijective n d).1

@[simp] theorem card_translateSupportCells (d : HexCoord) (P : Finset HexCoord) :
    (translateSupportCells d P).card = P.card :=
  Finset.card_image_of_injective _ (add_left_injective d)

/-- Entire cells translate to entire cells, §3.1.2 [`sec:fattening`]. -/
theorem cellTriangles_translate (n : ℕ+) (d p : HexCoord) :
    cellTriangles n (p + d) = translateTriangleSupport n d (cellTriangles n p) := by
  apply Finset.ext
  intro w
  obtain ⟨v, rfl⟩ := (gridTriangleTranslate_bijective n d).2 w
  simp only [mem_cellTriangles, supportCell_gridTriangleTranslate,
    mem_translateTriangleSupport, add_left_inj]

/-- The triangle cover of a recorded cell set commutes with translation. -/
theorem cellCover_translate (n : ℕ+) (d : HexCoord) (P : Finset HexCoord) :
    (translateSupportCells d P).biUnion (cellTriangles n) =
      translateTriangleSupport n d (P.biUnion (cellTriangles n)) := by
  ext w
  obtain ⟨v, rfl⟩ := (gridTriangleTranslate_bijective n d).2 w
  simp [translateSupportCells, Finset.mem_biUnion, mem_cellTriangles]

/-- The ternary cell labels are preserved by translation, §3.1.2 [`sec:fattening`]. -/
theorem supportCellLabel_translate (n : ℕ+) (d : HexCoord)
    (V : Finset HexVertex) (p : HexCoord) :
    supportCellLabel n (translateTriangleSupport n d V) (p + d) =
      supportCellLabel n V p := by
  have hsub : cellTriangles n (p + d) ⊆ translateTriangleSupport n d V ↔
      cellTriangles n p ⊆ V := by
    rw [cellTriangles_translate]
    exact Finset.image_subset_image_iff (gridTriangleTranslate_bijective n d).1
  have hdis : Disjoint (cellTriangles n (p + d)) (translateTriangleSupport n d V) ↔
      Disjoint (cellTriangles n p) V := by
    rw [cellTriangles_translate]
    exact Finset.disjoint_image (gridTriangleTranslate_bijective n d).1
  simp only [supportCellLabel, hsub, hdis]

/-- Grid-supported sets stay in their code carrier under translation, §3.1.2 [`sec:fattening`]. -/
def GridSupported.translate (n : ℕ+) (d : HexCoord) (P : Finset HexCoord)
    (B : Finset HexVertex) (V : GridSupported n P B) :
    GridSupported n (translateSupportCells d P) (translateTriangleSupport n d B) := by
  refine ⟨translateTriangleSupport n d V.val, ?_, ?_⟩
  · rw [cellCover_translate]
    exact Finset.image_subset_image V.property.1
  · intro q hq hmix
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [supportCellLabel_translate] at hmix
    rw [cellTriangles_translate]
    exact Finset.image_subset_image (V.property.2 p hp hmix)

/-- Corner adjacency is invariant under translations of the cell lattice. -/
theorem supportCornerAdj_translate (d p q : HexCoord) :
    SupportCornerAdj (p + d) (q + d) ↔ SupportCornerAdj p q := by
  simp [SupportCornerAdj]

/-- Translating a connected cell animal keeps it connected, §3.1.2 [`sec:fattening`]. -/
theorem supportCells_connected_translate (d : HexCoord) (P : Finset HexCoord)
    (hP : (supportCornerGraph.induce (P : Set HexCoord)).Connected) :
    (supportCornerGraph.induce (translateSupportCells d P : Set HexCoord)).Connected := by
  let f : (supportCornerGraph.induce (P : Set HexCoord)) →g
      (supportCornerGraph.induce (translateSupportCells d P : Set HexCoord)) :=
    { toFun := fun p => ⟨p.val + d, Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩⟩
      map_rel' := by
        intro p q hpq
        exact (supportCornerAdj_translate d p.val q.val).mpr hpq }
  apply hP.map f
  intro q
  obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp q.property
  exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩

/-- The lexicographically least occupied cell, §3.1.2 [`sec:fattening`]. First minimize the
first coordinate, then the second among cells having that first coordinate. -/
noncomputable def supportLexRoot (P : Finset HexCoord) (hP : P.Nonempty) : HexCoord :=
  let x := (P.image Prod.fst).min' (hP.image _)
  let row := P.filter (fun p => p.1 = x)
  have hrow : row.Nonempty := by
    obtain ⟨p, hp, hx⟩ := Finset.mem_image.mp (Finset.min'_mem (P.image Prod.fst) (hP.image _))
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩⟩
  (x, (row.image Prod.snd).min' (hrow.image _))

/-- The chosen lexicographic root is an actual occupied cell. -/
theorem supportLexRoot_mem (P : Finset HexCoord) (hP : P.Nonempty) :
    supportLexRoot P hP ∈ P := by
  let x := (P.image Prod.fst).min' (hP.image _)
  let row := P.filter (fun p => p.1 = x)
  have hrow : row.Nonempty := by
    obtain ⟨p, hp, hx⟩ := Finset.mem_image.mp (Finset.min'_mem (P.image Prod.fst) (hP.image _))
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩⟩
  change (x, (row.image Prod.snd).min' (hrow.image _)) ∈ P
  obtain ⟨p, hp, hy⟩ := Finset.mem_image.mp
    (Finset.min'_mem (row.image Prod.snd) (hrow.image _))
  obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hp
  have heq : p = (x, (row.image Prod.snd).min' (hrow.image _)) := Prod.ext hx hy
  exact heq ▸ hp

/-- Translating the least cell to zero produces one of the counted rooted animals. -/
theorem normalizeSupportCells_mem (P : Finset HexCoord)
    (hconn : (supportCornerGraph.induce (P : Set HexCoord)).Connected)
    (hP : P.Nonempty) (M : ℕ) (hcard : P.card ≤ M) :
    translateSupportCells (-supportLexRoot P hP) P ∈ supportCornerAnimalsRootedUpTo M := by
  apply supportCornerAnimalsRootedUpTo_mem_of_connected
  · exact supportCells_connected_translate _ _ hconn
  · exact Finset.mem_image.mpr ⟨supportLexRoot P hP, supportLexRoot_mem P hP, by simp; rfl⟩
  · simpa using hcard

/-- Translate a dependent seven-support code, including its fine-cell locations,
without changing the fine-triangle budget (§3.1.2 [`sec:fattening`]). -/
noncomputable def sevenSupportsFineCellCode_translate (n : ℕ+) (d : HexCoord)
    (P : Finset HexCoord) (K : ℕ) (code : sevenSupportsFineCellCode n P K) :
    sevenSupportsFineCellCode n (translateSupportCells d P) K := by
  classical
  let Q := code.1.val.val
  have hQP : Q ⊆ P := Finset.mem_powerset.mp code.1.val.property
  have hQP' : translateSupportCells d Q ⊆ translateSupportCells d P :=
    Finset.image_subset_image hQP
  have hK : ((translateSupportCells d Q).biUnion (cellTriangles n)).card ≤ K := by
    rw [cellCover_translate, card_translateTriangleSupport]
    exact code.1.property
  refine ⟨⟨⟨translateSupportCells d Q, Finset.mem_powerset.mpr hQP'⟩, hK⟩, ?_⟩
  intro i
  refine ⟨translateTriangleSupport n d (code.2 i).val, ?_⟩
  have h := (GridSupported.translate n d P (Q.biUnion (cellTriangles n)) (code.2 i)).property
  simpa only [GridSupported.translate, cellCover_translate] using h

/-- The translated dependent code decodes to the translated actual triangle supports. -/
theorem sevenSupportsFineCellCode_translate_decodes (n : ℕ+) (d : HexCoord)
    (P : Finset HexCoord) (K : ℕ) (code : sevenSupportsFineCellCode n P K)
    (i : Fin 7) :
    ((sevenSupportsFineCellCode_translate n d P K code).2 i).val =
      translateTriangleSupport n d (code.2 i).val := by
  simp [sevenSupportsFineCellCode_translate]

/-- Normalize any connected seven-support code at its lexicographically least cell.
The result inhabits precisely the finite family already counted in §3.1.2 [`sec:fattening`]. -/
noncomputable def normalizeSupportCode (n : ℕ+) (P : Finset HexCoord) (M K : ℕ)
    (hconn : (supportCornerGraph.induce (P : Set HexCoord)).Connected)
    (hP : P.Nonempty) (hcard : P.card ≤ M) (code : sevenSupportsFineCellCode n P K) :
    supportAnimalCodeFamily n M K :=
  ⟨⟨translateSupportCells (-supportLexRoot P hP) P,
      normalizeSupportCells_mem P hconn hP M hcard⟩,
    sevenSupportsFineCellCode_translate n (-supportLexRoot P hP) P K code⟩

/-- Normalization moves every decoded support by the same lattice translation. -/
theorem normalizeSupportCode_decodes (n : ℕ+) (P : Finset HexCoord) (M K : ℕ)
    (hconn : (supportCornerGraph.induce (P : Set HexCoord)).Connected)
    (hP : P.Nonempty) (hcard : P.card ≤ M) (code : sevenSupportsFineCellCode n P K)
    (i : Fin 7) :
    ((normalizeSupportCode n P M K hconn hP hcard code).2.2 i).val =
      translateTriangleSupport n (-supportLexRoot P hP) (code.2 i).val := by
  exact sevenSupportsFineCellCode_translate_decodes n _ P K code i

/-- Seven supports admit the prescribed geometric grid budgets when they have a
connected recorded cell set and a fine-cell code (§3.1.2 [`sec:fattening`]). This is a code
carrier; the Euclidean estimates prove membership for the actual class supports. -/
def AdmissibleSupportTuple (n : ℕ+) (M K : ℕ) (V : Fin 7 → Finset HexVertex) : Prop :=
  ∃ (P : Finset HexCoord),
    (supportCornerGraph.induce (P : Set HexCoord)).Connected ∧ P.card ≤ M ∧
      ∃ code : sevenSupportsFineCellCode n P K, ∀ i, (code.2 i).val = V i

/-- Translation orbits of seven supports by whole grid cells, §3.1.2 [`sec:fattening`].
Counting these finer orbits also bounds the number modulo all lattice translations. -/
def supportTupleTranslationSetoid (n : ℕ+) : Setoid (Fin 7 → Finset HexVertex) where
  r V W := ∃ d : HexCoord, ∀ i, translateTriangleSupport n d (V i) = W i
  iseqv := ⟨fun V => ⟨0, by simp⟩, by
    rintro V W ⟨d, hd⟩
    refine ⟨-d, fun i => ?_⟩
    rw [← hd i]
    simp,
    by
      rintro V W X ⟨d, hd⟩ ⟨e, he⟩
      refine ⟨e + d, fun i => ?_⟩
      rw [← translateTriangleSupport_add, hd, he]⟩

/-- The source supports modulo whole-cell translations that meet the code budgets,
§3.1.2 [`sec:fattening`]. -/
def supportTupleOrbits (n : ℕ+) (M K : ℕ) :=
  {q : Quotient (supportTupleTranslationSetoid n) //
    ∃ V, AdmissibleSupportTuple n M K V ∧ Quotient.mk _ V = q}

/-- Every admissible orbit has a code in the finite rooted family; the decoding
clause records a single common translation for all seven supports. -/
theorem supportTupleOrbit_has_code (n : ℕ+) (M K : ℕ)
    (q : supportTupleOrbits n M K) :
    ∃ code : supportAnimalCodeFamily n M K,
      Quotient.mk (supportTupleTranslationSetoid n)
        (fun i => (code.2.2 i).val) = q.val := by
  obtain ⟨V, ⟨P, hconn, hcard, c, hc⟩, hq⟩ := q.property
  have hP : P.Nonempty := by
    obtain ⟨p⟩ := hconn.nonempty
    exact ⟨p.val, p.property⟩
  let code := normalizeSupportCode n P M K hconn hP hcard c
  refine ⟨code, ?_⟩
  rw [← hq]
  apply Quotient.sound
  refine ⟨supportLexRoot P hP, fun i => ?_⟩
  change translateTriangleSupport n (supportLexRoot P hP)
    ((normalizeSupportCode n P M K hconn hP hcard c).2.2 i).val = V i
  rw [normalizeSupportCode_decodes, translateTriangleSupport_add]
  simpa using hc i

/-- Choose a rooted code for each orbit; no canonical choice of fine cells or cover
is presumed (§3.1.2 [`sec:fattening`]). -/
noncomputable def supportTupleOrbitCode (n : ℕ+) (M K : ℕ)
    (q : supportTupleOrbits n M K) : supportAnimalCodeFamily n M K :=
  (supportTupleOrbit_has_code n M K q).choose

/-- Equal rooted codes imply equal translation orbits. This closes the injectivity
gap between an arbitrary translated support and the finite rooted count. -/
theorem supportTupleOrbitCode_injective (n : ℕ+) (M K : ℕ) :
    Function.Injective (supportTupleOrbitCode n M K) := by
  intro q r h
  apply Subtype.ext
  have hq := (supportTupleOrbit_has_code n M K q).choose_spec
  have hr := (supportTupleOrbit_has_code n M K r).choose_spec
  change Quotient.mk _ (fun i => ((supportTupleOrbitCode n M K q).2.2 i).val) = q.val at hq
  change Quotient.mk _ (fun i => ((supportTupleOrbitCode n M K r).2.2 i).val) = r.val at hr
  rw [h] at hq
  exact hq.symm.trans hr

/-- The dependent rooted code family is finite. -/
noncomputable instance supportAnimalCodeFamilyFintype (n : ℕ+) (M K : ℕ) :
    Fintype (supportAnimalCodeFamily n M K) := by
  unfold supportAnimalCodeFamily
  infer_instance

/-- The rooted code count therefore bounds actual support translation orbits,
including the choice of fine cells, §3.1.2 [`sec:fattening`]. -/
theorem supportTupleOrbits_card_le (n : ℕ+) (M K : ℕ) (hM : 1 ≤ M) :
    Nat.card (supportTupleOrbits n M K) ≤ 559872 ^ M * 128 ^ K :=
  (Nat.card_le_card_of_injective _ (supportTupleOrbitCode_injective n M K)).trans
    (supportAnimalCodeFamily_card_le n M K hM)

/-- The actual six classes and remainder satisfy the connected code budgets before
any root is chosen (§3.1.2 [`sec:fattening`]). -/
theorem sixUnionSupports_admissible (n : ℕ+) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (centers : Fin 6 → Set GeometryPlane)
    {l R δ : ℝ} (hl : 2 ≤ l) (hn : (n : ℕ) = ⌊l⌋₊) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1)
    (W T₀ : Finset (HexVertex × HexVertex))
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hU : ∀ i, (U i : Set _) =
      tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion (centers i) R))
    (hUW : ∀ i, U i ⊆ W) (hrem : (T₀.card : ℝ) ≤ δ * W.card)
    (hW : W = (Finset.univ.biUnion U) ∪ T₀)
    (hconn : (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected) :
    AdmissibleSupportTuple n
      (Nat.ceil (98312 * (W.card : ℝ) / l ^ 2))
      (Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (W.card : ℝ)))
      (sixUnionTriangleSupport U T₀) := by
  have hb := sixUnions_supportBudgets_floor n hl hn hR hδ hδl
    φ hφ centers W T₀ U hU hUW hrem
  have hP : (sixClassSupportCells n U T₀).card ≤
      Nat.ceil (98312 * (W.card : ℝ) / l ^ 2) := by
    exact_mod_cast hb.1.trans (Nat.le_ceil _)
  have hK : (sixClassFineTriangles n U T₀).card ≤
      Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (W.card : ℝ)) := by
    exact_mod_cast hb.2.trans (Nat.le_ceil _)
  exact ⟨sixClassSupportCells n U T₀,
    sixClassSupportCells_connected_of_union n W U T₀ hW hconn, hP,
    sixUnionSupportEncoding n U T₀ _ hK,
    sixUnionSupportEncoding_decodes n U T₀ _ hK⟩

/-- Actual geometric support tuples have rooted codes after one common translation;
there is no root-at-zero premise (§3.1.2 [`sec:fattening`]). -/
theorem admissibleSupportTuple_has_rootedCode (n : ℕ+) (M K : ℕ)
    (V : Fin 7 → Finset HexVertex) (hV : AdmissibleSupportTuple n M K V) :
    ∃ (d : HexCoord) (code : supportAnimalCodeFamily n M K),
      ∀ i, (code.2.2 i).val = translateTriangleSupport n d (V i) := by
  obtain ⟨P, hconn, hcard, c, hc⟩ := hV
  have hP : P.Nonempty := by
    obtain ⟨p⟩ := hconn.nonempty
    exact ⟨p.val, p.property⟩
  refine ⟨-supportLexRoot P hP, normalizeSupportCode n P M K hconn hP hcard c, ?_⟩
  intro i
  rw [normalizeSupportCode_decodes, hc i]

/-- A whole-cell translation is an ordinary translation of the lattice. -/
theorem gridTriangleTranslate_as_unit (n : ℕ+) (d : HexCoord) :
    gridTriangleTranslate n d =
      gridTriangleTranslate 1 ((n : ℤ) * d.1, (n : ℤ) * d.2) := by
  funext v
  simp [gridTriangleTranslate]

/-- Support orbits under all lattice translations, with the connected code budgets
on the side-`n` grid, §3.1.2 [`sec:fattening`]. -/
def latticeSupportTupleOrbits (n : ℕ+) (M K : ℕ) :=
  {q : Quotient (supportTupleTranslationSetoid 1) //
    ∃ V, AdmissibleSupportTuple n M K V ∧ Quotient.mk _ V = q}

/-- Every lattice-translation orbit has a code on a rooted cell animal. -/
theorem latticeSupportTupleOrbit_has_code (n : ℕ+) (M K : ℕ)
    (q : latticeSupportTupleOrbits n M K) :
    ∃ code : supportAnimalCodeFamily n M K,
      Quotient.mk (supportTupleTranslationSetoid 1)
        (fun i => (code.2.2 i).val) = q.val := by
  obtain ⟨V, hV, hq⟩ := q.property
  obtain ⟨d, c, hc⟩ := admissibleSupportTuple_has_rootedCode n M K V hV
  refine ⟨c, ?_⟩
  rw [← hq]
  apply Eq.symm
  apply Quotient.sound
  refine ⟨((n : ℤ) * d.1, (n : ℤ) * d.2), fun i => ?_⟩
  change translateTriangleSupport 1 ((n : ℤ) * d.1, (n : ℤ) * d.2) (V i) =
    (c.2.2 i).val
  exact (congrArg (fun f => (V i).image f) (gridTriangleTranslate_as_unit n d)).symm.trans (hc i).symm

/-- Choose a finite rooted code for each orbit under all lattice translations. -/
noncomputable def latticeSupportTupleOrbitCode (n : ℕ+) (M K : ℕ)
    (q : latticeSupportTupleOrbits n M K) : supportAnimalCodeFamily n M K :=
  (latticeSupportTupleOrbit_has_code n M K q).choose

/-- The chosen code distinguishes all ordinary lattice-translation orbits. -/
theorem latticeSupportTupleOrbitCode_injective (n : ℕ+) (M K : ℕ) :
    Function.Injective (latticeSupportTupleOrbitCode n M K) := by
  intro q r h
  apply Subtype.ext
  have hq := (latticeSupportTupleOrbit_has_code n M K q).choose_spec
  have hr := (latticeSupportTupleOrbit_has_code n M K r).choose_spec
  change Quotient.mk _ (fun i => ((latticeSupportTupleOrbitCode n M K q).2.2 i).val) = q.val at hq
  change Quotient.mk _ (fun i => ((latticeSupportTupleOrbitCode n M K r).2.2 i).val) = r.val at hr
  rw [h] at hq
  exact hq.symm.trans hr

/-- The source's count is modulo all lattice translations. This estimate counts
those actual orbits, rather than only already-rooted supports, §3.1.2 [`sec:fattening`]. -/
theorem latticeSupportTupleOrbits_card_le (n : ℕ+) (M K : ℕ) (hM : 1 ≤ M) :
    Nat.card (latticeSupportTupleOrbits n M K) ≤ 559872 ^ M * 128 ^ K :=
  (Nat.card_le_card_of_injective _ (latticeSupportTupleOrbitCode_injective n M K)).trans
    (supportAnimalCodeFamily_card_le n M K hM)

end TiltedIsing.Impl.Lozenge
