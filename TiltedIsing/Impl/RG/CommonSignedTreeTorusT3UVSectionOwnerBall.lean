-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalBallLiftPlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPhysicalSection
public import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetVertexWindow
import Mathlib.Tactic

/-! # Root-centred owners and kept patterns of the finite section

The finite-section comparison keeps the planar patterns whose neighbour chart lies in the open
quarter-systole ball of the pinned root, and are small. The owner section is the root-based matched
site lift. Kept planar patterns correspond bijectively to the small native patterns they project to
(Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The owner section of the finite section: the root-based matched site lift. -/
@[expose] noncomputable def uvSectionOwners (T : RGTorusShape) (root : HexCoord) :
    X[T] → HexCoord :=
  physicalT3UVMatchedSiteLift T root

/-- The planar triangles at distance less than a quarter of the systole minus one from the root.
Every vertex of a pattern with support in this ball has its whole neighbour chart in the open
quarter-systole ball. -/
theorem uvSectionBallSet_finite (root : HexCoord) (R : ℝ) :
    {v : HexVertex | momentumNorm (rgIntegerDisplacement (v.1 - root)) < R}.Finite := by
  let N : ℤ := ⌈R⌉
  have hN : R ≤ (N : ℝ) := Int.le_ceil R
  have hsub : {v : HexVertex | momentumNorm (rgIntegerDisplacement (v.1 - root)) < R} ⊆
      ((Set.Icc (root.1 - N) (root.1 + N)) ×ˢ (Set.Icc (root.2 - N) (root.2 + N))) ×ˢ
        (Set.univ : Set Bool) := by
    rintro ⟨⟨a, b⟩, c⟩ hv
    simp only [Set.mem_ofPred_eq, momentumNorm, rgIntegerDisplacement, Prod.fst_sub,
      Prod.snd_sub, Int.cast_sub] at hv
    have ha : |((a : ℝ) - (root.1 : ℝ))| < R :=
      lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg ((b : ℝ) - (root.2 : ℝ))])) hv
    have hb : |((b : ℝ) - (root.2 : ℝ))| < R :=
      lt_of_le_of_lt (Real.abs_le_sqrt (by nlinarith [sq_nonneg ((a : ℝ) - (root.1 : ℝ))])) hv
    rw [abs_lt] at ha hb
    simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact_mod_cast (by linarith [ha.1] : (root.1 : ℝ) - N ≤ a)
    · exact_mod_cast (by linarith [ha.2] : (a : ℝ) ≤ root.1 + N)
    · exact_mod_cast (by linarith [hb.1] : (root.2 : ℝ) - N ≤ b)
    · exact_mod_cast (by linarith [hb.2] : (b : ℝ) ≤ root.2 + N)
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod Set.finite_univ |>.subset hsub

/-- The ball of radius a quarter of the systole minus one about the root, as a finite set. -/
@[expose] noncomputable def uvSectionBall (T : RGTorusShape) (root : HexCoord) : Finset HexVertex :=
  (uvSectionBallSet_finite root (vacuumTreeSystole T / 4 - 1)).toFinset

theorem mem_uvSectionBall {T : RGTorusShape} {root : HexCoord} {v : HexVertex} :
    v ∈ uvSectionBall T root ↔
      momentumNorm (rgIntegerDisplacement (v.1 - root)) < vacuumTreeSystole T / 4 - 1 :=
  Set.Finite.mem_toFinset _

/-- A planar input is kept when it is a pattern with support in the ball `uvSectionBall` and size
below `cstar * scale`. -/
@[expose] def UVSectionKeep {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (root : HexCoord) (p : TorusFirstTreesPlanarInput) : Prop :=
  ∃ A : RGPlanarPattern, p = .inl A ∧ rgPlanarPatternSupportFinset A ⊆ uvSectionBall T root ∧
    (rgPlanarPatternSize A : ℝ) < D.cstar * (T.scale : ℝ)

/-- Abstract property 1 of a kept predicate: a kept input is a pattern whose support lies in
`uvSectionBall`, and which is small. -/
@[expose] def UVSectionKeepInBall {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (root : HexCoord) (keep : TorusFirstTreesPlanarInput → Prop) : Prop :=
  ∀ p, keep p → ∃ A : RGPlanarPattern, p = .inl A ∧ p.support ⊆ uvSectionBall T root ∧
    (rgPlanarPatternSize A : ℝ) < D.cstar * (T.scale : ℝ)

/-- Abstract property 2 of a kept predicate: an input that is not kept is a free source, or has a
support vertex outside `uvSectionBall` (far), or has size at least `cstar * scale` (oversize). -/
@[expose] def UVSectionNotKeptFarOrOversize {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (root : HexCoord) (keep : TorusFirstTreesPlanarInput → Prop) : Prop :=
  ∀ p, ¬ keep p →
    (∃ e, p = .inr e) ∨
    (∃ x ∈ p.support, x ∉ uvSectionBall T root) ∨
    (∃ A : RGPlanarPattern, p = .inl A ∧ D.cstar * (T.scale : ℝ) ≤ (rgPlanarPatternSize A : ℝ))

section Ball

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape) (root : HexCoord)

private theorem uvSection_norm_sub_lt {x y : HexCoord}
    (hx : momentumNorm (rgIntegerDisplacement (x - root)) < vacuumTreeSystole T / 4)
    (hy : momentumNorm (rgIntegerDisplacement (y - root)) < vacuumTreeSystole T / 4) :
    momentumNorm (rgIntegerDisplacement (x - y)) < vacuumTreeSystole T := by
  have heq : rgIntegerDisplacement (x - y) =
      rgIntegerDisplacement (x - root) + -rgIntegerDisplacement (y - root) := by
    simp only [rgIntegerDisplacement_sub']
    abel
  rw [heq]
  calc momentumNorm (rgIntegerDisplacement (x - root) + -rgIntegerDisplacement (y - root))
      ≤ momentumNorm (rgIntegerDisplacement (x - root)) +
        momentumNorm (-rgIntegerDisplacement (y - root)) := uvMomentumNorm_add_le _ _
    _ < vacuumTreeSystole T := by
      rw [uvMomentumNorm_neg]
      have := uvVacuumTreeSystole_pos T
      linarith

/-- A set in the open quarter-systole ball of the root embeds in the torus. -/
theorem uvSection_injOn_of_inBall (S : Set HexCoord)
    (h : ∀ x ∈ S, momentumNorm (rgIntegerDisplacement (x - root)) < vacuumTreeSystole T / 4) :
    Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) S := by
  intro x hx y hy hxy
  have hz : x - y ∈ rgPeriodLattice T.basis := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
    exact sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (uvPeriod_eq_zero_of_norm_lt T hz
    (uvSection_norm_sub_lt T root (h x hx) (h y hy)))

/-- A lozenge neighbour is at distance at most one. -/
theorem uvSection_lozengeNeighbor_norm_le (v : HexVertex) (i : Fin 3) :
    momentumNorm (rgIntegerDisplacement ((lozengeNeighbor v i).1 - v.1)) ≤ 1 := by
  rcases v with ⟨x, b⟩
  cases b <;> fin_cases i <;>
    simp [lozengeNeighbor, honeycombNeighborCoord, honeycombWhiteNeighborCoord, whiteVertex,
      blackVertex, rgIntegerDisplacement, momentumNorm]

/-- A pattern with support in the ball of radius a quarter of the systole minus one has its
neighbour chart in the quarter-systole ball. -/
theorem uvSection_chart_inBall_of_support {A : RGPlanarPattern}
    (h : ∀ x ∈ rgPlanarPatternSupportFinset A,
      momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4 - 1) :
    ∀ x ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset A),
      momentumNorm (rgIntegerDisplacement (x - root)) < vacuumTreeSystole T / 4 := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp hv with hv | hv
  · have := h v hv
    linarith
  · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvw
    have h1 := h w hw
    have h2 := uvSection_lozengeNeighbor_norm_le w i
    have heq : rgIntegerDisplacement ((lozengeNeighbor w i).1 - root) =
        rgIntegerDisplacement ((lozengeNeighbor w i).1 - w.1) +
          rgIntegerDisplacement (w.1 - root) := by
      simp only [rgIntegerDisplacement_sub']
      abel
    rw [heq]
    calc _ ≤ momentumNorm (rgIntegerDisplacement ((lozengeNeighbor w i).1 - w.1)) +
          momentumNorm (rgIntegerDisplacement (w.1 - root)) := uvMomentumNorm_add_le _ _
      _ < _ := by linarith

variable {D T root}

theorem UVSectionKeep.exists {p : TorusFirstTreesPlanarInput} (h : UVSectionKeep D T root p) :
    ∃ A : RGPlanarPattern, p = .inl A ∧ rgPlanarPatternSupportFinset A ⊆ uvSectionBall T root ∧
      (rgPlanarPatternSize A : ℝ) < D.cstar * (T.scale : ℝ) := h

theorem mem_torusFirstTreesLiftChart_of_mem {S : Finset HexVertex} {v : HexVertex} (hv : v ∈ S) :
    v.1 ∈ torusFirstTreesLiftChart S :=
  Finset.mem_image.mpr ⟨v, Finset.mem_union_left _ hv, rfl⟩

/-- A kept input has its support in `uvSectionBall`. -/
theorem UVSectionKeep.support_subset {p : TorusFirstTreesPlanarInput}
    (h : UVSectionKeep D T root p) : p.support ⊆ uvSectionBall T root := by
  obtain ⟨A, rfl, hb, -⟩ := h
  exact hb

/-- A kept input has its support in the quarter-systole ball of the root. -/
theorem UVSectionKeep.support_inBall {p : TorusFirstTreesPlanarInput}
    (h : UVSectionKeep D T root p) :
    ∀ x ∈ p.support, momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4 :=
  fun x hx => by
    have := mem_uvSectionBall.mp (h.support_subset hx)
    linarith

/-- A kept input has its whole neighbour chart in the quarter-systole ball of the root. -/
theorem UVSectionKeep.chart_inBall {p : TorusFirstTreesPlanarInput} {A : RGPlanarPattern}
    (h : UVSectionKeep D T root p) (hp : p = Sum.inl A) :
    ∀ x ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset A),
      momentumNorm (rgIntegerDisplacement (x - root)) < vacuumTreeSystole T / 4 := by
  subst hp
  exact uvSection_chart_inBall_of_support T root
    (fun x hx => mem_uvSectionBall.mp (h.support_subset hx))

/-- A kept input projects injectively. -/
theorem UVSectionKeep.support_injOn {p : TorusFirstTreesPlanarInput}
    (h : UVSectionKeep D T root p) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex) := by
  have hb := h.support_inBall
  have hinj := uvSection_injOn_of_inBall T root (p.support.image Prod.fst : Set HexCoord)
    (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hb v hv)
  intro x hx y hy hxy
  exact Prod.ext (hinj (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)) (congrArg Prod.fst hxy))
    ((quotientHex_eq_iff _ _ _).mp hxy).2

/-- Hypothesis `hOwners` of the finite-section comparison for the root-based owners. -/
theorem UVSectionKeep.owners_eq {p : TorusFirstTreesPlanarInput}
    (h : UVSectionKeep D T root p) :
    ∀ v ∈ p.support, uvSectionOwners T root (↑v.1 : X[T]) = v.1 := fun v hv =>
  physicalT3_uvMatchedSiteLift_eq_of_short T root v.1 (h.support_inBall v hv)

theorem uvSectionKeep_inBall : UVSectionKeepInBall D T root (UVSectionKeep D T root) := by
  intro p hp
  obtain ⟨A, hA, -, hs⟩ := id hp
  exact ⟨A, hA, hp.support_subset, hs⟩

/-- The abstract property 2 of the kept predicate. -/
theorem uvSectionKeep_notKept_farOrOversize :
    UVSectionNotKeptFarOrOversize D T root (UVSectionKeep D T root) := by
  intro p hp
  rcases p with A | e
  · right
    by_contra hcon
    push Not at hcon
    obtain ⟨hfar, hbig⟩ := hcon
    exact hp ⟨A, rfl, fun x hx => by simpa using hfar x hx, hbig A rfl⟩
  · exact Or.inl ⟨e, rfl⟩

/-- The projection to edge orbits is injective on the edges of a pattern with embedded support.
This is the argument of the private `edgeOrbit_injective_of_support_injective` in
`TorusFirstTreesLiftComparison`. -/
theorem uvSection_edgeOrbit_injOn (P : RGPlanarPattern)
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

/-- The projection of a pattern with embedded support has the size of the pattern. -/
theorem uvSection_projectedSize_eq (A : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset A : Set HexVertex)) :
    rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T A hi) = rgPlanarPatternSize A := by
  change ((rgPlanarPatternEdges A).image (rgPlanarEdgeOrbit T)).card = _
  rw [Finset.card_image_of_injOn (uvSection_edgeOrbit_injOn (T := T) A hi),
    rgPlanarPatternEdges_card]

theorem uvSection_project_congr {P P' : TorusFirstTreesPlanarInput} (h : P = P')
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P'.support : Set HexVertex)) :
    P.project T hi = P'.project T hi' := by
  subst h
  rfl

/-- Two kept inputs with the same projection coincide: the root-centred owner section is a section
of the projection on the quarter-systole ball. -/
theorem UVSectionKeep.eq_of_project_eq {P P' : TorusFirstTreesPlanarInput}
    (hP : UVSectionKeep D T root P) (hP' : UVSectionKeep D T root P')
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P'.support : Set HexVertex))
    (h : P.project T hi = P'.project T hi') : P = P' := by
  obtain ⟨A, hPA, -, -⟩ := id hP
  obtain ⟨A', hPA', -, -⟩ := id hP'
  have hA := hP.chart_inBall hPA
  have hA' := hP'.chart_inBall hPA'
  subst hPA hPA'
  simp only [TorusFirstTreesPlanarInput.project, Sum.inl.injEq] at h
  have hproj : (rgPlanarPatternEdges A).image (rgPlanarEdgeOrbit T) =
      (rgPlanarPatternEdges A').image (rgPlanarEdgeOrbit T) := congrArg Subtype.val h
  have hinj := uvSection_injOn_of_inBall T root _ hA
  obtain ⟨d, hd, -⟩ := torusFirstStep_planarPeriodTranslate_of_liftChart T A A'
    hinj hproj
  obtain ⟨f, hf⟩ := A'.nonempty
  have hfs : f.1 ∈ rgPlanarPatternSupportFinset A' := by
    rw [← Finset.mem_coe, rgPlanarPatternSupportFinset_coe]
    exact ⟨f, hf, Or.inl rfl⟩
  have hmem : rgTranslatePlanarEdge d.val f ∈ A.1.1 := by
    rw [hd]
    exact ⟨f, hf, rfl⟩
  have hts : translateHex d.val f.1 ∈ rgPlanarPatternSupportFinset A := by
    rw [← Finset.mem_coe, rgPlanarPatternSupportFinset_coe]
    exact ⟨_, hmem, Or.inl rfl⟩
  have h1 := hA' f.1.1 (mem_torusFirstTreesLiftChart_of_mem hfs)
  have h2 := hA (translateHex d.val f.1).1 (mem_torusFirstTreesLiftChart_of_mem hts)
  have hlt := uvSection_norm_sub_lt T root h2 h1
  have hd0 : d.val = 0 := by
    apply uvPeriod_eq_zero_of_norm_lt T d.property
    simpa [translateHex] using hlt
  have hset : A.1.1 = A'.1.1 := by
    rw [hd, hd0]
    ext e
    simp [rgTranslatePlanarEdge, translateHex]
  have : A = A' := Subtype.ext (Subtype.ext hset)
  rw [this]

variable (D T root)

/-- The native endpoints that are projections of kept planar inputs of the window `patch`. -/
@[expose] noncomputable def uvSectionEndpoints (patch : Finset HexVertex) :
    Finset (UVNativeFieldEndpoint T) :=
  Finset.univ.filter fun p => ∃ P ∈ vacuumPlanarWindowInputs patch, UVSectionKeep D T root P ∧
    ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex),
      p.map id Subtype.val = P.project T hi

/-- The matching of the native owner endpoints with the kept planar inputs of the window, with the
projection and smallness properties used by the finite-section comparison. -/
theorem uvSection_exists_matchOwner (patch : Finset HexVertex) :
    ∃ matchOwner : ↥(uvSectionEndpoints D T root patch) ≃
        {p : ↥(vacuumPlanarWindowInputs patch) // UVSectionKeep D T root p.val},
      (∀ p, ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          ((matchOwner p).val.val.support : Set HexVertex),
        p.val.map id Subtype.val = (matchOwner p).val.val.project T hi) ∧
      (∀ p : ↥(uvSectionEndpoints D T root patch), ∀ A, (matchOwner p).val.val = .inl A →
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset A) : Set HexCoord) ∧
        (rgTorusPatternSize (torusFirstTreesInputPattern p.val) : ℝ) < D.cstar * (T.scale : ℝ)) := by
  let U := uvSectionEndpoints D T root patch
  have hex : ∀ p : U, ∃ P : ↥(vacuumPlanarWindowInputs patch), UVSectionKeep D T root P.val ∧
      ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.val.support : Set HexVertex),
        p.val.map id Subtype.val = P.val.project T hi := by
    intro p
    obtain ⟨P, hP, hk, hi, h⟩ := (Finset.mem_filter.mp p.property).2
    exact ⟨⟨P, hP⟩, hk, hi, h⟩
  choose g hg using hex
  let g' : U → {p : ↥(vacuumPlanarWindowInputs patch) // UVSectionKeep D T root p.val} :=
    fun p => ⟨g p, (hg p).1⟩
  have hmap : Function.Injective (fun p : UVNativeFieldEndpoint T => p.map id Subtype.val) :=
    Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  have hinj : Function.Injective g' := by
    intro p p' hpp
    have hgg : g p = g p' := congrArg (fun z => z.val) hpp
    obtain ⟨hi, h⟩ := (hg p).2
    obtain ⟨hi', h'⟩ := (hg p').2
    have := h.trans ((uvSection_project_congr (T := T) (congrArg Subtype.val hgg) hi hi').trans
      h'.symm)
    exact Subtype.ext (hmap this)
  have hsurj : Function.Surjective g' := by
    rintro ⟨⟨P, hPI⟩, hk⟩
    obtain ⟨A, rfl, -, -⟩ := id hk
    have hi := hk.support_injOn
    let p0 : UVNativeFieldEndpoint T := .inl (torusFirstTrees_projectPlanarPattern T A hi)
    have hp0 : p0 ∈ uvSectionEndpoints D T root patch :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.inl A, hPI, hk, hi, rfl⟩⟩
    refine ⟨⟨p0, hp0⟩, ?_⟩
    obtain ⟨hi', h'⟩ := (hg ⟨p0, hp0⟩).2
    have hk' := (hg ⟨p0, hp0⟩).1
    have h0 : (g ⟨p0, hp0⟩).val.project T hi' =
        TorusFirstTreesPlanarInput.project T (Sum.inl A) hi :=
      h'.symm.trans rfl
    exact Subtype.ext (Subtype.ext (hk'.eq_of_project_eq hk hi' hi h0))
  refine ⟨Equiv.ofBijective g' ⟨hinj, hsurj⟩, fun p => ?_, fun p A hA => ?_⟩
  · exact (hg p).2
  · obtain ⟨hi, h⟩ := (hg p).2
    have hk' := (hg p).1
    obtain ⟨A', hA', -, hsize⟩ := id hk'
    have hgA : (g p).val = Sum.inl A := hA
    have hAA : A' = A := Sum.inl_injective (hA'.symm.trans hgA)
    subst hAA
    have hball := hk'.chart_inBall hA'
    refine ⟨uvSection_injOn_of_inBall T root _ hball, ?_⟩
    have key : ∀ (P : TorusFirstTreesPlanarInput) (hPe : P = Sum.inl A')
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex)),
        p.val.map id Subtype.val = TorusFirstTreesPlanarInput.project T P hi →
        (rgTorusPatternSize (torusFirstTreesInputPattern p.val) : ℝ) <
          D.cstar * (T.scale : ℝ) := by
      intro P hPe hi h
      subst hPe
      have hi' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset A' : Set HexVertex) := hi
      change p.val.map id Subtype.val =
        Sum.inl (torusFirstTrees_projectPlanarPattern T A' hi') at h
      rcases hpv : p.val with Q | e
      · rw [hpv] at h
        simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at h
        subst h
        change (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T A' hi') : ℝ) < _
        rw [uvSection_projectedSize_eq]
        exact hsize
      · rw [hpv] at h
        exact absurd h (by simp only [Sum.map_inr]; exact Sum.inr_ne_inl)
    exact key _ hA' hi h

end Ball

end TiltedIsing.Impl.RG.Packet3
