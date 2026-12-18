-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDiagonalAction
public import TiltedIsing.Impl.Lozenge.GeometryLatticePreimages
public import TiltedIsing.Impl.Lozenge.GeometryLatticeFootprintPattern

/-! # Physical translation of the complete compatible planar family

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]. The whole family is translated before its common
lift is removed; no defect is translated independently.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Translate every support and every changed cube together. -/
def hmsosPlanarMarkLatticeShift (v : Cube) (d : HmsosPlanarDefectMark) : HmsosPlanarDefectMark :=
  (latticeShiftSupport v d.1,d.2.image (fun c => c-v))

theorem hmsosPlanarMarkLatticeShift_changed_mem (v : Cube) (d : HmsosPlanarDefectMark) (c : Cube) :
    c ∈ (hmsosPlanarMarkLatticeShift v d).2 ↔ c+v ∈ d.2 := by
  simp only [hmsosPlanarMarkLatticeShift,Finset.mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa using ha
  · intro hc
    exact ⟨_,hc,add_sub_cancel_right _ _⟩

/-- Marked spins commute with the actual physical translation. -/
theorem hmsosPlanarMarkedSpin_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkedSpin (latticeShiftReference v φ) (hmsosPlanarMarkLatticeShift v d) =
      latticeShiftSpin v (hmsosPlanarMarkedSpin φ d) := by
  funext c
  simp only [hmsosPlanarMarkedSpin,hmsosPlanarMarkLatticeShift_changed_mem,
    latticeShiftReference,latticeShiftSpin]

/-- Translation preserves the entire admissible mark, sorting identity,
ends and both physical monotonicities. -/
theorem hmsosPlanarMarkAdmissible_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (d : HmsosPlanarDefectMark) (hd : HmsosPlanarMarkAdmissible φ d) :
    HmsosPlanarMarkAdmissible (latticeShiftReference v φ) (hmsosPlanarMarkLatticeShift v d) := by
  have hsupport : ((latticeShiftSupport v d.1 : Finset Square) : Set Square) =
      (fun x => x+(v.1,v.2.1)) ⁻¹' (d.1 : Set Square) := by
    ext x
    exact mem_latticeShiftSupport v d.1 x
  have hNB := latticeShiftSpin_noBubble v (hmsosPlanarMarkedSpin φ d)
    ⟨hd.2.2.2.1.1,hd.2.2.2.1.2.1,hd.2.2.2.1.2.2.1⟩
  refine ⟨Finset.image_nonempty.mpr hd.1,?_,?_,?_,?_,?_⟩
  · rw [show ((hmsosPlanarMarkLatticeShift v d).1 : Set Square) =
      (fun x => x+(v.1,v.2.1)) ⁻¹' (d.1 : Set Square) from hsupport]
    exact planarHistory_connected_shift _ _ hd.2.1
  · simp only [hmsosPlanarMarkLatticeShift,latticeShiftSupport,Finset.image_image]
    change d.2.image (fun c => squareOfCube c-(v.1,v.2.1)) =
      d.1.image (fun x => x-(v.1,v.2.1))
    rw [← hd.2.2.1,Finset.image_image]
    rfl
  · rw [hmsosPlanarMarkedSpin_latticeShift]
    exact (admissibleOneStep_iff_planeNoBubble _).mpr
      ⟨hNB,quotientPlaneNoBubble_surfaceConnected _ hNB⟩
  · rw [hmsosPlanarMarkedSpin_latticeShift]
    have hstep (c : Cube) (i : Fin 3) : stepCube c i+v = stepCube (c+v) i := by
      fin_cases i <;> ext <;> simp [stepCube,setCubeCoord,cubeCoord] <;> ring
    exact ⟨fun c => by simpa only [latticeShiftSpin,hstep] using hd.2.2.2.2.1.1 (c+v),
      fun c => by simpa only [latticeShiftSpin,hstep] using hd.2.2.2.2.1.2 (c+v)⟩
  · rw [hmsosPlanarMarkedSpin_latticeShift]
    funext c
    exact (tetris_translate 2 (hmsosPlanarMarkedSpin φ d)
      (fun c => hd.2.2.2.1.1 (c.1,c.2.1)) v c).trans
        (congrFun hd.2.2.2.2.2 (c+v))

/-- Translate a possibly infinite compatible family by one physical vector. -/
def hmsosPlanarFamilyLatticeShift (v : Cube) (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) :
    HmsosPlanarDefectConfiguration (latticeShiftReference v φ) where
  present := hmsosPlanarMarkLatticeShift v '' σ.present
  admissible := by
    rintro _ ⟨d,hd,rfl⟩
    exact hmsosPlanarMarkAdmissible_latticeShift v φ d (σ.admissible d hd)
  separated := by
    rintro _ ⟨d,hd,rfl⟩ _ ⟨e,he,rfl⟩ hne hbad
    apply σ.separated d hd e he (fun h => hne (congrArg (hmsosPlanarMarkLatticeShift v) h))
    obtain ⟨x,hx,y,hy,hxy⟩ := hbad
    refine ⟨x+(v.1,v.2.1),(mem_latticeShiftSupport v d.1 x).mp hx,
      y+(v.1,v.2.1),(mem_latticeShiftSupport v e.1 y).mp hy,?_⟩
    rcases hxy with h | h
    · exact Or.inl (congrArg (fun x => x+(v.1,v.2.1)) h)
    · refine Or.inr ⟨fun h' => h.1 (add_right_cancel h'),?_⟩
      simpa only [Prod.add_def,add_sub_add_right_eq_sub] using h.2

/-- Gluing and translating the whole family commute at every cube. -/
theorem hmsosPlanarDecodedSpin_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) :
    hmsosPlanarDecodedSpin (latticeShiftReference v φ) (hmsosPlanarFamilyLatticeShift v φ σ) =
      latticeShiftSpin v (hmsosPlanarDecodedSpin φ σ) := by
  funext c
  have hh : (∃ d ∈ (hmsosPlanarFamilyLatticeShift v φ σ).present, c ∈ d.2) ↔
      ∃ d ∈ σ.present,c+v ∈ d.2 := by
    constructor
    · rintro ⟨_,⟨d,hd,rfl⟩,hc⟩
      exact ⟨d,hd,(hmsosPlanarMarkLatticeShift_changed_mem v d c).mp hc⟩
    · rintro ⟨d,hd,hc⟩
      exact ⟨_,⟨d,hd,rfl⟩,(hmsosPlanarMarkLatticeShift_changed_mem v d c).mpr hc⟩
  simp only [hmsosPlanarDecodedSpin,hh,latticeShiftReference,latticeShiftSpin]

/-- Every complete observed list transforms with its reference triangles. -/
theorem hmsosPlanarFamilyLatticeShift_list (v : Cube) (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    hmsosPlanarDefectList (latticeShiftReference v φ) (hmsosPlanarFamilyLatticeShift v φ σ) A =
      (hmsosPlanarDefectList φ σ (A.image (translateHex (diagProj v)))).image
        (hmsosPlanarMarkLatticeShift v) := by
  ext d
  simp only [mem_hmsosPlanarDefectList,Finset.mem_image]
  constructor
  · rintro ⟨⟨e,he,rfl⟩,a,ha,t,ht,hat⟩
    have hp := footprintStackPattern_latticeShift v φ e.1
    change t ∈ footprintStackPattern (latticeShiftReference v φ).spin (latticeShiftSupport v e.1) at ht
    rw [hp] at ht
    simp only [translatedPattern,Equiv.finsetCongr_apply,Finset.map_eq_image] at ht
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨e,⟨he,translateHex (diagProj v) a,⟨a,ha,rfl⟩,s,hs,?_⟩,rfl⟩
    rcases hat with h | h
    · left
      rw [h]
      simp [edgeTranslationEquiv,translatedEdge,translateHex,Prod.add_def]
    · right
      rw [h]
      simp [edgeTranslationEquiv,translatedEdge,translateHex,Prod.add_def]
  · rintro ⟨e,⟨he,a,⟨b,hb,rfl⟩,t,ht,hat⟩,rfl⟩
    refine ⟨⟨e,he,rfl⟩,b,hb,translatedEdge (-diagProj v) t,?_,?_⟩
    · change translatedEdge (-diagProj v) t ∈ footprintStackPattern
        (latticeShiftReference v φ).spin (latticeShiftSupport v e.1)
      rw [footprintStackPattern_latticeShift]
      simp only [translatedPattern,Equiv.finsetCongr_apply,Finset.map_eq_image]
      exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
    · rcases hat with h | h
      · left
        have hh := congrArg (translateHex (-diagProj v)) h
        simpa [translatedEdge,translateHex,Prod.add_def] using hh
      · right
        have hh := congrArg (translateHex (-diagProj v)) h
        simpa [translatedEdge,translateHex,Prod.add_def] using hh

/-- A physical lattice shift is a spatial shift followed by one common lift. -/
theorem hmsosPlanarMarkLatticeShift_decompose (v : Cube) (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkLatticeShift v d =
      hmsosPlanarMarkShift v.2.2 (hmsosPlanarMarkSpatialShift (diagProj v) d) := by
  apply Prod.ext
  · simp only [hmsosPlanarMarkLatticeShift,latticeShiftSupport,hmsosPlanarMarkShift,
      hmsosPlanarMarkSpatialShift,Finset.image_image]
    congr 1
    funext x
    ext <;> simp [diagProj,Prod.sub_def] <;> ring
  · simp only [hmsosPlanarMarkLatticeShift,hmsosPlanarMarkShift,
      hmsosPlanarMarkSpatialShift,Finset.image_image]
    congr 1
    funext c
    ext <;> simp [diagProj,Prod.sub_def] <;> ring

/-- Complete common observations commute with physical translations. -/
theorem hmsosPlanarFamilyLatticeShift_observation (v : Cube) (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    hmsosCommonPlanarObservation (latticeShiftReference v φ) (hmsosPlanarFamilyLatticeShift v φ σ) A =
      hmsosCommonMarkedSpatialShift (diagProj v)
        (hmsosCommonPlanarObservation φ σ (A.image (translateHex (diagProj v)))) := by
  apply congrArg Sum.inl
  change Quotient.mk _ _ = Quotient.mk _ _
  rw [hmsosPlanarFamilyLatticeShift_list]
  apply Quotient.sound
  refine ⟨-v.2.2,?_⟩
  simp only [hmsosPlanarListShift,Finset.image_image]
  apply Finset.image_congr
  intro d hd
  simp only [Function.comp_apply,hmsosPlanarMarkLatticeShift_decompose,
    hmsosPlanarMarkShift_add,add_neg_cancel,hmsosPlanarMarkShift_zero]

/-- The full observation system over one fixed reference determines the
entire glued physical spin. -/
theorem hmsosPlanarDecodedSpin_eq_of_observations (φ : PlanarFootprintReference)
    (σ τ : HmsosPlanarDefectConfiguration φ)
    (h : ∀ A, hmsosCommonPlanarObservation φ σ A = hmsosCommonPlanarObservation φ τ A) :
    hmsosPlanarDecodedSpin φ σ = hmsosPlanarDecodedSpin φ τ := by
  funext c
  let A := hmsosSpinWindowTriangles φ {c}
  have hq := Sum.inl.inj (h A)
  have hF : hmsosPlanarDefectList φ σ A = hmsosPlanarDefectList φ τ A := by
    apply hmsosCommonList_eq_of_admissible φ _ _
      (fun d hd => σ.admissible d ((mem_hmsosPlanarDefectList φ σ A d).mp hd).1)
      (fun d hd => τ.admissible d ((mem_hmsosPlanarDefectList φ τ A d).mp hd).1) hq
  rw [hmsosPlanarDecodedSpin_finite_window φ σ {c} c (Finset.mem_singleton_self c),
    hmsosPlanarDecodedSpin_finite_window φ τ {c} c (Finset.mem_singleton_self c),hF]

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosPlanarMarkLatticeShift_changed_mem`

```lean
theorem hmsosPlanarMarkLatticeShift_changed_mem (v: Cube) (d: HmsosPlanarDefectMark) (c: Cube):
 c ∈ (hmsosPlanarMarkLatticeShift v d).2 ↔ c+v ∈ d.2
```

### `hmsosPlanarMarkedSpin_latticeShift`

```lean
theorem hmsosPlanarMarkedSpin_latticeShift (v: Cube) (φ : PlanarFootprintReference)
 (d: HmsosPlanarDefectMark):
 hmsosPlanarMarkedSpin (latticeShiftReference v φ) (hmsosPlanarMarkLatticeShift v d) =
 latticeShiftSpin v (hmsosPlanarMarkedSpin φ d)
```

### `hmsosPlanarMarkAdmissible_latticeShift`

```lean
theorem hmsosPlanarMarkAdmissible_latticeShift (v: Cube) (φ : PlanarFootprintReference)
 (d: HmsosPlanarDefectMark) (hd: HmsosPlanarMarkAdmissible φ d):
 HmsosPlanarMarkAdmissible (latticeShiftReference v φ) (hmsosPlanarMarkLatticeShift v d)
```

### `hmsosPlanarDecodedSpin_latticeShift`

```lean
theorem hmsosPlanarDecodedSpin_latticeShift (v: Cube) (φ : PlanarFootprintReference)
 (σ : HmsosPlanarDefectConfiguration φ):
 hmsosPlanarDecodedSpin (latticeShiftReference v φ) (hmsosPlanarFamilyLatticeShift v φ σ) =
 latticeShiftSpin v (hmsosPlanarDecodedSpin φ σ)
```

### `hmsosPlanarFamilyLatticeShift_list`

```lean
theorem hmsosPlanarFamilyLatticeShift_list (v: Cube) (φ : PlanarFootprintReference)
 (σ : HmsosPlanarDefectConfiguration φ) (A: Finset HexVertex):
 hmsosPlanarDefectList (latticeShiftReference v φ) (hmsosPlanarFamilyLatticeShift v φ σ) A =
 (hmsosPlanarDefectList φ σ (A.image (translateHex (diagProj v)))).image
 (hmsosPlanarMarkLatticeShift v)
```

### `hmsosPlanarMarkLatticeShift_decompose`

```lean
theorem hmsosPlanarMarkLatticeShift_decompose (v: Cube) (d: HmsosPlanarDefectMark):
 hmsosPlanarMarkLatticeShift v d =
 hmsosPlanarMarkShift v.2.2 (hmsosPlanarMarkSpatialShift (diagProj v) d)
```

### `hmsosPlanarFamilyLatticeShift_observation`

```lean
theorem hmsosPlanarFamilyLatticeShift_observation (v: Cube) (φ : PlanarFootprintReference)
 (σ : HmsosPlanarDefectConfiguration φ) (A: Finset HexVertex):
 hmsosCommonPlanarObservation (latticeShiftReference v φ) (hmsosPlanarFamilyLatticeShift v φ σ) A =
 hmsosCommonMarkedSpatialShift (diagProj v)
 (hmsosCommonPlanarObservation φ σ (A.image (translateHex (diagProj v))))
```

### `hmsosPlanarDecodedSpin_eq_of_observations`

```lean
theorem hmsosPlanarDecodedSpin_eq_of_observations (φ : PlanarFootprintReference)
 (σ τ : HmsosPlanarDefectConfiguration φ)
 (h: ∀ A, hmsosCommonPlanarObservation φ σ A = hmsosCommonPlanarObservation φ τ A):
 hmsosPlanarDecodedSpin φ σ = hmsosPlanarDecodedSpin φ τ
```

-/
