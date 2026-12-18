-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitObservationSheets

/-! # Recovering whole periodic data from either observation branch

§6.3.1 [`sec:hmsos-reconstruction`]. Periodizing an embedded complete mark restores its
entire periodic spin change; no wrapping data are cropped.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Periodizing and changing the common lift commute on the full cube carrier. -/
theorem hmsosPeriodicSeedSpinChange_shift (n Θ₁ Θ₂ : ℕ+) (k : ℤ) (C : Finset Cube)
    (c : Cube) :
    hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ (C.image (fun b => b - (k,k,k))) c =
      hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ C (c + (k,k,k)) := by
  apply Bool.decide_congr
  constructor
  · rintro ⟨b,hb,p,hp⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    refine ⟨a,ha,p,?_⟩
    rw [← hp]
    ext <;> simp [quotientTranslateCube] <;> ring
  · rintro ⟨b,hb,p,hp⟩
    refine ⟨b-(k,k,k), Finset.mem_image.mpr ⟨b,hb,rfl⟩,p,?_⟩
    have hh := congrArg (fun a : Cube => a - (k,k,k)) hp
    calc
      _ = quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p b - (k,k,k) := by
        ext <;> simp [quotientTranslateCube] <;> ring
      _ = c := by simpa only [hp,add_sub_cancel_right]

/-- Expand a finite planar mark by the actual physical period lattice. -/
def hmsosPeriodizePlanarMark (n Θ₁ Θ₂ : ℕ+) (d : HmsosPlanarDefectMark) :
    HmsosLocalDefectDatum n Θ₁ Θ₂ :=
  ⟨d.1.image (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)),
    hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ d.2⟩

/-- The periodized datum keeps the same one common lift action. -/
theorem hmsosPeriodizePlanarMark_shift (n Θ₁ Θ₂ : ℕ+) (k : ℤ)
    (d : HmsosPlanarDefectMark) :
    hmsosPeriodizePlanarMark n Θ₁ Θ₂ (hmsosPlanarMarkShift k d) =
      hmsosTranslateDefectDatum k (hmsosPeriodizePlanarMark n Θ₁ Θ₂ d) := by
  cases d with
  | mk D C =>
    refine congrArg₂ HmsosLocalDefectDatum.mk ?_ ?_
    · ext v
      simp only [hmsosPeriodizePlanarMark,hmsosPlanarMarkShift,hmsosTranslateDefectDatum,
        hmsosTranslateDefectSupport,Finset.mem_image]
      constructor
      · rintro ⟨x,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨QuotientAddGroup.mk y,⟨y,hy,rfl⟩, by simp⟩
      · rintro ⟨a,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨x-(k,k),⟨x,hx,rfl⟩,by simp⟩
    · funext c
      exact hmsosPeriodicSeedSpinChange_shift n Θ₁ Θ₂ k C c

/-- Periodize an entire list before removing its single common lift. -/
def hmsosPeriodizePlanarList (n Θ₁ Θ₂ : ℕ+) (L : HmsosPlanarCommonList) :
    HmsosLocalDefectList n Θ₁ Θ₂ :=
  Quotient.lift (fun F => Quotient.mk _ (F.image (hmsosPeriodizePlanarMark n Θ₁ Θ₂)))
    (by
      rintro F G ⟨k,rfl⟩
      apply Quotient.sound
      refine ⟨k,?_⟩
      simp only [hmsosTranslateDefectList,hmsosPlanarListShift,Finset.image_image]
      apply Finset.image_congr
      intro d hd
      exact (hmsosPeriodizePlanarMark_shift n Θ₁ Θ₂ k d).symm) L

/-- Isolated full changes have exactly the actual physical periods. -/
theorem hmsosIsolatedSpinChange_periodic {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (p : (periodicFootprintQuotient n Θ₁ Θ₂).periods) (c : Cube) :
    hmsosIsolatedSpinChange φ σ D (quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p c) =
      hmsosIsolatedSpinChange φ σ D c := by
  have hq : (QuotientAddGroup.mk
      (squareOfCube (quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p c)) :
        TransverseTorus n Θ₁ Θ₂) = QuotientAddGroup.mk (squareOfCube c) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have he : squareOfCube (quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p c) -
        squareOfCube c = p.val := by
      ext <;> simp [squareOfCube,quotientTranslateCube] <;> ring
    rw [he]
    exact p.property
  simp only [hmsosIsolatedSpinChange,hq,σ.property.1 p c,
    show sosSpin φ.quotientHeight.val
      (quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p c) =
        sosSpin φ.quotientHeight.val c from
      quotientGraphSpin_periodic (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight p c]
  by_cases hc : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D <;> simp [hc]

/-- A sheet covering the whole support is a finite seed for the entire
periodic change function, at every sorting height. -/
theorem hmsosPeriodizePlanarMark_actual {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square)
    (hcover : (S.filter (fun x => QuotientAddGroup.mk x ∈ D)).image
      (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D) :
    hmsosPeriodizePlanarMark n Θ₁ Θ₂ (hmsosEmbeddedPeriodicMark φ σ D S) =
      ⟨D,hmsosIsolatedSpinChange φ σ D⟩ := by
  refine congrArg₂ HmsosLocalDefectDatum.mk ?_ ?_
  · exact hcover
  · funext c
    apply Bool.eq_iff_iff.mpr
    simp only [hmsosPeriodizePlanarMark,hmsosPeriodicSeedSpinChange,decide_eq_true_eq]
    change (∃ b ∈ (hmsosEmbeddedPeriodicMark φ σ D S).2,
      ∃ p : (periodicFootprintQuotient n Θ₁ Θ₂).periods,
        quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p b = c) ↔
      hmsosIsolatedSpinChange φ σ D c = true
    constructor
    · rintro ⟨b,hb,p,rfl⟩
      rw [hmsosIsolatedSpinChange_periodic]
      exact ((hmsosEmbeddedChanges_finite φ σ D S).mem_toFinset.mp hb).2
    · intro hc
      have hcD : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D := by
        by_contra hn
        simp [hmsosIsolatedSpinChange,hn] at hc
      rw [← hcover] at hcD
      obtain ⟨x,hx,hxc⟩ := Finset.mem_image.mp hcD
      have hxs : x ∈ S := (Finset.mem_filter.mp hx).1
      let Q := periodicFootprintQuotient n Θ₁ Θ₂
      let p : Q.periods := ⟨squareOfCube c-x,
        QuotientAddGroup.eq_iff_sub_mem.mp hxc.symm⟩
      let b : Cube := (x.1,x.2,c.2.2-Q.heightOffset p)
      have hbc : quotientTranslateCube Q p b = c := by
        ext <;> simp [quotientTranslateCube,b,p,squareOfCube] <;> ring
      refine ⟨b,?_,p,hbc⟩
      apply (hmsosEmbeddedChanges_finite φ σ D S).mem_toFinset.mpr
      refine ⟨hxs,?_⟩
      have hh := hmsosIsolatedSpinChange_periodic φ σ D p b
      rw [hbc] at hh
      exact hh.symm.trans hc

/-- Periodization of a faithful embedded full list is the exact list. -/
theorem hmsosPeriodizePlanarList_actual {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) (S : Finset Square) (hS : HmsosObservationSheet φ σ A S) :
    hmsosPeriodizePlanarList n Θ₁ Θ₂
      (Quotient.mk _ (hmsosEmbeddedPeriodicList φ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) =
      hmsosDefectList φ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ := by
  change Quotient.mk _ _ = Quotient.mk _ _
  apply congrArg (Quotient.mk _)
  change ((hmsosObservedSupports φ σ _).image _).image _ =
    (hmsosObservedSupports φ σ _).image _
  rw [Finset.image_image]
  apply Finset.image_congr
  intro D hD
  have hd : (⟨D,hmsosIsolatedSpinChange φ σ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂) ∈
      hmsosDefectListRepresentative φ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ :=
    Finset.mem_image.mpr ⟨D,hD,rfl⟩
  exact hmsosPeriodizePlanarMark_actual φ σ D S (hS _ hd).1.2.2.2.1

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

### `hmsosPeriodicSeedSpinChange_shift`

```lean
theorem hmsosPeriodicSeedSpinChange_shift (n Θ₁ Θ₂ : ℕ+) (k: ℤ) (C: Finset Cube)
 (c: Cube):
 hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ (C.image (fun b => b - (k,k,k))) c =
 hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ C (c + (k,k,k))
```

### `hmsosPeriodizePlanarMark_shift`

```lean
theorem hmsosPeriodizePlanarMark_shift (n Θ₁ Θ₂ : ℕ+) (k: ℤ)
 (d: HmsosPlanarDefectMark):
 hmsosPeriodizePlanarMark n Θ₁ Θ₂ (hmsosPlanarMarkShift k d) =
 hmsosTranslateDefectDatum k (hmsosPeriodizePlanarMark n Θ₁ Θ₂ d)
```

### `hmsosIsolatedSpinChange_periodic`

```lean
theorem hmsosIsolatedSpinChange_periodic {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (D: Finset (TransverseTorus n Θ₁ Θ₂))
 (p: (periodicFootprintQuotient n Θ₁ Θ₂).periods) (c: Cube):
 hmsosIsolatedSpinChange φ σ D (quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p c) =
 hmsosIsolatedSpinChange φ σ D c
```

### `hmsosPeriodizePlanarMark_actual`

```lean
theorem hmsosPeriodizePlanarMark_actual {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)) (S: Finset Square)
 (hcover: (S.filter (fun x => QuotientAddGroup.mk x ∈ D)).image
 (fun x => (QuotientAddGroup.mk x: TransverseTorus n Θ₁ Θ₂)) = D):
 hmsosPeriodizePlanarMark n Θ₁ Θ₂ (hmsosEmbeddedPeriodicMark φ σ D S) =
 ⟨D,hmsosIsolatedSpinChange φ σ D⟩
```

### `hmsosPeriodizePlanarList_actual`

```lean
theorem hmsosPeriodizePlanarList_actual {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: Finset HexVertex) (S: Finset Square) (hS: HmsosObservationSheet φ σ A S):
 hmsosPeriodizePlanarList n Θ₁ Θ₂
 (Quotient.mk _ (hmsosEmbeddedPeriodicList φ σ
 (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) =
 hmsosDefectList φ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ
```

-/
