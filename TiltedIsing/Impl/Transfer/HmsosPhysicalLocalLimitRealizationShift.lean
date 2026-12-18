-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationRigidity
public import TiltedIsing.Impl.Lozenge.GeometryActivityShiftPreimages
public import TiltedIsing.Impl.Lozenge.GeometryFootprintShiftPattern
public import TiltedIsing.Impl.Sos.PlanarHistoryTranslation

/-! # Simultaneous common-lift transport of complete planar families

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. One integer shifts the entire
family; full support sets, changed cubes, and all list observations are
retained. The shift is auxiliary realization data, never a new source
hypothesis of the physical-limit theorem.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Membership in a shifted complete changed-cube set. -/
theorem hmsosPlanarMarkShift_changed_mem (k : ℤ) (d : HmsosPlanarDefectMark) (c : Cube) :
    c ∈ (hmsosPlanarMarkShift k d).2 ↔ c + (k, k, k) ∈ d.2 := by
  simp only [hmsosPlanarMarkShift, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa only [sub_add_cancel] using ha
  · intro hc
    exact ⟨c + (k, k, k), hc, add_sub_cancel_right _ _⟩

/-- The whole isolated marked spin is transported by the same shift
as the reference and its full changed-cube set. -/
theorem hmsosPlanarMarkedSpin_shift (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k))) (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) =
      diagonalShiftSpin k (hmsosPlanarMarkedSpin φ d) := by
  funext c
  simp only [hmsosPlanarMarkedSpin, hmsosPlanarMarkShift_changed_mem, hshift, diagonalShiftSpin]

/-- A simultaneous shift transports the actual admissible isolated mark,
including both physical monotonicities and its Tetris reference. -/
theorem hmsosPlanarMarkAdmissible_shift (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k))) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) :
    HmsosPlanarMarkAdmissible τ (hmsosPlanarMarkShift k d) := by
  have hsupport : ((hmsosPlanarMarkShift k d).1 : Set Square) =
      (fun x => x + (k, k)) ⁻¹' (d.1 : Set Square) := by
    ext x
    exact mem_diagonalShiftSupport k d.1 x
  have hconn : SqStarConnected ((hmsosPlanarMarkShift k d).1 : Set Square) := by
    rw [hsupport]
    exact planarHistory_connected_shift (k, k) (d.1 : Set Square) hd.2.1
  have hspin := hmsosPlanarMarkedSpin_shift φ τ k hshift d
  have hNB : PlaneNoBubble (diagonalShiftSpin k (hmsosPlanarMarkedSpin φ d)) :=
    diagonalShiftSpin_noBubble k _ ⟨hd.2.2.2.1.1, hd.2.2.2.1.2.1, hd.2.2.2.1.2.2.1⟩
  refine ⟨Finset.image_nonempty.mpr hd.1, hconn, ?_, ?_, ?_, ?_⟩
  · simp only [hmsosPlanarMarkShift, Finset.image_image]
    change d.2.image (fun c : Cube => squareOfCube c - (k, k)) =
      d.1.image (fun x => x - (k, k))
    calc
      _ = (d.2.image squareOfCube).image (fun x => x - (k, k)) := by
        rw [Finset.image_image]
        rfl
      _ = _ := by rw [hd.2.2.1]
  · rw [hspin]
    exact (admissibleOneStep_iff_planeNoBubble _).mpr
      ⟨hNB, quotientPlaneNoBubble_surfaceConnected _ hNB⟩
  · rw [hspin]
    have hstep (c : Cube) (i : Fin 3) :
        stepCube c i + (k, k, k) = stepCube (c + (k, k, k)) i := by
      fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord] <;> ring
    exact ⟨fun c => by simpa only [diagonalShiftSpin, hstep] using hd.2.2.2.2.1.1 (c + (k, k, k)),
      fun c => by simpa only [diagonalShiftSpin, hstep] using hd.2.2.2.2.1.2 (c + (k, k, k))⟩
  · rw [hspin]
    funext c
    have ht := tetris_translate 2 (hmsosPlanarMarkedSpin φ d)
      (fun c => hd.2.2.2.1.1 (c.1, c.2.1)) (k, k, k) c
    rw [hd.2.2.2.2.2] at ht
    exact ht.trans (hshift c).symm

/-- The complete footprint is invariant under one common diagonal lift. -/
theorem hmsosPlanarMarkShift_footprint (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k))) (d : HmsosPlanarDefectMark) :
    footprintStackPattern τ.spin (hmsosPlanarMarkShift k d).1 =
      footprintStackPattern φ.spin d.1 := by
  apply footprintStackPattern_eq_of_shifted_columns φ.spin τ.spin k d.1
  intro x hx
  have hcol : column τ.spin x = fun z => column φ.spin (x + (k, k)) (z + k) := by
    funext z
    exact hshift (x.1, x.2, z)
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  change charge (column τ.spin x) = charge (column φ.spin (x + (k, k))) - k
  rw [hcol]
  have h := charge_shift (column φ.spin (x + (k, k))) (φ.ends 2 _) (-k)
  simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg] using h

/-- Simultaneously shift a possibly infinite compatible family. -/
def hmsosPlanarConfigurationShift (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k)))
    (σ : HmsosPlanarDefectConfiguration φ) : HmsosPlanarDefectConfiguration τ where
  present := hmsosPlanarMarkShift k '' σ.present
  admissible := by
    rintro _ ⟨d, hd, rfl⟩
    exact hmsosPlanarMarkAdmissible_shift φ τ k hshift d (σ.admissible d hd)
  separated := by
    rintro _ ⟨d, hd, rfl⟩ _ ⟨e, he, rfl⟩ hne hbad
    apply σ.separated d hd e he (fun h => hne (congrArg (hmsosPlanarMarkShift k) h))
    obtain ⟨x, hx, y, hy, hxy⟩ := hbad
    refine ⟨x + (k, k), (mem_diagonalShiftSupport k d.1 x).mp hx,
      y + (k, k), (mem_diagonalShiftSupport k e.1 y).mp hy, ?_⟩
    rcases hxy with heq | hadj
    · exact Or.inl (congrArg (fun x => x + (k, k)) heq)
    · refine Or.inr ⟨fun heq => hadj.1 (add_right_cancel heq), ?_⟩
      simpa only [Prod.add_def, add_sub_add_right_eq_sub] using hadj.2

/-- Every observed whole list is shifted by one integer, including its
relative mark offsets and every changed cube. -/
theorem hmsosPlanarConfigurationShift_list (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k)))
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    hmsosPlanarDefectList τ (hmsosPlanarConfigurationShift φ τ k hshift σ) A =
      hmsosPlanarListShift k (hmsosPlanarDefectList φ σ A) := by
  ext d
  simp only [mem_hmsosPlanarDefectList, hmsosPlanarConfigurationShift,
    hmsosPlanarListShift, Finset.mem_image, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, v, hv, t, ht, hvT⟩
    rw [hmsosPlanarMarkShift_footprint φ τ k hshift e] at ht
    exact ⟨e, ⟨he, v, hv, t, ht, hvT⟩, rfl⟩
  · rintro ⟨e, ⟨he, v, hv, t, ht, hvT⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, v, hv, t, ?_, hvT⟩
    rw [hmsosPlanarMarkShift_footprint φ τ k hshift e]
    exact ht

/-- Transport preserves every common-list observation on the entire
window system, with no per-window realization choices. -/
theorem hmsosPlanarConfigurationShift_observation (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k)))
    (σ : HmsosPlanarDefectConfiguration φ) :
    ∀ A, hmsosCommonPlanarObservation τ (hmsosPlanarConfigurationShift φ τ k hshift σ) A =
      hmsosCommonPlanarObservation φ σ A := by
  intro A
  unfold hmsosCommonPlanarObservation hmsosPlanarMarkedObservation
  rw [hmsosPlanarConfigurationShift_list]
  exact congrArg Sum.inl (hmsosPlanarCommonList_shift k _)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These declarations are geometric or law-transport construction helpers
for the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. They do not
register `#apply-reconstruction`, the physical-local-limit parent, or
the physical-GFF transfer parent.

* Reference, matching and family parameters range over their whole
  displayed carriers. The families retain full finite supports and
  changed-cube sets, including every sorting height.
* Every displayed finite window, coordinate, integer shift and period is
  universally quantified in the order printed in its header. A fixed
  patch embedding threshold is chosen after that patch and before all
  sufficiently large periods. This is not a uniform defect-size cutoff.
* `hshift` and `ht` express actual common-lift or tiling identities.
  Their use on canonical realizations is discharged by the proved
  rigidity and raw-matching identities. They are helper comparison
  conditions, not new premises of a source parent theorem.
* `hmono` is the actual fiber's retained physical monotonicity;
  `hsheet` is the exact faithful observation-sheet predicate.
  `hinj`, `hcover`, `href`, `hq`, `hdots`, and `hcolumns`, when present,
  are the explicitly displayed geometric or finite certificate
  conditions. The stronger embedded-window theorem discharges query
  sheet membership from canonical quotient injectivity.
* `hvalid` and `hmarg`, when present, are the support conclusion of the
  exact joint statement and the proved reference-marginal equality. No
  auxiliary stationary physical coupling is assumed.
* `hw` is precisely the actual admissible winding regime. Its positive
  first limiting slope gives divergence of the first winding; the
  second winding is unrestricted in the fixed-window injection bound.
* Each final proposition below is the exact proved conclusion: whole
  law equality, simultaneous family/observation transport, clopen cover,
  actual embedded list/spin/height agreement, or eventual canonical
  quotient injectivity, as indicated by its docstring.

### `hmsosPlanarMarkShift_changed_mem`

```lean
theorem hmsosPlanarMarkShift_changed_mem (k : ℤ) (d : HmsosPlanarDefectMark) (c : Cube) :
    c ∈ (hmsosPlanarMarkShift k d).2 ↔ c + (k, k, k) ∈ d.2
```

### `hmsosPlanarMarkedSpin_shift`

```lean
theorem hmsosPlanarMarkedSpin_shift (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k))) (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkedSpin τ (hmsosPlanarMarkShift k d) =
      diagonalShiftSpin k (hmsosPlanarMarkedSpin φ d)
```

### `hmsosPlanarMarkAdmissible_shift`

```lean
theorem hmsosPlanarMarkAdmissible_shift (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k))) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) :
    HmsosPlanarMarkAdmissible τ (hmsosPlanarMarkShift k d)
```

### `hmsosPlanarMarkShift_footprint`

```lean
theorem hmsosPlanarMarkShift_footprint (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k))) (d : HmsosPlanarDefectMark) :
    footprintStackPattern τ.spin (hmsosPlanarMarkShift k d).1 =
      footprintStackPattern φ.spin d.1
```

### `hmsosPlanarConfigurationShift_list`

```lean
theorem hmsosPlanarConfigurationShift_list (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k)))
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    hmsosPlanarDefectList τ (hmsosPlanarConfigurationShift φ τ k hshift σ) A =
      hmsosPlanarListShift k (hmsosPlanarDefectList φ σ A)
```

### `hmsosPlanarConfigurationShift_observation`

```lean
theorem hmsosPlanarConfigurationShift_observation (φ τ : PlanarFootprintReference) (k : ℤ)
    (hshift : ∀ c, τ.spin c = φ.spin (c + (k, k, k)))
    (σ : HmsosPlanarDefectConfiguration φ) :
    ∀ A, hmsosCommonPlanarObservation τ (hmsosPlanarConfigurationShift φ τ k hshift σ) A =
      hmsosCommonPlanarObservation φ σ A
```
-/
