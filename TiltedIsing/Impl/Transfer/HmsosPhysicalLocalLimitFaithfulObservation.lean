-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPeriodizedObservation

/-! # Total faithful finite-volume observations

§6.3.1 [`sec:hmsos-reconstruction`]. A finite transversal of the
transverse quotient supplies seeds for all periodic marked changes,
including wrapping components. The planar branch is used exactly when
the unique-sheet predicate holds.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : Finite (TransverseTorus n Θ₁ Θ₂) :=
  transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)

/-- A finite transversal of all sorting columns, retaining one lift of
each quotient column. It is used only as a seed, without any embedding
or connectedness assertion. -/
def hmsosPeriodicSeedSheet (n Θ₁ Θ₂ : ℕ+) : Finset Square := by
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  exact Finset.univ.image (fun x : TransverseTorus n Θ₁ Θ₂ => x.out)

theorem hmsosPeriodicSeedSheet_covers (n Θ₁ Θ₂ : ℕ+)
    (v : TransverseTorus n Θ₁ Θ₂) :
    ∃ x ∈ hmsosPeriodicSeedSheet n Θ₁ Θ₂,
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) = v := by
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  refine ⟨v.out, ?_, Quotient.out_eq v⟩
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

/-- A seed for every complete list, with all period labels kept. -/
def hmsosPeriodicObservationCode {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) : HmsosPeriodicListCode :=
  ⟨n, Θ₁, Θ₂, (hmsosObservedSupports φ σ
    (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))).image fun D =>
      (D, (hmsosEmbeddedPeriodicMark φ σ D (hmsosPeriodicSeedSheet n Θ₁ Θ₂)).2)⟩

/-- Decoding the finite seeds recovers the entire original marked list,
at every sorting height, including the wrapping branch. -/
theorem hmsosPeriodicObservationCode_decode {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) :
    hmsosDecodePeriodicList (hmsosPeriodicObservationCode φ σ A) =
      ⟨n, Θ₁, Θ₂, hmsosDefectList φ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ⟩ := by
  have hmark (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
      hmsosDecodePeriodicMark n Θ₁ Θ₂
        (D, (hmsosEmbeddedPeriodicMark φ σ D (hmsosPeriodicSeedSheet n Θ₁ Θ₂)).2) =
          ⟨D, hmsosIsolatedSpinChange φ σ D⟩ := by
    have hc := hmsosEmbeddedPeriodicMark_support_image φ σ D
      (hmsosPeriodicSeedSheet n Θ₁ Θ₂)
      (fun v _ => hmsosPeriodicSeedSheet_covers n Θ₁ Θ₂ v)
    have hp := hmsosPeriodizePlanarMark_actual φ σ D
      (hmsosPeriodicSeedSheet n Θ₁ Θ₂) hc
    simpa only [hmsosPeriodizePlanarMark, hmsosDecodePeriodicMark, hc] using hp
  have hl : ((hmsosObservedSupports φ σ
      (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))).image (fun D =>
        (D, (hmsosEmbeddedPeriodicMark φ σ D (hmsosPeriodicSeedSheet n Θ₁ Θ₂)).2))).image
        (hmsosDecodePeriodicMark n Θ₁ Θ₂) =
      (hmsosObservedSupports φ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))).image
          (fun D => (⟨D, hmsosIsolatedSpinChange φ σ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro D _
    exact hmark D
  exact congrArg (fun F => (⟨n, Θ₁, Θ₂, Quotient.mk _ F⟩ :
    Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂)) hl

/-- The total observation of a periodic fiber. Both alternatives store
the full source list; the branch test is the exact sheet predicate. -/
def hmsosFaithfulObservation {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) : HmsosCommonMarkedList :=
  if h : ∃ S : Finset Square, HmsosObservationSheet φ σ A S then
    .inl (Quotient.mk _ (hmsosEmbeddedPeriodicList φ σ
      (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) h.choose))
  else .inr (Quotient.mk _ (hmsosPeriodicObservationCode φ σ A))

theorem hmsosFaithfulObservation_faithful {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) :
    HmsosCommonObservationFaithful φ σ A (hmsosFaithfulObservation φ σ A) := by
  unfold hmsosFaithfulObservation
  split_ifs with h
  · exact ⟨h.choose, h.choose_spec, rfl⟩
  · exact ⟨h, hmsosPeriodicObservationCode_decode φ σ A⟩

/-- A faithful system exists simultaneously for every finite volume,
every physical orbit, and every finite triangle window. -/
def hmsosFaithfulObservationSystem (n Θ₁ Θ₂ : ℕ+)
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) : HmsosCommonDecoration :=
  fun A => hmsosFaithfulObservation (hmsosOrbitReference q) (hmsosOrbitFiberState q) A

theorem hmsosFaithfulObservationSystem_faithful :
    HmsosCommonObservationSystemFaithful hmsosFaithfulObservationSystem := by
  intro n Θ₁ Θ₂ q A
  exact hmsosFaithfulObservation_faithful _ _ A

end
end TiltedIsing.Impl.Transfer
end

/-!
## Constructions — faithful finite-volume observations

These are construction results for the observation-system clause of
`HmsosJointDiagonalLimitStatement`, not the joint-limit node itself.

```lean
theorem hmsosPeriodicSeedSheet_covers (n Θ₁ Θ₂ : ℕ+)
    (v : TransverseTorus n Θ₁ Θ₂) :
    ∃ x ∈ hmsosPeriodicSeedSheet n Θ₁ Θ₂,
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) = v
```

* Source objects: the physical periods `n Θ₁ Θ₂` and each quotient sorting column `v`.
* Conclusion: a finite set of representatives covers every column; it is
  not asserted to be an embedded sheet.

```lean
theorem hmsosPeriodicObservationCode_decode {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) :
    hmsosDecodePeriodicList (hmsosPeriodicObservationCode φ σ A) =
      ⟨n, Θ₁, Θ₂, hmsosDefectList φ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ⟩
```

* Source hypotheses: any actual periodic reference `φ`, complete fiber
  state `σ`, and finite observation window `A` (§6.3.1 [`sec:hmsos-reconstruction`]).
* Full spin changes: the seed contains all changed heights over the finite
  transversal; periodic saturation recovers the entire change function.
* Conclusion: the original three periods and exact list are recovered;
  wrapping, displacement size, and embedding are unrestricted.

```lean
theorem hmsosFaithfulObservation_faithful {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) :
    HmsosCommonObservationFaithful φ σ A (hmsosFaithfulObservation φ σ A)
```

* Quantifiers: every reference, complete fiber state, and finite window.
* Planar case: select a sheet exactly when the source-faithful unique-sheet
  predicate is inhabited, and use the full embedded observation.
* Periodic case: the absence of a sheet is recorded, and the finite seed
  decodes to the exact full list by the preceding theorem.

```lean
theorem hmsosFaithfulObservationSystem_faithful :
    HmsosCommonObservationSystemFaithful hmsosFaithfulObservationSystem
```

* Quantifiers: the predicate expands to all periods, all physical diagonal
  orbits, and all finite triangle windows.
* Actual representative: `hmsosOrbitReference q` and `hmsosOrbitFiberState q`
  are used directly; no law or observation-faithfulness premise is assumed.
* Conclusion: this discharges the existence of a faithful observation
  system. It does not assert convergence, stationarity, mixing, or that
  wrapping observations have negligible probability.
-/
