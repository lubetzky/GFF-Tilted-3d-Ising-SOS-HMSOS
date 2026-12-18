-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSpinDecoder

/-! # Finite marked lists determine finite spin windows

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. These are deterministic statements on the actual planar
carrier, before quotienting by common lift and before taking laws.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Decode a cube from an actual finite list of complete marks. This
formula also applies to empty lists and to cubes outside every mark. -/
def hmsosFiniteListSpin (φ : Cube → Bool) (F : Finset HmsosPlanarDefectMark)
    (c : Cube) : Bool :=
  if ∃ d ∈ F, c ∈ d.2 then !(φ c) else φ c

/-- The reference-dot triangles needed to observe a finite cube window.
Only the sorting columns of those cubes enter the observation. -/
def hmsosSpinWindowTriangles (φ : PlanarFootprintReference) (W : Finset Cube) :
    Finset HexVertex :=
  W.image (fun c => (planarFootprintDot φ.spin (squareOfCube c)).1)

/-- A column's reference dot is in the complete footprint of every mark
whose support contains that column. -/
theorem hmsosPlanarMark_referenceDot_mem (φ : PlanarFootprintReference)
    (d : HmsosPlanarDefectMark) (x : Square) (hx : x ∈ d.1) :
    planarFootprintDot φ.spin x ∈ footprintStackPattern φ.spin d.1 := by
  apply planarFootprintDot_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  simp [footprintSquareBlock, Finset.mem_Icc, Prod.le_def]

/-- Every mark changing a queried cube occurs in the actual observed
finite list at its reference-dot window. Remote marks are excluded. -/
theorem hmsosSpinWindow_mark_mem (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (W : Finset Cube)
    (c : Cube) (hc : c ∈ W) (d : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (hcd : c ∈ d.2) :
    d ∈ hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W) := by
  apply (mem_hmsosPlanarDefectList φ σ _ d).mpr
  refine ⟨hd, (planarFootprintDot φ.spin (squareOfCube c)).1,
    Finset.mem_image.mpr ⟨c, hc, rfl⟩, _, ?_, Or.inl rfl⟩
  exact hmsosPlanarMark_referenceDot_mem φ d _
    (hmsosPlanarMark_changed_support φ σ d hd c hcd)

/-- The finite list at the finite reference-dot window decodes all queried
spins simultaneously. This is an exact identity, without a height cutoff. -/
theorem hmsosPlanarDecodedSpin_finite_window (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (W : Finset Cube) :
    ∀ c ∈ W, hmsosPlanarDecodedSpin φ σ c =
      hmsosFiniteListSpin φ.spin
        (hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W)) c := by
  intro c hc
  have hequiv : (∃ d ∈ σ.present, c ∈ d.2) ↔
      ∃ d ∈ hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W), c ∈ d.2 := by
    constructor
    · rintro ⟨d, hd, hcd⟩
      exact ⟨d, hmsosSpinWindow_mark_mem φ σ W c hc d hd hcd, hcd⟩
    · rintro ⟨d, hd, hcd⟩
      exact ⟨d, ((mem_hmsosPlanarDefectList φ σ _ d).mp hd).1, hcd⟩
  unfold hmsosPlanarDecodedSpin hmsosFiniteListSpin
  rw [hequiv]
  split_ifs <;> rfl

/-- The source signed occupancy change at a cube. -/
def hmsosSignedSpinChange (φ : Cube → Bool) (c : Cube) : ℤ :=
  if φ c then -1 else 1

/-- The exact finite signed mark sum at every cube of the window.
Compatibility ensures that this sum has at most one nonzero term. -/
theorem hmsosPlanarDecodedSpin_signed_sum (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (W : Finset Cube) (c : Cube) (hc : c ∈ W) :
    (if hmsosPlanarDecodedSpin φ σ c then (1 : ℤ) else 0) -
        (if φ.spin c then 1 else 0) =
      ∑ d ∈ hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W),
        if c ∈ d.2 then hmsosSignedSpinChange φ.spin c else 0 := by
  let F := hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W)
  by_cases hex : ∃ d ∈ σ.present, c ∈ d.2
  · obtain ⟨d, hd, hcd⟩ := hex
    have hdF : d ∈ F := hmsosSpinWindow_mark_mem φ σ W c hc d hd hcd
    have hsum : (∑ e ∈ F, if c ∈ e.2 then hmsosSignedSpinChange φ.spin c else 0) =
        hmsosSignedSpinChange φ.spin c := by
      rw [Finset.sum_eq_single d]
      · simp [hcd]
      · intro e he hne
        have heσ := ((mem_hmsosPlanarDefectList φ σ _ e).mp he).1
        have hn : c ∉ e.2 := by
          intro hce
          exact hne (hmsosPlanarMark_eq_of_support_overlap φ σ e d heσ hd _
            (hmsosPlanarMark_changed_support φ σ e heσ c hce)
            (hmsosPlanarMark_changed_support φ σ d hd c hcd))
        simp [hn]
      · exact fun hn => (hn hdF).elim
    change _ = ∑ e ∈ F, _
    rw [hsum]
    have hspin : hmsosPlanarDecodedSpin φ σ c = !(φ.spin c) := by
      simp [hmsosPlanarDecodedSpin, show ∃ e ∈ σ.present, c ∈ e.2 from ⟨d, hd, hcd⟩]
    rw [hspin]
    cases hv : φ.spin c <;> simp [hmsosSignedSpinChange, hv]
  · have hsum : (∑ e ∈ F, if c ∈ e.2 then hmsosSignedSpinChange φ.spin c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      have heσ := ((mem_hmsosPlanarDefectList φ σ _ e).mp he).1
      have hn : c ∉ e.2 := fun hce => hex ⟨e, heσ, hce⟩
      simp [hn]
    change _ = ∑ e ∈ F, _
    rw [hsum]
    simp [hmsosPlanarDecodedSpin, hex]

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helper statements

These are construction helpers for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`], not the complete
physical-column decoder node. `φ` and `σ` are the actual planar reference
and complete compatible marks. `W` is any finite cube window and `c ∈ W`
is any queried cube. The window of reference-dot triangles is defined,
not assumed to exist. Every contributing mark belongs to its actual finite
local list, and the decoded spin and signed occupancy change agree with
the finite-list computation. The double finite sum retains the whole mark,
not merely its trace. These statements precede common-lift quotient
anchoring and the physical-column height identification.

Lean statements, verbatim:

```lean
theorem hmsosPlanarMark_referenceDot_mem (φ : PlanarFootprintReference)
    (d : HmsosPlanarDefectMark) (x : Square) (hx : x ∈ d.1) :
    planarFootprintDot φ.spin x ∈ footprintStackPattern φ.spin d.1
```

```lean
theorem hmsosSpinWindow_mark_mem (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (W : Finset Cube)
    (c : Cube) (hc : c ∈ W) (d : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (hcd : c ∈ d.2) :
    d ∈ hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W)
```

```lean
theorem hmsosPlanarDecodedSpin_finite_window (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (W : Finset Cube) :
    ∀ c ∈ W, hmsosPlanarDecodedSpin φ σ c =
      hmsosFiniteListSpin φ.spin
        (hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W)) c
```

```lean
theorem hmsosPlanarDecodedSpin_signed_sum (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (W : Finset Cube) (c : Cube) (hc : c ∈ W) :
    (if hmsosPlanarDecodedSpin φ σ c then (1 : ℤ) else 0) -
        (if φ.spin c then 1 else 0) =
      ∑ d ∈ hmsosPlanarDefectList φ σ (hmsosSpinWindowTriangles φ W),
        if c ∈ d.2 then hmsosSignedSpinChange φ.spin c else 0
```
-/
