-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEveryAtomDecoder
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCertifiedPeriodicAgreement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDecodedRooting

/-! # Certified patch agreement on complete common-root atoms

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. The actual normalized reference supplies the raw
matching and all reference queries, including at finite periods.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Forget periods while retaining every orientation of the same plane matching. -/
def hmsosMatchingForgetPeriods {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) :
    PlaneHoneycombMatching := by
  refine ⟨M.val,?_,M.property.2⟩
  intro v w h
  obtain ⟨hc,hb⟩ := (quotientHex_eq_iff (⊥ : AddSubgroup HexCoord) v w).mp h
  have he : v.1 = w.1 := sub_eq_zero.mp (by simpa using hc)
  exact congrArg M.val (Prod.ext he hb)

/-- Forgetting periods changes no integrated height or cube. -/
theorem hmsosMatchingForgetPeriods_surface {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : matchingSurface (hmsosMatchingForgetPeriods M) =
      matchingSurface M := rfl

/-- The common-root horizontal origin face also fixes the diagonal section charge. -/
theorem hmsosPalmSection_diagonalHeight_zero {n Θ₁ Θ₂ : ℕ+}
    (K : PhysicalPalmSection n Θ₁ Θ₂) : diagonalSurfaceHeight (rootingT1Config K.val.val) 0 = 0 := by
  let φ := hmsosPhysicalPlanarReference (physicalHmsosReferenceOfHeight K.val)
  have h0 : φ.spin (0,0,0) = false := by
    change rootingT1Config K.val.val _ = _
    rw [physicalPalm_reference_graph K.val]
    have hz : rootingT1Height K.val.val (0,0) = 0 := K.property
    simp [occupiedCubeConfiguration,hz]
  have hm : φ.spin (0,0,-1) = true := by
    change rootingT1Config K.val.val _ = _
    rw [physicalPalm_reference_graph K.val]
    have hz : rootingT1Height K.val.val (0,0) = 0 := K.property
    simp [occupiedCubeConfiguration,hz]
  have hn : φ.spin (-1,-1,-1) = true := by
    have hh := hmsosPlanarReference_antitone_cube φ
      (show ((-1,-1,-1) : Cube) ≤ (0,0,-1) from ⟨by norm_num,by norm_num,le_rfl⟩)
    exact le_antisymm le_top (hm ▸ hh)
  have hcut := diagonalSurfaceFiber_height_iff φ.spin φ.monotone
    (hmsosPlanarReference_diagonalEnds φ)
  have hz := hcut 0 0
  have hneg := hcut 0 (-1)
  change φ.spin (0,0,0) = true ↔ _ at hz
  change φ.spin (-1,-1,-1) = true ↔ _ at hneg
  have hlo := hneg.mp hn
  have hhi : ¬ 0 < diagonalSurfaceHeight φ.spin 0 := by
    intro hh
    have he := hz.mpr hh
    rw [h0] at he
    cases he
  change diagonalSurfaceHeight φ.spin 0 = 0
  omega

/-- The exact normalized reference matching of a section atom. -/
def hmsosPalmSectionMatching {n Θ₁ Θ₂ : ℕ+} (K : PhysicalPalmSection n Θ₁ Θ₂) :
    PlaneHoneycombMatching :=
  hmsosMatchingForgetPeriods (rootingT1PeriodicMatching n Θ₁ Θ₂ K.val.val
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ K.val.property))

/-- Common-root normalization is exactly the canonical Palm spin lift. -/
theorem hmsosPalmSectionMatching_reference {n Θ₁ Θ₂ : ℕ+} (K : PhysicalPalmSection n Θ₁ Θ₂) :
    rootingT1Config K.val.val =
      fun c => matchingSurface (hmsosPalmSectionMatching K) (c + (1,1,1)) := by
  have hh := rootingT1Config_eq_diagonalTranslate_matchingSurface n Θ₁ Θ₂ K.val.val
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ K.val.property)
  rw [hmsosPalmSection_diagonalHeight_zero] at hh
  rw [hh]
  funext c
  simp [physicalHmsosCubeTranslate,hmsosPalmSectionMatching,hmsosMatchingForgetPeriods_surface,
    sub_eq_add_neg]

/-- The same matching has ended fibers in all three coordinates. -/
theorem hmsosPalmSectionMatching_ends {n Θ₁ Θ₂ : ℕ+} (K : PhysicalPalmSection n Θ₁ Θ₂) :
    ∀ i : Fin 3, HasFiberEnds i (matchingSurface (hmsosPalmSectionMatching K)) := by
  have hh : matchingSurface (hmsosPalmSectionMatching K) =
      diagonalShiftSpin (-1) (rootingT1Config K.val.val) := by
    funext c
    have hs := congrFun (hmsosPalmSectionMatching_reference K) (c-(1,1,1))
    rw [sub_add_cancel] at hs
    simpa [diagonalShiftSpin,sub_eq_add_neg] using hs.symm
  rw [hh]
  intro i
  exact diagonalShiftSpin_fiberEnds (-1) i _ ((physicalHmsosReferenceOfHeight K.val).ends i)

/-- The raw edge coordinate is unchanged by this canonical normalization. -/
theorem hmsosPalmSectionMatching_observation {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (K : PhysicalPalmSection n Θ₁ Θ₂) :
    hmsosPalmSectionDiagonalObservation observe K =
      (hmsosRawMatchingObservation (hmsosPalmSectionMatching K),observe (Quotient.mk _ K.val)) := by
  rw [hmsosPalmSectionDiagonalObservation_eq]
  apply Prod.ext
  · funext e
    apply Bool.decide_congr
    rw [hmsosPalmSectionMatching_reference]
    exact Set.ext_iff.mp (sosLocalitySpinShift_surfaceImage_diagonal 1
      (matchingSurface (hmsosPalmSectionMatching K))) e
  · rfl

/-- The physical height read from the actual rotated graph is its input height. -/
theorem hmsosPhysicalHeightOfSpin_rotated (H : HexCoord → ℤ) (z : HexCoord) :
    hmsosPhysicalHeightOfSpin (axisRotatedConfig 0 (occupiedCubeConfiguration H)) z = H z := by
  change charge (fun k => decide (k < H z)) = H z
  exact charge_graphColumn _

/-- The reference and physical heights at a section atom are the same
ones used in the periodic decoder theorem. -/
theorem hmsosPalmSection_physicalWindow {n Θ₁ Θ₂ : ℕ+} (F : Finset HexCoord)
    (K : PhysicalPalmSection n Θ₁ Θ₂) :
    hmsosPhysicalPairWindow F (hmsosPalmSectionPhysicalPair K) =
      fun z => (hmsosReferencePhysicalHeight
        (hmsosPeriodicPlanarReference (physicalHmsosReferenceOfHeight K.val)) z.val,
        hmsosPhysicalHeightOfSpin
          (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K.val)
            ⟨K.val,rfl⟩).val.val z.val) := by
  funext z
  apply Prod.ext
  · change rootingT1Height K.val.val z.val =
      hmsosPhysicalHeightOfSpin (axisRotatedConfig 0 (rootingT1Config K.val.val)) z.val
    rw [physicalPalm_reference_graph K.val,hmsosPhysicalHeightOfSpin_rotated]
  · exact (hmsosPhysicalHeightOfSpin_rotated K.val.val z.val).symm

/-- Every atom extending a certified patch gives that patch's physical
window as soon as the fixed query/support window embeds. -/
theorem hmsosPalmSection_certifiedPatch_agreement
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe) {n Θ₁ Θ₂ : ℕ+}
    (F : Finset HexCoord) (p : HmsosPalmCertifiedPatch F) (K : PhysicalPalmSection n Θ₁ Θ₂)
    (hp : hmsosPalmSectionDiagonalObservation (observe n Θ₁ Θ₂) K ∈
      hmsosRawPalmMarkedPatchCylinder p.val)
    (hinj : Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (hmsosCertifiedPatchEmbeddingWindow F p : Set Square)) :
    hmsosPhysicalPairWindow F (hmsosPalmSectionPhysicalPair K) = hmsosPalmCertifiedPatchDecode F p := by
  rw [hmsosPalmSection_physicalWindow]
  apply hmsosCertifiedPatch_periodicAgreement F p (hmsosPalmSectionMatching K)
    (hmsosPalmSectionMatching_ends K) (observe n Θ₁ Θ₂ (Quotient.mk _ K.val))
    (by simpa only [hmsosPalmSectionMatching_observation] using hp)
    (physicalHmsosReferenceOfHeight K.val)
    (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K.val) ⟨K.val,rfl⟩).val
    (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K.val) ⟨K.val,rfl⟩).property
  · intro c
    exact congrFun (hmsosPalmSectionMatching_reference K) (footprintSortCube c)
  · exact hmsosPalmSection_observation_faithful observe ho K p.val.2.1
  · exact hinj

/-- The total decoder agrees on every point of a certified cell once
its embedding threshold is met, not merely almost everywhere. -/
theorem hmsosEveryAtomDecoder_patchAgreement
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe) (F : Finset HexCoord)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
    (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) (j : ℕ) :
    ∀ᶠ k in atTop, ∀ ω ∈ hmsosCertifiedCell F j,
      hmsosEveryAtomDecoder (observe (n k) (Θ₁ k) (Θ₂ k)) F ω = hmsosCertifiedValue F j := by
  cases hcode : hmsosCertifiedInput F j with
  | none =>
    apply Filter.Eventually.of_forall
    intro k ω hω
    have hh := disjointed_subset (hmsosCertifiedCylinder F) j hω
    simp [hmsosCertifiedCylinder,hcode] at hh
  | some p =>
    filter_upwards [hmsosCertifiedPatch_embedding_eventually F p n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hw] with k hk
    intro ω hω
    have hc : ω ∈ hmsosRawPalmMarkedPatchCylinder p.val := by
      have hh := disjointed_subset (hmsosCertifiedCylinder F) j hω
      simpa only [hmsosCertifiedCylinder,hcode] using hh
    unfold hmsosEveryAtomDecoder
    split_ifs with h
    · have hp := h.choose_spec ▸ hc
      simpa only [hmsosCertifiedValue,hcode] using
        hmsosPalmSection_certifiedPatch_agreement observe ho F p h.choose hp hk
    · exact hmsosCertifiedDecoder_on_cell F j ω hω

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

### `hmsosMatchingForgetPeriods_surface`

```lean
theorem hmsosMatchingForgetPeriods_surface {L: AddSubgroup HexCoord}
 (M: PeriodicHoneycombMatching L): matchingSurface (hmsosMatchingForgetPeriods M) =
 matchingSurface M := rfl

/-- The common-root horizontal origin face also fixes the diagonal section charge. -/
theorem hmsosPalmSection_diagonalHeight_zero {n Θ₁ Θ₂ : ℕ+}
 (K: PhysicalPalmSection n Θ₁ Θ₂): diagonalSurfaceHeight (rootingT1Config K.val.val) 0 = 0
```

### `hmsosPalmSection_diagonalHeight_zero`

```lean
theorem hmsosPalmSection_diagonalHeight_zero {n Θ₁ Θ₂ : ℕ+}
 (K: PhysicalPalmSection n Θ₁ Θ₂): diagonalSurfaceHeight (rootingT1Config K.val.val) 0 = 0
```

### `hmsosPalmSectionMatching_reference`

```lean
theorem hmsosPalmSectionMatching_reference {n Θ₁ Θ₂ : ℕ+} (K: PhysicalPalmSection n Θ₁ Θ₂):
 rootingT1Config K.val.val =
 fun c => matchingSurface (hmsosPalmSectionMatching K) (c + (1,1,1))
```

### `hmsosPalmSectionMatching_ends`

```lean
theorem hmsosPalmSectionMatching_ends {n Θ₁ Θ₂ : ℕ+} (K: PhysicalPalmSection n Θ₁ Θ₂):
 ∀ i: Fin 3, HasFiberEnds i (matchingSurface (hmsosPalmSectionMatching K))
```

### `hmsosPalmSectionMatching_observation`

```lean
theorem hmsosPalmSectionMatching_observation {n Θ₁ Θ₂ : ℕ+}
 (observe: PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (K: PhysicalPalmSection n Θ₁ Θ₂):
 hmsosPalmSectionDiagonalObservation observe K =
 (hmsosRawMatchingObservation (hmsosPalmSectionMatching K),observe (Quotient.mk _ K.val))
```

### `hmsosPhysicalHeightOfSpin_rotated`

```lean
theorem hmsosPhysicalHeightOfSpin_rotated (H: HexCoord → ℤ) (z: HexCoord):
 hmsosPhysicalHeightOfSpin (axisRotatedConfig 0 (occupiedCubeConfiguration H)) z = H z
```

### `hmsosPalmSection_physicalWindow`

```lean
theorem hmsosPalmSection_physicalWindow {n Θ₁ Θ₂ : ℕ+} (F: Finset HexCoord)
 (K: PhysicalPalmSection n Θ₁ Θ₂):
 hmsosPhysicalPairWindow F (hmsosPalmSectionPhysicalPair K) =
 fun z => (hmsosReferencePhysicalHeight
 (hmsosPeriodicPlanarReference (physicalHmsosReferenceOfHeight K.val)) z.val,
 hmsosPhysicalHeightOfSpin
 (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight K.val)
 ⟨K.val,rfl⟩).val.val z.val)
```

### `hmsosPalmSection_certifiedPatch_agreement`

```lean
theorem hmsosPalmSection_certifiedPatch_agreement
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (ho: HmsosCommonObservationSystemFaithful observe) {n Θ₁ Θ₂ : ℕ+}
 (F: Finset HexCoord) (p: HmsosPalmCertifiedPatch F) (K: PhysicalPalmSection n Θ₁ Θ₂)
 (hp: hmsosPalmSectionDiagonalObservation (observe n Θ₁ Θ₂) K ∈
 hmsosRawPalmMarkedPatchCylinder p.val)
 (hinj: Set.InjOn (fun x: Square => (QuotientAddGroup.mk x: TransverseTorus n Θ₁ Θ₂))
 (hmsosCertifiedPatchEmbeddingWindow F p: Set Square)):
 hmsosPhysicalPairWindow F (hmsosPalmSectionPhysicalPair K) = hmsosPalmCertifiedPatchDecode F p
```

### `hmsosEveryAtomDecoder_patchAgreement`

```lean
theorem hmsosEveryAtomDecoder_patchAgreement
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (ho: HmsosCommonObservationSystemFaithful observe) (F: Finset HexCoord)
 (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
 (hw: HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) (j: ℕ):
 ∀ᶠ k in atTop, ∀ ω ∈ hmsosCertifiedCell F j,
 hmsosEveryAtomDecoder (observe (n k) (Θ₁ k) (Θ₂ k)) F ω = hmsosCertifiedValue F j
```

-/
