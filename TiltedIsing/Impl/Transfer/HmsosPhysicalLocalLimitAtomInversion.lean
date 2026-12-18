-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEveryAtom

/-! # Inverting observations on every common-root atom

§6.2.3 [`sec:hmsos-rooting`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Equality of raw reference edges
fixes the rooted reference, and faithful full lists then fix the physical state.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The physical-coordinate planar reference before cyclic sorting. -/
def hmsosPhysicalPlanarReference {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : PlanarFootprintReference :=
  ⟨φ.spin,φ.monotone,φ.ends⟩

/-- The horizontal origin face fixes the one common integer lift. -/
theorem hmsosRootedReference_eq_of_tiling (φ τ : PlanarFootprintReference)
    (ht : φ.tiling = τ.tiling) (hφ0 : φ.spin (0,0,0) = false)
    (hφm : φ.spin (0,0,-1) = true) (hτ0 : τ.spin (0,0,0) = false)
    (hτm : τ.spin (0,0,-1) = true) : φ.spin = τ.spin := by
  obtain ⟨k,hk⟩ := hmsosPlanarReference_commonLiftShift φ τ ht
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hn | hz | hp
    · have he := hk (0,0,0)
      have hm := hmsosPlanarReference_antitone_cube φ
        (show ((0,0,0) : Cube) + (k,k,k) ≤ (0,0,-1) from
          ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩)
      rw [← he,hτ0,hφm] at hm
      exact (Bool.false_ne_true (hm rfl)).elim
    · exact hz
    · have he := hk (0,0,-1)
      have hm := hmsosPlanarReference_antitone_cube φ
        (show ((0,0,0) : Cube) ≤ (0,0,-1) + (k,k,k) from
          ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega⟩)
      rw [← he,hτm,hφ0] at hm
      exact (Bool.false_ne_true (hm rfl)).elim
  funext c
  simpa only [hk0,show (0,0,0) = (0 : Cube) from rfl,add_zero] using (hk c).symm

/-- Raw observation equality fixes the actual rooted reference structure. -/
theorem hmsosPalmSection_reference_eq_of_observation_eq {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (H K : PhysicalPalmSection n Θ₁ Θ₂)
    (h : hmsosPalmSectionDiagonalObservation observe H = hmsosPalmSectionDiagonalObservation observe K) :
    physicalHmsosReferenceOfHeight H.val = physicalHmsosReferenceOfHeight K.val := by
  rw [hmsosPalmSectionDiagonalObservation_eq,hmsosPalmSectionDiagonalObservation_eq] at h
  have he := congrArg Prod.fst h
  let φ := hmsosPhysicalPlanarReference (physicalHmsosReferenceOfHeight H.val)
  let τ := hmsosPhysicalPlanarReference (physicalHmsosReferenceOfHeight K.val)
  have ht : φ.tiling = τ.tiling := by
    ext e
    have hh := congrFun he e
    exact decide_eq_decide.mp hh
  have hr (J : PhysicalPalmSection n Θ₁ Θ₂) :
      rootingT1Config J.val.val (0,0,0) = false ∧
        rootingT1Config J.val.val (0,0,-1) = true := by
    rw [physicalPalm_reference_graph J.val]
    have hz : rootingT1Height J.val.val (0,0) = 0 := J.property
    simp [occupiedCubeConfiguration,hz]
  have hs := hmsosRootedReference_eq_of_tiling φ τ ht (hr H).1 (hr H).2 (hr K).1 (hr K).2
  have hext (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (hs : φ.spin = ψ.spin) : φ = ψ := by
    cases φ
    cases ψ
    cases hs
    rfl
  exact hext _ _ hs

/-- Faithfulness depends on the actual reference and state functions,
not on their proof fields or dependent presentations. -/
theorem hmsosCommonObservationFaithful_congr {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hφ : φ.spin = ψ.spin) (hσ : σ.val = τ.val) (A : Finset HexVertex)
    (L : HmsosCommonMarkedList) (hL : HmsosCommonObservationFaithful φ σ A L) :
    HmsosCommonObservationFaithful ψ τ A L := by
  have hext (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (hs : φ.spin = ψ.spin) : φ = ψ := by
    cases φ
    cases ψ
    cases hs
    rfl
  have he := hext φ ψ hφ
  subst ψ
  have hστ : σ = τ := Subtype.ext hσ
  subst τ
  exact hL

/-- No two complete common-root atoms with the same faithful observation
can give different physical windows. This includes every wrapping atom. -/
theorem hmsosPalmSectionDiagonalObservation_injective
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe) (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (hmsosPalmSectionDiagonalObservation (observe n Θ₁ Θ₂)) := by
  intro H K hobs
  have hr := hmsosPalmSection_reference_eq_of_observation_eq (observe n Θ₁ Θ₂) H K hobs
  have hD := congrArg Prod.snd hobs
  let φ := physicalHmsosReferenceOfHeight H.val
  have hK : rootingT1Config K.val.val = φ.spin := congrArg PeriodicFootprintReference.spin hr.symm
  let σ := (physicalHmsosReferenceFiber_toQuotient φ ⟨H.val,rfl⟩).val
  let τ := (physicalHmsosReferenceFiber_toQuotient φ ⟨K.val,hK⟩).val
  have hs : σ = τ := by
    apply hmsosCommonObservationFaithful_fiber_eq φ σ τ
      (physicalHmsosReferenceFiber_toQuotient φ ⟨H.val,rfl⟩).property
      (physicalHmsosReferenceFiber_toQuotient φ ⟨K.val,hK⟩).property
      (observe n Θ₁ Θ₂ (Quotient.mk _ H.val))
    · intro A
      exact hmsosPalmSection_observation_faithful observe ho H A
    · intro A
      have hh := hmsosPalmSection_observation_faithful observe ho K A
      have hh' := hmsosCommonObservationFaithful_congr (physicalHmsosReferenceOfHeight K.val) φ
        _ τ (congrArg PeriodicFootprintReference.spin hr.symm) rfl A _ hh
      have he : observe n Θ₁ Θ₂ (Quotient.mk _ H.val) =
          observe n Θ₁ Θ₂ (Quotient.mk _ K.val) := hD
      rw [he]
      exact hh'
  have hv := congrArg Subtype.val hs
  have hoc : occupiedCubeConfiguration H.val.val = occupiedCubeConfiguration K.val.val := by
    funext c
    have hh := congrFun hv (c.2.1,c.2.2,c.1)
    exact hh
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hh := congrArg (fun f : Cube → Bool => TiltedIsing.columnHeight f x) hoc
  simpa only [physicalHmsos_columnHeight_occupied] using hh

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

### `hmsosRootedReference_eq_of_tiling`

```lean
theorem hmsosRootedReference_eq_of_tiling (φ τ : PlanarFootprintReference)
 (ht: φ.tiling = τ.tiling) (hφ0 : φ.spin (0,0,0) = false)
 (hφm: φ.spin (0,0,-1) = true) (hτ0 : τ.spin (0,0,0) = false)
 (hτm: τ.spin (0,0,-1) = true): φ.spin = τ.spin
```

### `hmsosPalmSection_reference_eq_of_observation_eq`

```lean
theorem hmsosPalmSection_reference_eq_of_observation_eq {n Θ₁ Θ₂ : ℕ+}
 (observe: PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (H K: PhysicalPalmSection n Θ₁ Θ₂)
 (h: hmsosPalmSectionDiagonalObservation observe H = hmsosPalmSectionDiagonalObservation observe K):
 physicalHmsosReferenceOfHeight H.val = physicalHmsosReferenceOfHeight K.val
```

### `hmsosCommonObservationFaithful_congr`

```lean
theorem hmsosCommonObservationFaithful_congr {n Θ₁ Θ₂ : ℕ+}
 (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
 (hφ : φ.spin = ψ.spin) (hσ : σ.val = τ.val) (A: Finset HexVertex)
 (L: HmsosCommonMarkedList) (hL: HmsosCommonObservationFaithful φ σ A L):
 HmsosCommonObservationFaithful ψ τ A L
```

### `hmsosPalmSectionDiagonalObservation_injective`

```lean
theorem hmsosPalmSectionDiagonalObservation_injective
 (observe: ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
 (ho: HmsosCommonObservationSystemFaithful observe) (n Θ₁ Θ₂ : ℕ+):
 Function.Injective (hmsosPalmSectionDiagonalObservation (observe n Θ₁ Θ₂))
```

-/
