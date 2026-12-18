-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitObservationShift
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationShift
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedMonotonicity
public import TiltedIsing.Impl.Sos.SmallLocalityFootprintTranslation

/-! # Transport of embedded observation sheets

§6.3.1 [`sec:hmsos-reconstruction`]: the whole sheet and every complete mark use the same lift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- The shifted finite sheet is precisely the pullback of its original set. -/
theorem hmsosShiftSheet_coe (k : ℤ) (S : Finset Square) :
    ((S.image (fun x => x - (k,k)) : Finset Square) : Set Square) =
      (fun x => x + (k,k)) ⁻¹' (S : Set Square) := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro hx
    exact ⟨_, hx, add_sub_cancel_right _ _⟩

/-- Translating a complete lifted component preserves its embedding,
full projected support, connectivity and window incidence. -/
theorem hmsosEmbeddedSupport_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ) (A : Finset HexVertex)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E : Finset Square)
    (hE : HmsosEmbeddedSupport φ A D E) :
    HmsosEmbeddedSupport (hmsosShiftReference φ k) A (hmsosTranslateDefectSupport k D)
      (E.image (fun x => x - (k,k))) := by
  rcases hE with ⟨hne, hconn, hinj, himage, hmeet⟩
  refine ⟨Finset.image_nonempty.mpr hne, ?_, ?_, ?_, ?_⟩
  · rw [hmsosShiftSheet_coe]
    exact planarHistory_connected_shift (k,k) (E : Set Square) hconn
  · rw [hmsosShiftSheet_coe, sosLocality_nbhd2_shift]
    intro x hx y hy hxy
    have he : (QuotientAddGroup.mk (x + (k,k)) : TransverseTorus n Θ₁ Θ₂) =
        QuotientAddGroup.mk (y + (k,k)) := by
      simp only [QuotientAddGroup.mk_add, hxy]
    exact add_right_cancel (hinj hx hy he)
  · ext v
    simp only [Finset.mem_image, hmsosTranslateDefectSupport]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨QuotientAddGroup.mk y, himage ▸ Finset.mem_image.mpr ⟨y,hy,rfl⟩, ?_⟩
      rw [QuotientAddGroup.mk_sub]
    · intro hv
      obtain ⟨a, ha, rfl⟩ := hv
      rw [← himage] at ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨x-(k,k), ⟨x,hx,rfl⟩, by simp⟩
  · have hf := hmsosPlanarMarkShift_footprint (hmsosPeriodicPlanarReference φ)
      (hmsosPeriodicPlanarReference (hmsosShiftReference φ k)) k
      (fun c => congrFun (hmsosShiftReference_sortSpin φ k) c) (E, ∅)
    change footprintStackPattern (hmsosShiftReference φ k).sortSpin
      (E.image (fun x => x - (k,k))) = footprintStackPattern φ.sortSpin E at hf
    rw [hf]
    exact hmeet

/-- Shifting a sheet commutes with taking the full lift of a support. -/
theorem hmsosShiftSheet_filter {n Θ₁ Θ₂ : ℕ+} (k : ℤ) (S : Finset Square)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (S.image (fun x => x - (k,k))).filter
        (fun x => QuotientAddGroup.mk x ∈ hmsosTranslateDefectSupport k D) =
      (S.filter (fun x => QuotientAddGroup.mk x ∈ D)).image (fun x => x - (k,k)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, hmsosTranslateDefectSupport_mem]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hd⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    simpa using hd
  · rintro ⟨a, ⟨ha, hd⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, by simpa using hd⟩

/-- Translating back cancels the entire finite sheet. -/
theorem hmsosShiftSheet_cancel (k : ℤ) (S : Finset Square) :
    (S.image (fun x => x - (k,k))).image (fun x => x - (-k,-k)) = S := by
  rw [Finset.image_image]
  have hf : (fun x : Square => (x - (k,k)) - (-k,-k)) = id := by
    funext x
    ext <;> simp
  change Finset.image (fun x : Square => (x - (k,k)) - (-k,-k)) S = S
  rw [hf]
  exact Finset.image_id

/-- A common lift and its inverse give the same reference structure. -/
theorem hmsosShiftReference_cancel {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ) :
    hmsosShiftReference (hmsosShiftReference φ k) (-k) = φ := by
  have hext (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (hs : φ.spin = ψ.spin) : φ = ψ := by
    cases φ
    cases ψ
    cases hs
    rfl
  apply hext
  funext c
  change φ.spin (c + (-k,-k,-k) + (k,k,k)) = φ.spin c
  congr 1
  ext <;> simp <;> ring

/-- The reverse shift gives every embedded candidate, not only the chosen sheet. -/
theorem hmsosEmbeddedSupport_shift_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ) (A : Finset HexVertex)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E : Finset Square) :
    HmsosEmbeddedSupport (hmsosShiftReference φ k) A (hmsosTranslateDefectSupport k D)
      (E.image (fun x => x - (k,k))) ↔ HmsosEmbeddedSupport φ A D E := by
  constructor
  · intro h
    have hh := hmsosEmbeddedSupport_shift (hmsosShiftReference φ k) (-k) A _ _ h
    simpa only [hmsosShiftReference_cancel, hmsosTranslateDefectSupport_add,
      add_neg_cancel, hmsosTranslateDefectSupport_zero, hmsosShiftSheet_cancel] using hh
  · exact hmsosEmbeddedSupport_shift φ k A D E

/-- Unique sheet choices are transported bijectively by the common lift. -/
theorem hmsosObservationSheet_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) (S : Finset Square) (hS : HmsosObservationSheet φ σ A S) :
    HmsosObservationSheet (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ) A
      (S.image (fun x => x - (k,k))) := by
  intro d hd
  rw [hmsosDefectListRepresentative_shift] at hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hE, huniq⟩ := hS e he
  let E := (S.image (fun x => x - (k,k))).filter
    (fun x => QuotientAddGroup.mk x ∈ hmsosTranslateDefectSupport k e.support)
  change HmsosEmbeddedSupport (hmsosShiftReference φ k) A
      (hmsosTranslateDefectSupport k e.support) E ∧
    ∀ E', HmsosEmbeddedSupport (hmsosShiftReference φ k) A
      (hmsosTranslateDefectSupport k e.support) E' → E' = E
  dsimp only [E]
  rw [hmsosShiftSheet_filter]
  constructor
  · exact hmsosEmbeddedSupport_shift φ k A e.support _ hE
  · intro E' hE'
    change HmsosEmbeddedSupport (hmsosShiftReference φ k) A
      (hmsosTranslateDefectSupport k e.support) E' at hE'
    have hback := hmsosEmbeddedSupport_shift (hmsosShiftReference φ k) (-k) A _ E' hE'
    rw [hmsosShiftReference_cancel, hmsosTranslateDefectSupport_add,
      add_neg_cancel, hmsosTranslateDefectSupport_zero] at hback
    have hh := congrArg (fun E : Finset Square => E.image (fun x => x - (k,k)))
      (huniq _ hback)
    have hc : (E'.image (fun x => x - (-k,-k))).image (fun x => x - (k,k)) = E' := by
      simpa only [neg_neg] using hmsosShiftSheet_cancel (-k) E'
    rw [hc] at hh
    exact hh
/-- The shifted fiber shifted back is the original fiber, after identifying references. -/
theorem hmsosDiagonalShiftFiberState_cancel {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
    (hmsosShiftReference_cancel φ k ▸
      hmsosDiagonalShiftFiberState (hmsosShiftReference φ k) (-k)
        (hmsosDiagonalShiftFiberState φ k σ)) = σ := by
  apply Subtype.ext
  have hc {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (e : φ = ψ)
      (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
      (e ▸ τ).val = τ.val := by
    cases e
    rfl
  rw [hc, hmsosDiagonalShiftFiberState_val, hmsosDiagonalShiftFiberState_val]
  funext c
  change σ.val (c + (-k,-k,-k) + (k,k,k)) = σ.val c
  apply congrArg σ.val
  ext <;> simp <;> ring

/-- Existence of a unique embedded observation sheet is lift invariant. -/
theorem hmsosObservationSheet_exists_shift_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) :
    (∃ S, HmsosObservationSheet (hmsosShiftReference φ k)
      (hmsosDiagonalShiftFiberState φ k σ) A S) ↔
      ∃ S, HmsosObservationSheet φ σ A S := by
  constructor
  · rintro ⟨S, hS⟩
    have hback := hmsosObservationSheet_shift (hmsosShiftReference φ k) (-k) _ A S hS
    have htransport {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (e : φ = ψ)
        (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
        (T : Finset Square) : HmsosObservationSheet φ τ A T →
          HmsosObservationSheet ψ (e ▸ τ) A T := by
      cases e
      exact id
    have hh := htransport (hmsosShiftReference_cancel φ k) _ _ hback
    rw [hmsosDiagonalShiftFiberState_cancel] at hh
    exact ⟨_, hh⟩
  · rintro ⟨S, hS⟩
    exact ⟨_, hmsosObservationSheet_shift φ k σ A S hS⟩

/-- Every changed cube, at every height, is retained under sheet transport. -/
theorem hmsosEmbeddedPeriodicMark_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) :
    hmsosEmbeddedPeriodicMark (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ)
      (hmsosTranslateDefectSupport k D) (S.image (fun x => x - (k,k))) =
      hmsosPlanarMarkShift k (hmsosEmbeddedPeriodicMark φ σ D S) := by
  apply Prod.ext
  · exact hmsosShiftSheet_filter k S D
  · ext c
    rw [hmsosPlanarMarkShift_changed_mem]
    simp only [hmsosEmbeddedPeriodicMark, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
      hmsosIsolatedSpinChange_shift, hmsosTranslateSpinChange]
    have hs := Set.ext_iff.mp (hmsosShiftSheet_coe k S) (squareOfCube c)
    change (squareOfCube c ∈ S.image (fun x => x - (k,k))) ↔
      squareOfCube c + (k,k) ∈ S at hs
    rw [hs]
    rfl

/-- The embedded complete list shifts by one common integer. -/
theorem hmsosEmbeddedPeriodicList_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) :
    hmsosEmbeddedPeriodicList (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ)
      A (S.image (fun x => x - (k,k))) =
      hmsosPlanarListShift k (hmsosEmbeddedPeriodicList φ σ A S) := by
  change (hmsosObservedSupports _ _ A).image _ =
    hmsosPlanarListShift k ((hmsosObservedSupports φ σ A).image _)
  rw [hmsosDiagonalShiftFiberState_supports]
  simp only [hmsosPlanarListShift, Finset.image_image]
  apply Finset.image_congr
  intro D hD
  exact hmsosEmbeddedPeriodicMark_shift φ k σ D S

/-- Faithfulness itself is invariant under changing the common integer lift.
Both branches keep the entire original list. -/
theorem hmsosCommonObservationFaithful_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : Finset HexVertex) (L : HmsosCommonMarkedList)
    (hL : HmsosCommonObservationFaithful φ σ A L) :
    HmsosCommonObservationFaithful (hmsosShiftReference φ k)
      (hmsosDiagonalShiftFiberState φ k σ) A L := by
  cases L with
  | inl L =>
    obtain ⟨S, hS, hL⟩ := hL
    refine ⟨_, hmsosObservationSheet_shift φ k σ A S hS, ?_⟩
    rw [hmsosEmbeddedPeriodicList_shift, hmsosPlanarCommonList_shift]
    exact hL
  | inr L =>
    exact ⟨fun h => hL.1 ((hmsosObservationSheet_exists_shift_iff φ k σ A).mp h),
      hL.2.trans (by rw [hmsosDefectList_shift])⟩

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

### `hmsosShiftSheet_coe`

```lean
theorem hmsosShiftSheet_coe (k: ℤ) (S: Finset Square):
 ((S.image (fun x => x - (k,k)): Finset Square): Set Square) =
 (fun x => x + (k,k)) ⁻¹' (S: Set Square)
```

### `hmsosEmbeddedSupport_shift`

```lean
theorem hmsosEmbeddedSupport_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ) (A: Finset HexVertex)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)) (E: Finset Square)
 (hE: HmsosEmbeddedSupport φ A D E):
 HmsosEmbeddedSupport (hmsosShiftReference φ k) A (hmsosTranslateDefectSupport k D)
 (E.image (fun x => x - (k,k)))
```

### `hmsosShiftSheet_filter`

```lean
theorem hmsosShiftSheet_filter {n Θ₁ Θ₂ : ℕ+} (k: ℤ) (S: Finset Square)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)):
 (S.image (fun x => x - (k,k))).filter
 (fun x => QuotientAddGroup.mk x ∈ hmsosTranslateDefectSupport k D) =
 (S.filter (fun x => QuotientAddGroup.mk x ∈ D)).image (fun x => x - (k,k))
```

### `hmsosShiftSheet_cancel`

```lean
theorem hmsosShiftSheet_cancel (k: ℤ) (S: Finset Square):
 (S.image (fun x => x - (k,k))).image (fun x => x - (-k,-k)) = S
```

### `hmsosShiftReference_cancel`

```lean
theorem hmsosShiftReference_cancel {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ):
 hmsosShiftReference (hmsosShiftReference φ k) (-k) = φ
```

### `hmsosEmbeddedSupport_shift_iff`

```lean
theorem hmsosEmbeddedSupport_shift_iff {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ) (A: Finset HexVertex)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)) (E: Finset Square):
 HmsosEmbeddedSupport (hmsosShiftReference φ k) A (hmsosTranslateDefectSupport k D)
 (E.image (fun x => x - (k,k))) ↔ HmsosEmbeddedSupport φ A D E
```

### `hmsosObservationSheet_shift`

```lean
theorem hmsosObservationSheet_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: Finset HexVertex) (S: Finset Square) (hS: HmsosObservationSheet φ σ A S):
 HmsosObservationSheet (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ) A
 (S.image (fun x => x - (k,k)))
```

### `hmsosDiagonalShiftFiberState_cancel`

```lean
theorem hmsosDiagonalShiftFiberState_cancel {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight):
 (hmsosShiftReference_cancel φ k ▸
 hmsosDiagonalShiftFiberState (hmsosShiftReference φ k) (-k)
 (hmsosDiagonalShiftFiberState φ k σ)) = σ
```

### `hmsosObservationSheet_exists_shift_iff`

```lean
theorem hmsosObservationSheet_exists_shift_iff {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: Finset HexVertex):
 (∃ S, HmsosObservationSheet (hmsosShiftReference φ k)
 (hmsosDiagonalShiftFiberState φ k σ) A S) ↔
 ∃ S, HmsosObservationSheet φ σ A S
```

### `hmsosEmbeddedPeriodicMark_shift`

```lean
theorem hmsosEmbeddedPeriodicMark_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)) (S: Finset Square):
 hmsosEmbeddedPeriodicMark (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ)
 (hmsosTranslateDefectSupport k D) (S.image (fun x => x - (k,k))) =
 hmsosPlanarMarkShift k (hmsosEmbeddedPeriodicMark φ σ D S)
```

### `hmsosEmbeddedPeriodicList_shift`

```lean
theorem hmsosEmbeddedPeriodicList_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: HmsosReferenceWindow n Θ₁ Θ₂) (S: Finset Square):
 hmsosEmbeddedPeriodicList (hmsosShiftReference φ k) (hmsosDiagonalShiftFiberState φ k σ)
 A (S.image (fun x => x - (k,k))) =
 hmsosPlanarListShift k (hmsosEmbeddedPeriodicList φ σ A S)
```

### `hmsosCommonObservationFaithful_shift`

```lean
theorem hmsosCommonObservationFaithful_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k: ℤ)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (A: Finset HexVertex) (L: HmsosCommonMarkedList)
 (hL: HmsosCommonObservationFaithful φ σ A L):
 HmsosCommonObservationFaithful (hmsosShiftReference φ k)
 (hmsosDiagonalShiftFiberState φ k σ) A L
```

-/
