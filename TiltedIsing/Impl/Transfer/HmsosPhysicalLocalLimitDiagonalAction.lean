-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitReconstructionConvergence
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPeriodicAction
public import TiltedIsing.Impl.Ergodic.CorrectionField

/-! # The geometric action on complete decorated diagonal data

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Lemma 6.15 [`lem:physical-reconstruction`]. Canonical translations of the
common-list quotient replace the a.e. versions in the joint statement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Spatial translation and common lift commute on complete marks. -/
theorem hmsosPlanarMarkSpatialShift_commonShift (p : HexCoord) (k : ℤ)
    (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkSpatialShift p (hmsosPlanarMarkShift k d) =
      hmsosPlanarMarkShift k (hmsosPlanarMarkSpatialShift p d) := by
  apply Prod.ext
  · simp only [hmsosPlanarMarkSpatialShift,hmsosPlanarMarkShift,Finset.image_image]
    congr 1
    funext x
    ext <;> simp [Prod.sub_def] <;> ring
  · simp only [hmsosPlanarMarkSpatialShift,hmsosPlanarMarkShift,Finset.image_image]
    congr 1
    funext c
    ext <;> simp [Prod.sub_def] <;> ring

/-- Translate a whole planar common-list class. -/
def hmsosCommonPlanarSpatialShift (p : HexCoord) (L : HmsosPlanarCommonList) :
    HmsosPlanarCommonList :=
  Quotient.lift (fun F => Quotient.mk _ (F.image (hmsosPlanarMarkSpatialShift p)))
    (by
      rintro F G ⟨k,rfl⟩
      apply Quotient.sound
      refine ⟨k,?_⟩
      simp only [hmsosPlanarListShift,Finset.image_image]
      apply Finset.image_congr
      intro d hd
      exact (hmsosPlanarMarkSpatialShift_commonShift p k d).symm) L

/-- The geometric translation of complete marked lists, with the original
period labels and full translated marks in the wrapping branch. -/
def hmsosCommonMarkedSpatialShift (p : HexCoord) : HmsosCommonMarkedList → HmsosCommonMarkedList
  | .inl L => .inl (hmsosCommonPlanarSpatialShift p L)
  | .inr L => .inr (hmsosPeriodicCommonListSpatialShift p L)

/-- The source spatial relation has a unique value on its whole domain. -/
theorem hmsosCommonListSpatialShift_eq (p : HexCoord) (L M : HmsosCommonMarkedList)
    (h : HmsosCommonListSpatialShift p L M) : hmsosCommonMarkedSpatialShift p L = M := by
  obtain ⟨F,rfl,rfl⟩ := h
  rfl

/-- Complete mark translations form an additive action. -/
theorem hmsosCommonMarkedSpatialShift_add (p q : HexCoord) (L : HmsosCommonMarkedList) :
    hmsosCommonMarkedSpatialShift p (hmsosCommonMarkedSpatialShift q L) =
      hmsosCommonMarkedSpatialShift (p+q) L := by
  cases L with
  | inr L => exact congrArg Sum.inr (hmsosPeriodicCommonListSpatialShift_add p q L)
  | inl L =>
    induction L using Quotient.inductionOn with
    | h F =>
      apply congrArg Sum.inl
      apply congrArg (Quotient.mk _)
      change (F.image _).image _ = F.image _
      rw [Finset.image_image]
      apply Finset.image_congr
      intro d hd
      apply Prod.ext
      · simp only [Function.comp_apply,hmsosPlanarMarkSpatialShift,Finset.image_image]
        congr 1
        funext x
        ext <;> simp [Prod.sub_def,Prod.add_def] <;> ring
      · simp only [Function.comp_apply,hmsosPlanarMarkSpatialShift,Finset.image_image]
        congr 1
        funext c
        ext <;> simp [Prod.sub_def,Prod.add_def] <;> ring

@[simp] theorem hmsosCommonMarkedSpatialShift_zero (L : HmsosCommonMarkedList) :
    hmsosCommonMarkedSpatialShift 0 L = L := by
  cases L with
  | inr L => exact congrArg Sum.inr (hmsosPeriodicCommonListSpatialShift_zero L)
  | inl L =>
    induction L using Quotient.inductionOn with
    | h F =>
      apply congrArg Sum.inl
      apply congrArg (Quotient.mk _)
      change F.image (hmsosPlanarMarkSpatialShift 0) = F
      have hh : hmsosPlanarMarkSpatialShift 0 = id := by
        funext d
        cases d
        simp [hmsosPlanarMarkSpatialShift,show (0,0,0) = (0 : Cube) from rfl]
      rw [hh]
      exact Finset.image_id

/-- The deterministic geometric version of every diagonal translation. -/
def hmsosCommonDiagonalTranslate (z : HexCoord) (ω : HmsosCommonDiagonalData) :
    HmsosCommonDiagonalData :=
  ((fun e => ω.1 (translateHex z e.1,translateHex z e.2)),
    fun A => hmsosCommonMarkedSpatialShift (z.2-z.1,-z.1)
      (ω.2 (A.image (translateHex (z.2-z.1,-z.1)))))

/-- The canonical map agrees with every version of the source geometric relation. -/
theorem hmsosCommonDiagonalTranslate_eq (z : HexCoord) (ω η : HmsosCommonDiagonalData)
    (h : HmsosCommonDiagonalShift z ω η) : hmsosCommonDiagonalTranslate z ω = η := by
  apply Prod.ext
  · funext e
    exact (h.1 e).symm
  · funext A
    exact hmsosCommonListSpatialShift_eq _ _ _ (h.2 A)

theorem hmsosCommonDiagonalTranslate_measurable (z : HexCoord) :
    Measurable (hmsosCommonDiagonalTranslate z) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro e
    exact (measurable_pi_apply _).comp measurable_fst
  · apply measurable_pi_lambda
    intro A
    exact (measurable_of_countable (hmsosCommonMarkedSpatialShift _)).comp
      ((measurable_pi_apply _).comp measurable_snd)

/-- Canonical translations form the genuine geometric group action. -/
theorem hmsosCommonDiagonalTranslate_add (z w : HexCoord) (ω : HmsosCommonDiagonalData) :
    hmsosCommonDiagonalTranslate z (hmsosCommonDiagonalTranslate w ω) =
      hmsosCommonDiagonalTranslate (z+w) ω := by
  apply Prod.ext
  · funext e
    simp only [hmsosCommonDiagonalTranslate,translateHex]
    apply congrArg ω.1
    ext <;> simp [Prod.add_def] <;> ring
  · funext A
    simp only [hmsosCommonDiagonalTranslate,hmsosCommonMarkedSpatialShift_add,Finset.image_image]
    have hp : (z.2-z.1,-z.1) + (w.2-w.1,-w.1) =
        ((z+w).2-(z+w).1,-(z+w).1) := by
      ext <;> simp [Prod.add_def] <;> ring
    rw [hp]
    apply congrArg (hmsosCommonMarkedSpatialShift _)
    apply congrArg ω.2
    apply Finset.image_congr
    intro v hv
    ext <;> simp [translateHex,Prod.add_def] <;> ring

@[simp] theorem hmsosCommonDiagonalTranslate_zero (ω : HmsosCommonDiagonalData) :
    hmsosCommonDiagonalTranslate 0 ω = ω := by
  apply Prod.ext
  · funext e
    simp [hmsosCommonDiagonalTranslate,translateHex]
  · funext A
    have hh : translateHex (0,0) = id := by funext v; ext <;> simp [translateHex]
    change hmsosCommonMarkedSpatialShift 0 (ω.2 (A.image (translateHex (0,0)))) = ω.2 A
    rw [hh,Finset.image_id,hmsosCommonMarkedSpatialShift_zero]

/-- The a.e. action versions in the exact joint statement preserve precisely
the same raw law as these canonical geometric translations. -/
theorem hmsosCommonDiagonalTranslate_measurePreserving
    (Q : ProbabilityMeasure HmsosCommonDiagonalData) (hQ : HmsosStationaryMixingDiagonalLaw Q)
    (z : HexCoord) : MeasurePreserving (hmsosCommonDiagonalTranslate z)
      (Q : Measure HmsosCommonDiagonalData) (Q : Measure HmsosCommonDiagonalData) := by
  obtain ⟨shift,hgeom,hpres,hmix⟩ := hQ.2
  have he : hmsosCommonDiagonalTranslate z =ᵐ[(Q : Measure HmsosCommonDiagonalData)] shift z := by
    filter_upwards [hgeom z] with ω hω
    exact hmsosCommonDiagonalTranslate_eq z ω (shift z ω) hω
  exact (hpres z).congr (hmsosCommonDiagonalTranslate_measurable z) he.symm

/-- The geometric group action consists of measurable bijections. -/
def hmsosCommonDiagonalTranslateEquiv (z : HexCoord) : HmsosCommonDiagonalData ≃ᵐ HmsosCommonDiagonalData where
  toFun := hmsosCommonDiagonalTranslate z
  invFun := hmsosCommonDiagonalTranslate (-z)
  left_inv ω := by rw [hmsosCommonDiagonalTranslate_add,neg_add_cancel,hmsosCommonDiagonalTranslate_zero]
  right_inv ω := by rw [hmsosCommonDiagonalTranslate_add,add_neg_cancel,hmsosCommonDiagonalTranslate_zero]
  measurable_toFun := hmsosCommonDiagonalTranslate_measurable z
  measurable_invFun := hmsosCommonDiagonalTranslate_measurable (-z)

/-- The canonical geometric action has the full mixing property of the exact joint statement. -/
theorem hmsosCommonDiagonalTranslate_mixing
    (Q : ProbabilityMeasure HmsosCommonDiagonalData) (hQ : HmsosStationaryMixingDiagonalLaw Q)
    (E F : Set HmsosCommonDiagonalData) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tendsto (fun z : HexCoord => (Q : Measure _).real (E ∩ hmsosCommonDiagonalTranslate z ⁻¹' F)) cofinite
      (𝓝 ((Q : Measure _).real E * (Q : Measure _).real F)) := by
  obtain ⟨shift,hgeom,hpres,hmix⟩ := hQ.2
  have he (z : HexCoord) : (Q : Measure _).real (E ∩ hmsosCommonDiagonalTranslate z ⁻¹' F) =
      (Q : Measure _).real (E ∩ shift z ⁻¹' F) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hgeom z] with ω hω
    have hh := hmsosCommonDiagonalTranslate_eq z ω (shift z ω) hω
    change (ω ∈ E ∧ hmsosCommonDiagonalTranslate z ω ∈ F) = (ω ∈ E ∧ shift z ω ∈ F)
    rw [hh]
  exact (hmix E F hE hF).congr' (Filter.Eventually.of_forall fun z => (he z).symm)

/-- Mixing along the first coordinate makes invariant events trivial. -/
theorem hmsosCommonDiagonalTranslate_ergodic
    (Q : ProbabilityMeasure HmsosCommonDiagonalData) (hQ : HmsosStationaryMixingDiagonalLaw Q)
    (E : Set HmsosCommonDiagonalData) (hE : MeasurableSet E)
    (hInv : hmsosCommonDiagonalTranslate (1,0) ⁻¹' E =ᵐ[(Q : Measure _)] E) :
    (Q : Measure _) E = 0 ∨ (Q : Measure _) Eᶜ = 0 := by
  have hgen : ∀ᵐ ω ∂(Q : Measure _), hmsosCommonDiagonalTranslate (1,0) ω ∈ E ↔ ω ∈ E := by
    filter_upwards [hInv] with ω hω
    exact Iff.of_eq hω
  have hpow (n : ℕ) : ∀ᵐ ω ∂(Q : Measure _),
      hmsosCommonDiagonalTranslate ((n : ℤ),0) ω ∈ E ↔ ω ∈ E := by
    induction n with
    | zero =>
      apply Filter.Eventually.of_forall
      intro ω
      change hmsosCommonDiagonalTranslate 0 ω ∈ E ↔ ω ∈ E
      rw [hmsosCommonDiagonalTranslate_zero]
    | succ n ih =>
      have hp := (hmsosCommonDiagonalTranslate_measurePreserving Q hQ (1,0)).quasiMeasurePreserving.ae ih
      filter_upwards [hp,hgen] with ω hn h1
      have he : (((n+1 : ℕ) : ℤ),0) = ((n : ℤ),0)+(1,0) := by ext <;> simp
      have hadd : hmsosCommonDiagonalTranslate (((n+1 : ℕ) : ℤ),0) ω =
          hmsosCommonDiagonalTranslate ((n : ℤ),0) (hmsosCommonDiagonalTranslate (1,0) ω) := by
        convert (hmsosCommonDiagonalTranslate_add ((n : ℤ),0) (1,0) ω).symm using 1 <;>
          congr 1 <;> ext <;> simp
      rw [hadd]
      exact hn.trans h1
  have hconstant (n : ℕ) : (Q : Measure _).real
      (E ∩ hmsosCommonDiagonalTranslate ((n : ℤ),0) ⁻¹' E) = (Q : Measure _).real E := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hpow n] with ω hω
    exact propext ⟨And.left,fun h => ⟨h,hω.mpr h⟩⟩
  have hinj : Function.Injective (fun n : ℕ => ((n : ℤ), (0 : ℤ))) := by
    intro n m h
    have hh : (n : ℤ) = (m : ℤ) := congrArg Prod.fst h
    exact_mod_cast hh
  have ht : Tendsto (fun n : ℕ => ((n : ℤ),(0 : ℤ))) atTop cofinite :=
    Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite
  have hmix := (hmsosCommonDiagonalTranslate_mixing Q hQ E E hE hE).comp ht
  have heq : (Q : Measure _).real E = (Q : Measure _).real E * (Q : Measure _).real E := by
    exact tendsto_nhds_unique tendsto_const_nhds (hmix.congr'
      (Filter.Eventually.of_forall hconstant))
  have hzeroone : (Q : Measure _).real E = 0 ∨ (Q : Measure _).real E = 1 := by
    have hh : (Q : Measure _).real E * ((Q : Measure _).real E - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · exact Or.inl h
    · right
      linarith
  rcases hzeroone with h | h
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)
  · right
    apply (measure_compl hE (measure_ne_top _ _)).trans
    have he : (Q : Measure _) E = 1 := (ENNReal.toReal_eq_one_iff _).mp h
    simp [he]

/-- The exact joint statement supplies the actual geometric ergodic action,
not an additional action hypothesis at physical reconstruction. -/
def hmsosCommonDiagonalErgodicAction
    (Q : ProbabilityMeasure HmsosCommonDiagonalData) (hQ : HmsosStationaryMixingDiagonalLaw Q) :
    TiltedIsing.Impl.ErgodicCorrectionFieldAction HmsosCommonDiagonalData (Q : Measure _) where
  shift := hmsosCommonDiagonalTranslateEquiv
  shift_zero := by
    apply MeasurableEquiv.ext
    funext ω
    exact hmsosCommonDiagonalTranslate_zero ω
  shift_add z w := by
    apply MeasurableEquiv.ext
    funext ω
    exact (hmsosCommonDiagonalTranslate_add z w ω).symm
  measurePreserving := hmsosCommonDiagonalTranslate_measurePreserving Q hQ
  ergodic E hE h1 h2 := hmsosCommonDiagonalTranslate_ergodic Q hQ E hE h1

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

### `hmsosPlanarMarkSpatialShift_commonShift`

```lean
theorem hmsosPlanarMarkSpatialShift_commonShift (p: HexCoord) (k: ℤ)
 (d: HmsosPlanarDefectMark):
 hmsosPlanarMarkSpatialShift p (hmsosPlanarMarkShift k d) =
 hmsosPlanarMarkShift k (hmsosPlanarMarkSpatialShift p d)
```

### `hmsosCommonListSpatialShift_eq`

```lean
theorem hmsosCommonListSpatialShift_eq (p: HexCoord) (L M: HmsosCommonMarkedList)
 (h: HmsosCommonListSpatialShift p L M): hmsosCommonMarkedSpatialShift p L = M
```

### `hmsosCommonMarkedSpatialShift_add`

```lean
theorem hmsosCommonMarkedSpatialShift_add (p q: HexCoord) (L: HmsosCommonMarkedList):
 hmsosCommonMarkedSpatialShift p (hmsosCommonMarkedSpatialShift q L) =
 hmsosCommonMarkedSpatialShift (p+q) L
```

### `hmsosCommonDiagonalTranslate_eq`

```lean
theorem hmsosCommonDiagonalTranslate_eq (z: HexCoord) (ω η : HmsosCommonDiagonalData)
 (h: HmsosCommonDiagonalShift z ω η): hmsosCommonDiagonalTranslate z ω = η
```

### `hmsosCommonDiagonalTranslate_measurable`

```lean
theorem hmsosCommonDiagonalTranslate_measurable (z: HexCoord):
 Measurable (hmsosCommonDiagonalTranslate z)
```

### `hmsosCommonDiagonalTranslate_add`

```lean
theorem hmsosCommonDiagonalTranslate_add (z w: HexCoord) (ω : HmsosCommonDiagonalData):
 hmsosCommonDiagonalTranslate z (hmsosCommonDiagonalTranslate w ω) =
 hmsosCommonDiagonalTranslate (z+w) ω
```

### `hmsosCommonDiagonalTranslate_measurePreserving`

```lean
theorem hmsosCommonDiagonalTranslate_measurePreserving
 (Q: ProbabilityMeasure HmsosCommonDiagonalData) (hQ: HmsosStationaryMixingDiagonalLaw Q)
 (z: HexCoord): MeasurePreserving (hmsosCommonDiagonalTranslate z)
 (Q: Measure HmsosCommonDiagonalData) (Q: Measure HmsosCommonDiagonalData)
```

### `hmsosCommonDiagonalTranslate_mixing`

```lean
theorem hmsosCommonDiagonalTranslate_mixing
 (Q: ProbabilityMeasure HmsosCommonDiagonalData) (hQ: HmsosStationaryMixingDiagonalLaw Q)
 (E F: Set HmsosCommonDiagonalData) (hE: MeasurableSet E) (hF: MeasurableSet F):
 Tendsto (fun z: HexCoord => (Q: Measure _).real (E ∩ hmsosCommonDiagonalTranslate z ⁻¹' F)) cofinite
 (𝓝 ((Q: Measure _).real E * (Q: Measure _).real F))
```

### `hmsosCommonDiagonalTranslate_ergodic`

```lean
theorem hmsosCommonDiagonalTranslate_ergodic
 (Q: ProbabilityMeasure HmsosCommonDiagonalData) (hQ: HmsosStationaryMixingDiagonalLaw Q)
 (E: Set HmsosCommonDiagonalData) (hE: MeasurableSet E)
 (hInv: hmsosCommonDiagonalTranslate (1,0) ⁻¹' E =ᵐ[(Q: Measure _)] E):
 (Q: Measure _) E = 0 ∨ (Q: Measure _) Eᶜ = 0
```

-/
