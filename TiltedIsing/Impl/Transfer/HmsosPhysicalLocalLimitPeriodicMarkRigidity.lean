-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPeriodicRigidity
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedMonotonicity

/-! # Whole periodic marks retain their physical anchoring

Construction helpers for §6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Reinsert a whole periodic relative spin change into its actual reference. -/
def hmsosPeriodicMarkedSpin {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) (c : Cube) : Bool :=
  if d.spinChange c then !φ.sortSpin c else φ.sortSpin c

/-- The actual mark reinsertion is the complete isolated configuration. -/
theorem hmsosPeriodicMarkedSpin_actual {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (c : Cube) :
    hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ c =
      if (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D
        then σ.val c else φ.sortSpin c := by
  simp only [hmsosPeriodicMarkedSpin, hmsosIsolatedSpinChange,
    PeriodicFootprintReference.quotientHeight_spin, Finset.mem_coe]
  split_ifs <;> cases h₁ : σ.val c <;> cases h₂ : φ.sortSpin c <;> simp_all

/-- Whole isolated changes have ended sorting columns. -/
theorem hmsosPeriodicMarkedSpin_ends {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    HasFiberEnds 2 (hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩) := by
  intro c
  have hf : fiber 2 (hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩) c =
      if (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D
        then fiber 2 σ.val c else fiber 2 φ.sortSpin c := by
    split_ifs with hm
    · funext z
      change hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ (c.1,c.2.1,z) = _
      rw [hmsosPeriodicMarkedSpin_actual]
      have hm' : (QuotientAddGroup.mk (squareOfCube (c.1,c.2.1,z)) : TransverseTorus n Θ₁ Θ₂) ∈ D := by
        simpa only [squareOfCube] using hm
      rw [if_pos hm']
      rfl
    · funext z
      change hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ (c.1,c.2.1,z) = _
      rw [hmsosPeriodicMarkedSpin_actual]
      have hm' : (QuotientAddGroup.mk (squareOfCube (c.1,c.2.1,z)) : TransverseTorus n Θ₁ Θ₂) ∉ D := by
        simpa only [squareOfCube] using hm
      rw [if_neg hm']
      rfl
  rw [hf]
  split_ifs
  · exact σ.property.2.1.1 (squareOfCube c)
  · exact φ.sortSpin_ends c

/-- Isolating any whole component preserves every sorting charge. -/
theorem hmsosPeriodicMarkedSpin_tetris {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    tetris 2 (hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩) = φ.sortSpin := by
  funext c
  have hf : fiber 2 (hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩) c =
      if (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D
        then column σ.val (squareOfCube c) else column φ.sortSpin (squareOfCube c) := by
    split_ifs with hm
    · funext z
      change hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ (c.1,c.2.1,z) = _
      rw [hmsosPeriodicMarkedSpin_actual]
      have hm' : (QuotientAddGroup.mk (squareOfCube (c.1,c.2.1,z)) : TransverseTorus n Θ₁ Θ₂) ∈ D := by
        simpa only [squareOfCube] using hm
      rw [if_pos hm']
      rfl
    · funext z
      change hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ (c.1,c.2.1,z) = _
      rw [hmsosPeriodicMarkedSpin_actual]
      have hm' : (QuotientAddGroup.mk (squareOfCube (c.1,c.2.1,z)) : TransverseTorus n Θ₁ Θ₂) ∉ D := by
        simpa only [squareOfCube] using hm
      rw [if_neg hm']
      rfl
  unfold tetris
  rw [hf]
  split_ifs
  · rw [sorted, σ.property.2.2, ← φ.quotientHeight_spin]
    rfl
  · rw [← φ.quotientHeight_spin]
    have hc : column (sosSpin φ.quotientHeight.val) (squareOfCube c) =
        fun z => decide (z < φ.quotientHeight.val (squareOfCube c)) := rfl
    rw [hc, sorted, charge_graphColumn]
    rfl

/-- Deleting other components preserves physical height monotonicity,
without assuming an embedded planar sheet. -/
theorem hmsosPeriodicMarkedSpin_antitone {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ)) :
    ∀ c, hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ (stepCube c 1) ≤
      hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ c := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let U := quotientFiberDefectSupportFinset Q φ.quotientHeight σ
  have hboundary (x y : Square) (hx : (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D)
      (hy : (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∉ D)
      (hxy : x = y ∨ SqStarAdj x y) (c : Cube) (hc : squareOfCube c = y) :
      σ.val c = φ.sortSpin c := by
    have hyU : (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∉ U := by
      intro h
      exact hy (hmsosQuotientComponent_neighbor_mem Q U D hD _ _ hx h
        (hxy.elim (fun e => Or.inl (congrArg QuotientAddGroup.mk e))
          (fun e => Or.inr ⟨x,y,rfl,rfl,e⟩)))
    apply (eq_sosSpin_of_not_mem_diffSupport (σ := σ.val) (h := φ.quotientHeight.val)
      (c := c) ?_).trans (congrFun φ.quotientHeight_spin c)
    intro hdiff
    have hh := (congrArg (fun T : Set Square => squareOfCube c ∈ T)
      (quotientFiberDefectSupport_lift Q φ.quotientHeight σ)).mp hdiff
    exact hyU (hc ▸ hh)
  have href : ∀ c, φ.sortSpin (stepCube c 1) ≤ φ.sortSpin c := by
    intro c
    exact hmsosPlanarReference_antitone (hmsosPeriodicPlanarReference φ) 1 c
  intro c
  let d := stepCube c 1
  have hxy : squareOfCube c = squareOfCube d ∨ SqStarAdj (squareOfCube c) (squareOfCube d) := by
    simp [d,stepCube,setCubeCoord,cubeCoord,squareOfCube,SqStarAdj,Prod.ext_iff]
  rw [hmsosPeriodicMarkedSpin_actual, hmsosPeriodicMarkedSpin_actual]
  by_cases hc : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D <;>
    by_cases hd : (QuotientAddGroup.mk (squareOfCube d) : TransverseTorus n Θ₁ Θ₂) ∈ D
  · simpa only [show (QuotientAddGroup.mk (squareOfCube (stepCube c 1)) : TransverseTorus n Θ₁ Θ₂) ∈ D from hd,
      hc, ↓reduceIte] using hmono.2 c
  · have hh := hboundary _ _ hc hd hxy d rfl
    simp only [show (QuotientAddGroup.mk (squareOfCube (stepCube c 1)) : TransverseTorus n Θ₁ Θ₂) ∉ D from hd,
      hc, ↓reduceIte]
    change σ.val (stepCube c 1) = φ.sortSpin (stepCube c 1) at hh
    rw [← hh]
    exact hmono.2 c
  · have hh := hboundary _ _ hd hc
      (hxy.elim (fun e => Or.inl e.symm) (fun e => Or.inr (sqStarGraph.adj_symm e))) c rfl
    simpa only [show (QuotientAddGroup.mk (squareOfCube (stepCube c 1)) : TransverseTorus n Θ₁ Θ₂) ∈ D from hd,
      hc, ↓reduceIte, hh] using hmono.2 c
  · simpa only [show (QuotientAddGroup.mk (squareOfCube (stepCube c 1)) : TransverseTorus n Θ₁ Θ₂) ∉ D from hd,
      hc, ↓reduceIte] using href c

/-- The exact physical properties used to fix a full periodic mark's lift. -/
def HmsosPhysicalPeriodicMark {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) : Prop :=
  HasFiberEnds 2 (hmsosPeriodicMarkedSpin φ d) ∧
    tetris 2 (hmsosPeriodicMarkedSpin φ d) = φ.sortSpin ∧
    ∀ c, hmsosPeriodicMarkedSpin φ d (stepCube c 1) ≤ hmsosPeriodicMarkedSpin φ d c

/-- The full relative change is recovered exactly by reinserting a mark. -/
theorem hmsosPeriodicMarkedSpin_change {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (d : HmsosLocalDefectDatum n Θ₁ Θ₂) :
    hmsosFullSpinChange φ.sortSpin (hmsosPeriodicMarkedSpin φ d) = d.spinChange := by
  funext c
  cases h₁ : d.spinChange c <;> cases h₂ : φ.sortSpin c <;>
    simp [hmsosFullSpinChange,hmsosPeriodicMarkedSpin,h₁,h₂]

/-- Every actual complete list member has the retained physical properties. -/
theorem hmsosDefectListRepresentative_physical {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val) (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) (hd : d ∈ hmsosDefectListRepresentative φ A σ) :
    HmsosPhysicalPeriodicMark φ d := by
  obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hd
  exact ⟨hmsosPeriodicMarkedSpin_ends φ σ D, hmsosPeriodicMarkedSpin_tetris φ σ D,
    hmsosPeriodicMarkedSpin_antitone φ σ hmono D (Finset.mem_filter.mp hD).1⟩

/-- Quotient-equivalent physical marks have exactly the same entire
change function over a fixed reference. -/
theorem hmsosPeriodicMark_change_eq_of_shift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (d e : HmsosLocalDefectDatum n Θ₁ Θ₂)
    (hd : HmsosPhysicalPeriodicMark φ d) (he : HmsosPhysicalPeriodicMark φ e)
    (k : ℤ) (hk : hmsosTranslateDefectDatum k d = e) : d.spinChange = e.spinChange := by
  have hshift : ∀ c, hmsosFullSpinChange φ.sortSpin (hmsosPeriodicMarkedSpin φ e) c =
      hmsosFullSpinChange φ.sortSpin (hmsosPeriodicMarkedSpin φ d) (c + (k,k,k)) := by
    intro c
    rw [hmsosPeriodicMarkedSpin_change,hmsosPeriodicMarkedSpin_change]
    exact congrFun (congrArg HmsosLocalDefectDatum.spinChange hk.symm) c
  have hh := hmsosFullSpinChange_eq_of_commonShift (hmsosPeriodicPlanarReference φ)
    (hmsosPeriodicMarkedSpin φ d) (hmsosPeriodicMarkedSpin φ e)
    hd.1 hd.2.1 he.1 he.2.1 hd.2.2 he.2.2 k hshift
  rw [← hmsosPeriodicMarkedSpin_change φ d, ← hmsosPeriodicMarkedSpin_change φ e,hh]

/-- Equality in the full-list quotient determines every recorded change
at every cube, including for wrapping components. -/
theorem hmsosDefectList_change_iff_of_eq {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HMSOSLocalMonotonicity σ.val) (hτ : HMSOSLocalMonotonicity τ.val)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (hq : hmsosDefectList φ A σ = hmsosDefectList φ A τ)
    (c : Cube) :
    (∃ d ∈ hmsosDefectListRepresentative φ A σ, d.spinChange c = true) ↔
      ∃ d ∈ hmsosDefectListRepresentative φ A τ, d.spinChange c = true := by
  obtain ⟨k,hk⟩ := Quotient.exact hq
  constructor
  · rintro ⟨d,hd,hc⟩
    have he : hmsosTranslateDefectDatum k d ∈ hmsosDefectListRepresentative φ A τ :=
      hk ▸ Finset.mem_image.mpr ⟨d,hd,rfl⟩
    have hh := hmsosPeriodicMark_change_eq_of_shift φ d _
      (hmsosDefectListRepresentative_physical φ σ hσ A d hd)
      (hmsosDefectListRepresentative_physical φ τ hτ A _ he) k rfl
    exact ⟨_,he,(congrFun hh c).symm.trans hc⟩
  · rintro ⟨e,he,hc⟩
    have he' := he
    rw [← hk] at he'
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp he'
    have hh := hmsosPeriodicMark_change_eq_of_shift φ d _
      (hmsosDefectListRepresentative_physical φ σ hσ A d hd)
      (hmsosDefectListRepresentative_physical φ τ hτ A _ he) k rfl
    exact ⟨d,hd,(congrFun hh c).trans hc⟩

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

### `hmsosPeriodicMarkedSpin_actual`

```lean
theorem hmsosPeriodicMarkedSpin_actual {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)) (c: Cube):
 hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ c =
 if (QuotientAddGroup.mk (squareOfCube c): TransverseTorus n Θ₁ Θ₂) ∈ D
 then σ.val c else φ.sortSpin c
```

### `hmsosPeriodicMarkedSpin_ends`

```lean
theorem hmsosPeriodicMarkedSpin_ends {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)):
 HasFiberEnds 2 (hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩)
```

### `hmsosPeriodicMarkedSpin_tetris`

```lean
theorem hmsosPeriodicMarkedSpin_tetris {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (D: Finset (TransverseTorus n Θ₁ Θ₂)):
 tetris 2 (hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩) = φ.sortSpin
```

### `hmsosPeriodicMarkedSpin_antitone`

```lean
theorem hmsosPeriodicMarkedSpin_antitone {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (hmono: HMSOSLocalMonotonicity σ.val)
 (D: Finset (TransverseTorus n Θ₁ Θ₂))
 (hD: D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
 (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ)):
 ∀ c, hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ (stepCube c 1) ≤
 hmsosPeriodicMarkedSpin φ ⟨D,hmsosIsolatedSpinChange φ σ D⟩ c
```

### `hmsosPeriodicMarkedSpin_change`

```lean
theorem hmsosPeriodicMarkedSpin_change {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (d: HmsosLocalDefectDatum n Θ₁ Θ₂):
 hmsosFullSpinChange φ.sortSpin (hmsosPeriodicMarkedSpin φ d) = d.spinChange
```

### `hmsosDefectListRepresentative_physical`

```lean
theorem hmsosDefectListRepresentative_physical {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (hmono: HMSOSLocalMonotonicity σ.val) (A: HmsosReferenceWindow n Θ₁ Θ₂)
 (d: HmsosLocalDefectDatum n Θ₁ Θ₂) (hd: d ∈ hmsosDefectListRepresentative φ A σ):
 HmsosPhysicalPeriodicMark φ d
```

### `hmsosPeriodicMark_change_eq_of_shift`

```lean
theorem hmsosPeriodicMark_change_eq_of_shift {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂) (d e: HmsosLocalDefectDatum n Θ₁ Θ₂)
 (hd: HmsosPhysicalPeriodicMark φ d) (he: HmsosPhysicalPeriodicMark φ e)
 (k: ℤ) (hk: hmsosTranslateDefectDatum k d = e): d.spinChange = e.spinChange
```

### `hmsosDefectList_change_iff_of_eq`

```lean
theorem hmsosDefectList_change_iff_of_eq {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
 (hσ : HMSOSLocalMonotonicity σ.val) (hτ : HMSOSLocalMonotonicity τ.val)
 (A: HmsosReferenceWindow n Θ₁ Θ₂) (hq: hmsosDefectList φ A σ = hmsosDefectList φ A τ)
 (c: Cube):
 (∃ d ∈ hmsosDefectListRepresentative φ A σ, d.spinChange c = true) ↔
 ∃ d ∈ hmsosDefectListRepresentative φ A τ, d.spinChange c = true
```

-/
