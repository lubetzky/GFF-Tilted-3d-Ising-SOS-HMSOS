-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintRegion
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicReferenceMatching
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicQuotientActivity
public import TiltedIsing.Impl.Lozenge.GeometryMixedFootprints
public import TiltedIsing.Impl.Sos.PeriodicFiberPressureBound
public import TiltedIsing.Impl.Tetris.QuotientFiberSummability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TiltedIsing.Impl.RG.PeriodicLocalityHmsosActivity

/-! # Local defect carrier and truncated HMSOS kernel

Source: §6.3.1 [`sec:hmsos-reconstruction`]. The marks retain the entire spin difference
relative to the reference on a defect's support, modulo one common diagonal lift of the full
list. The state space is the actual periodic one-step quotient fiber.
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open scoped Classical
attribute [local instance] Classical.propDecidable
noncomputable local instance hmsosKernelTransverseDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
noncomputable local instance hmsosKernelTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- A defect datum keeps its whole quotient support and its complete spin-change function
relative to the reference (§6.3.1 [`sec:hmsos-reconstruction`]). -/
structure HmsosLocalDefectDatum (n Θ₁ Θ₂ : ℕ+) where
  support : Finset (TransverseTorus n Θ₁ Θ₂)
  spinChange : Cube → Bool

/-- A quotient triangle window, as in the reference-triangle sets of §6.3.1 [`sec:hmsos-reconstruction`]. -/
abbrev HmsosReferenceWindow (n Θ₁ Θ₂ : ℕ+) :=
  Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))

/-- A periodic graph ball of integer radius in the reference honeycomb. -/
def hmsosReferenceBall {n Θ₁ Θ₂ : ℕ+}
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :
    Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  (honeycombTorus n Θ₁ Θ₂).ball o (r : ℕ∞)

/-- The actual full footprint of a support lies in the reference ball when both triangles of
each footprint lozenge lie in that ball. -/
def hmsosFootprintContainedInBall {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) : Prop :=
  ∀ t ∈ periodicFootprintPattern φ D,
    t.1 ∈ hmsosReferenceBall o r ∧
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ hmsosReferenceBall o r

/-- The full spin change relative to the reference carried by the component `D` of a
quotient-fiber state. The function is defined on the whole cube carrier; outside `D` it is
false because the isolated configuration is completed by the reference graph. -/
@[expose] noncomputable def hmsosIsolatedSpinChange {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Cube → Bool := by
  classical
  exact fun c => if QuotientAddGroup.mk (squareOfCube c) ∈
      (D : Set (TransverseTorus n Θ₁ Θ₂)) then
    decide (σ.1 c ≠ sosSpin φ.quotientHeight.val c) else false

/-- The marked spin change vanishes outside the component's full support. -/
theorem hmsosIsolatedSpinChange_eq_false_of_not_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (c : Cube)
    (hc : QuotientAddGroup.mk (squareOfCube c) ∉ (D : Set (TransverseTorus n Θ₁ Θ₂))) :
    hmsosIsolatedSpinChange φ σ D c = false := by
  simp [hmsosIsolatedSpinChange, hc]

/-- The common diagonal lift acts on a marked spin change by translating its cube argument
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
def hmsosTranslateSpinChange (k : ℤ) (f : Cube → Bool) : Cube → Bool :=
  fun c => f (c + (k, k, k))

/-- A common diagonal lift translates the transverse support by the inverse column shift.
This is the support action induced by `hmsosTranslateSpinChange`. -/
noncomputable def hmsosTranslateDefectSupport {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Finset (TransverseTorus n Θ₁ Θ₂) := by
  classical
  exact D.image fun v => v - QuotientAddGroup.mk (k, k)

theorem hmsosTranslateDefectSupport_add {n Θ₁ Θ₂ : ℕ+} (a b : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    hmsosTranslateDefectSupport b (hmsosTranslateDefectSupport a D) =
      hmsosTranslateDefectSupport (a + b) D := by
  classical
  unfold hmsosTranslateDefectSupport
  rw [Finset.image_image]
  congr 1
  funext v
  simp only [Function.comp_apply]
  change (v - QuotientAddGroup.mk (a, a)) - QuotientAddGroup.mk (b, b) =
    v - QuotientAddGroup.mk ((a, a) + (b, b))
  rw [QuotientAddGroup.mk_add]
  abel

theorem hmsosTranslateDefectSupport_zero {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    hmsosTranslateDefectSupport 0 D = D := by
  classical
  change D.image (fun v => v - (0 : TransverseTorus n Θ₁ Θ₂)) = D
  simp

/-- Translate a marked defect's support and full spin change by the same diagonal lift. -/
noncomputable def hmsosTranslateDefectDatum {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) : HmsosLocalDefectDatum n Θ₁ Θ₂ :=
  ⟨hmsosTranslateDefectSupport k d.support, hmsosTranslateSpinChange k d.spinChange⟩

/-- Translate all marks in a defect list by the same diagonal lift. -/
noncomputable def hmsosTranslateDefectList {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (L : Finset (HmsosLocalDefectDatum n Θ₁ Θ₂)) :
    Finset (HmsosLocalDefectDatum n Θ₁ Θ₂) :=
  L.image (hmsosTranslateDefectDatum k)

theorem hmsosTranslateSpinChange_add (a b : ℤ) (f : Cube → Bool) :
    hmsosTranslateSpinChange b (hmsosTranslateSpinChange a f) =
      hmsosTranslateSpinChange (a + b) f := by
  funext c
  apply congrArg f
  have h : c + (b, b, b) + (a, a, a) = c + (a + b, a + b, a + b) := by
    ext <;> simp [Prod.add_def] <;> omega
  exact h

theorem hmsosTranslateDefectDatum_add {n Θ₁ Θ₂ : ℕ+} (a b : ℤ)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) :
    hmsosTranslateDefectDatum b (hmsosTranslateDefectDatum a d) =
      hmsosTranslateDefectDatum (a + b) d := by
  cases d
  simp [hmsosTranslateDefectDatum, hmsosTranslateSpinChange_add,
    hmsosTranslateDefectSupport_add]

theorem hmsosTranslateDefectList_add {n Θ₁ Θ₂ : ℕ+} (a b : ℤ)
    (L : Finset (HmsosLocalDefectDatum n Θ₁ Θ₂)) :
    hmsosTranslateDefectList b (hmsosTranslateDefectList a L) =
      hmsosTranslateDefectList (a + b) L := by
  classical
  simp only [hmsosTranslateDefectList, Finset.image_image]
  congr 1
  funext d
  exact hmsosTranslateDefectDatum_add a b d

theorem hmsosTranslateDefectList_zero {n Θ₁ Θ₂ : ℕ+}
    (L : Finset (HmsosLocalDefectDatum n Θ₁ Θ₂)) :
    hmsosTranslateDefectList 0 L = L := by
  classical
  have hfun : @hmsosTranslateDefectDatum n Θ₁ Θ₂ 0 = id := by
    funext d
    cases d with
    | mk support spinChange =>
      change HmsosLocalDefectDatum.mk (hmsosTranslateDefectSupport 0 support)
        (hmsosTranslateSpinChange 0 spinChange) =
          HmsosLocalDefectDatum.mk support spinChange
      congr 1
      · exact hmsosTranslateDefectSupport_zero support
      · funext c
        simp [hmsosTranslateSpinChange, Prod.add_def]
  simp [hmsosTranslateDefectList, hfun]

/-- Two marked lists represent the same source data exactly when one common diagonal lift
translates every support and its full spin change in the list. -/
def hmsosDefectListSetoid {n Θ₁ Θ₂ : ℕ+} :
    Setoid (Finset (HmsosLocalDefectDatum n Θ₁ Θ₂)) where
  r L M := ∃ k : ℤ, hmsosTranslateDefectList k L = M
  iseqv := {
    refl := by
      intro L
      exact ⟨0, hmsosTranslateDefectList_zero L⟩
    symm := by
      intro L M hLM
      rcases hLM with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      calc
        hmsosTranslateDefectList (-k) M =
            hmsosTranslateDefectList (-k) (hmsosTranslateDefectList k L) :=
          congrArg (hmsosTranslateDefectList (-k)) hk.symm
        _ = hmsosTranslateDefectList (k + -k) L := hmsosTranslateDefectList_add k (-k) L
        _ = L := by rw [add_neg_cancel, hmsosTranslateDefectList_zero]
    trans := by
      intro L M N hLM hMN
      rcases hLM with ⟨a, ha⟩
      rcases hMN with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      calc
        hmsosTranslateDefectList (a + b) L =
            hmsosTranslateDefectList b (hmsosTranslateDefectList a L) :=
          (hmsosTranslateDefectList_add a b L).symm
        _ = hmsosTranslateDefectList b M := congrArg (hmsosTranslateDefectList b) ha
        _ = N := hb }

/-- Countable marked-list space modulo the source's common-lift translation. -/
abbrev HmsosLocalDefectList (n Θ₁ Θ₂ : ℕ+) :=
  Quotient (hmsosDefectListSetoid (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))

/-- A representative of `D_A`: the present connected defects whose complete reference
footprints meet `A`, each carrying its full relative spin change
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
@[expose] noncomputable def hmsosDefectListRepresentative {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
    Finset (HmsosLocalDefectDatum n Θ₁ Θ₂) := by
  classical
  let U := quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight σ
  let C := quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂) U
  exact (C.filter fun D => ∃ t ∈ periodicFootprintPattern φ D,
      t.1 ∈ A ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ A).image
    (fun D => ⟨D, hmsosIsolatedSpinChange φ σ D⟩)

/-- `D_A`: the present connected defects in `A`, modulo a common diagonal lift. -/
@[expose] noncomputable def hmsosDefectList {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
    HmsosLocalDefectList n Θ₁ Θ₂ :=
  Quotient.mk _ (hmsosDefectListRepresentative φ A σ)

/-- The actual range of the local defect-list map is countable, using the countable
quotient one-step fiber (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosDefectList_countable {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) :
    (Set.range (hmsosDefectList φ A)).Countable := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  letI : Countable (QuotientOneStepFiber Q φ.quotientHeight) :=
    quotientOneStepFiber_countable Q φ.quotientHeight
  have hraw : (Set.range (hmsosDefectListRepresentative φ A)).Countable :=
    Set.countable_range (hmsosDefectListRepresentative φ A)
  let q : Finset (HmsosLocalDefectDatum n Θ₁ Θ₂) → HmsosLocalDefectList n Θ₁ Θ₂ :=
    fun L => Quotient.mk (hmsosDefectListSetoid (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) L
  have himage : (q '' Set.range (hmsosDefectListRepresentative φ A)).Countable :=
    hraw.image q
  refine himage.mono ?_
  rintro x ⟨σ, rfl⟩
  exact ⟨hmsosDefectListRepresentative φ A σ, ⟨σ, rfl⟩, rfl⟩

private theorem hmsosProjectedFace_eq_faceAt {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (q : SurfacePlaquette φ.spin) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (w : HexVertex)
    (hw : quotientHex (diagonalLattice n Θ₁ Θ₂)
      (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v) =
        quotientHex (diagonalLattice n Θ₁ Θ₂) w)
    (hinc : w = (surfacePlaquetteEdge φ.spin q).1 ∨
      w = (surfacePlaquetteEdge φ.spin q).2) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) =
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.spin (φ.faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v))) := by
  let x := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v
  obtain ⟨⟨p, hp⟩, hc⟩ := (quotientHex_eq_iff _ _ _).mp hw
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hxw : x = translateHex (diagProj γ) w := by
    apply Prod.ext
    · change x.1 = w.1 + diagonalPeriods n Θ₁ Θ₂ p
      rw [hp]
      abel
    · exact hc
  let r := φ.translateFace γ hγ q
  have hr : surfacePlaquetteEdge φ.spin r =
      (translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).1,
       translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).2) :=
    plaquetteEdge_translate _ _ _
  have hr1 := congrArg Prod.fst hr
  have hr2 := congrArg Prod.snd hr
  have hxinc : x = (surfacePlaquetteEdge φ.spin r).1 ∨
      x = (surfacePlaquetteEdge φ.spin r).2 := by
    rcases hinc with h | h
    · left
      calc
        x = translateHex (diagProj γ) w := hxw
        _ = translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).1 :=
          congrArg (translateHex (diagProj γ)) h
        _ = (surfacePlaquetteEdge φ.spin r).1 := hr1.symm
    · right
      calc
        x = translateHex (diagProj γ) w := hxw
        _ = translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).2 :=
          congrArg (translateHex (diagProj γ)) h
        _ = (surfacePlaquetteEdge φ.spin r).2 := hr2.symm
  let hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  obtain ⟨e, he, hu⟩ := hφ.2 x
  have hface : surfacePlaquetteEdge φ.spin (φ.faceAt x) = e :=
    hu _ ⟨⟨φ.faceAt x, rfl⟩, φ.faceAt_incident x⟩
  have hrface : surfacePlaquetteEdge φ.spin r = e :=
    hu _ ⟨⟨r, rfl⟩, hxinc⟩
  have hqr : φ.faceAt x = r := by
    apply (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1
    exact hface.trans hrface.symm
  have hproj : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin q) = projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.spin r) := by
    apply (φ.projectFace_eq_iff q r).2
    refine ⟨-γ, (physicalLattice n Θ₁ Θ₂).neg_mem hγ, ?_, ?_⟩
    · change q.val.1 = (q.val.1 + γ) + -γ
      simp [add_assoc]
    · rfl
  change projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) =
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin (φ.faceAt x))
  rw [hqr]
  exact hproj

/-- Any footprint tile touching a reference triangle is the unique matching tile at that
triangle. This converts the source's `25 |A|` bound into the fixed-tile overlap estimate. -/
private theorem hmsosPatternTile_eq_faceAt {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (t : PeriodicTile n Θ₁ Θ₂) (ht : t ∈ periodicFootprintPattern φ D)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hv : v = t.1 ∨
      v = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2) :
    t = projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v))) := by
  have ht' : t ∈ periodicFootprintTiles φ D := by
    simpa only [← periodicFootprintPattern_coe, Finset.mem_coe] using ht
  change ∃ q ∈ periodicFootprintFaces φ D,
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) = t at ht'
  obtain ⟨q, hq, rfl⟩ := ht'
  have hend := surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin q
  rcases hv with hv | hv
  · have hw : quotientHex (diagonalLattice n Θ₁ Θ₂)
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v) =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin q).1 := by
      calc
        _ = v := quotientHexRepresentative_spec _ _
        _ = (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)).1 := hv
        _ = quotientHex (diagonalLattice n Θ₁ Θ₂)
          (surfacePlaquetteEdge φ.spin q).1 := hend.1
    exact hmsosProjectedFace_eq_faceAt φ q v _ hw (Or.inl rfl)
  · have hw : quotientHex (diagonalLattice n Θ₁ Θ₂)
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v) =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (surfacePlaquetteEdge φ.spin q).2 := by
      calc
        _ = v := quotientHexRepresentative_spec _ _
        _ = quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
          (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)).1
          (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q)).2 := hv
        _ = quotientHex (diagonalLattice n Θ₁ Θ₂)
          (surfacePlaquetteEdge φ.spin q).2 := hend.2
    exact hmsosProjectedFace_eq_faceAt φ q v _ hw (Or.inr rfl)

private theorem hmsos_mem_quotientSupportComponentFinset
    (Q : FiniteTransverseQuotient) (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent)
    (x : TransverseQuotientSites Q) :
    x ∈ quotientSupportComponentFinset Q U c ↔
      ∃ hx : x ∈ U,
        (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hx⟩ = c := by
  classical
  simp [quotientSupportComponentFinset]

private theorem hmsos_componentFamily_pairwiseDisjoint
    (Q : FiniteTransverseQuotient) (U : Finset (TransverseQuotientSites Q)) :
    ∀ {A B : Finset (TransverseQuotientSites Q)},
      A ∈ quotientSupportComponentFamily Q U →
      B ∈ quotientSupportComponentFamily Q U → A ≠ B → Disjoint A B := by
  classical
  intro A B hA hB hAB
  apply Finset.disjoint_left.mpr
  intro x hxA hxB
  rcases (by simpa only [quotientSupportComponentFamily, Finset.mem_image] using hA)
    with ⟨c, -, rfl⟩
  rcases (by simpa only [quotientSupportComponentFamily, Finset.mem_image] using hB)
    with ⟨d, -, rfl⟩
  obtain ⟨hxU, hcx⟩ :=
    (hmsos_mem_quotientSupportComponentFinset Q U c x).mp hxA
  obtain ⟨hyU, hdy⟩ :=
    (hmsos_mem_quotientSupportComponentFinset Q U d x).mp hxB
  have hcd : c ≠ d := by
    intro h
    apply hAB
    simpa [h]
  have hcompEq :
      (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ =
        (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hyU⟩ := by
    congr 1
  exact hcd (hcx.symm.trans (hcompEq.trans hdy))

/-- The list carrier has at most twenty-five entries per reference triangle. The
component-to-triangle assignment is injective after adjoining its chosen triangle, and each
fiber is controlled by the fixed-tile footprint-overlap bound. -/
theorem hmsosDefectListRepresentative_card_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
    (hmsosDefectListRepresentative φ A σ).card ≤ 25 * A.card := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let U := quotientFiberDefectSupportFinset Q φ.quotientHeight σ
  let C := quotientSupportComponentFamily Q U
  let eligible := C.filter fun D =>
    ∃ t ∈ periodicFootprintPattern φ D,
      t.1 ∈ A ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ A
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (Finset (TransverseQuotientSites Q)) := inferInstance
  let fintypeEligible : Fintype ↥eligible := Fintype.ofFinite _
  letI : Fintype ↥eligible := fintypeEligible
  have hdisj : Pairwise (fun i j : ↥eligible => Disjoint i.1 j.1) := by
    intro i j hij
    have hne : i.1 ≠ j.1 := by
      intro heq
      apply hij
      exact Subtype.ext heq
    exact hmsos_componentFamily_pairwiseDisjoint Q U
      (Finset.mem_filter.mp i.2).1 (Finset.mem_filter.mp j.2).1 hne
  let selectedTile (i : ↥eligible) : PeriodicTile n Θ₁ Θ₂ :=
    Classical.choose (Finset.mem_filter.mp i.2).2
  have hselectedTile (i : ↥eligible) :
      selectedTile i ∈ periodicFootprintPattern φ i.1 ∧
        ((selectedTile i).1 ∈ A ∨
          quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
            (selectedTile i).1 (selectedTile i).2 ∈ A) := by
    exact Classical.choose_spec (Finset.mem_filter.mp i.2).2
  let selectedVertex (i : ↥eligible) : ↥A :=
    if h : (selectedTile i).1 ∈ A then ⟨(selectedTile i).1, h⟩ else
      ⟨quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
        (selectedTile i).1 (selectedTile i).2,
        (hselectedTile i).2.resolve_left h⟩
  have hselectedEndpoint (i : ↥eligible) :
      (selectedVertex i).1 = (selectedTile i).1 ∨
        (selectedVertex i).1 = quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
          (selectedTile i).1 (selectedTile i).2 := by
    by_cases h : (selectedTile i).1 ∈ A
    · simp [selectedVertex, h]
    · simp [selectedVertex, h]
  let tileAt (v : ↥A) : PeriodicTile n Θ₁ Θ₂ :=
    projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) v.1)))
  have hfaceTile (i : ↥eligible) :
      tileAt (selectedVertex i) ∈ periodicFootprintPattern φ i.1 := by
    change projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (φ.faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂)
          (selectedVertex i).1))) ∈ periodicFootprintPattern φ i.1
    rw [← hmsosPatternTile_eq_faceAt φ i.1 (selectedTile i)
      (hselectedTile i).1 (selectedVertex i).1 (hselectedEndpoint i)]
    exact (hselectedTile i).1
  let Fiber (v : ↥A) := {i : ↥eligible // selectedVertex i = v}
  letI (v : ↥A) : Fintype (Fiber v) := Fintype.ofFinite _
  have hfiberCard (v : ↥A) : Fintype.card (Fiber v) ≤ 25 := by
    let q := tileAt v
    let supportOfIndex : ↥eligible → Finset (TransverseTorus n Θ₁ Θ₂) :=
      fun i => i.1
    let fixed : Finset (↥eligible) := Finset.univ.filter fun i =>
      q ∈ periodicFootprintPattern φ (supportOfIndex i)
    let f : Fiber v → ↥fixed := fun i => ⟨i.1, by
      have h := hfaceTile i.1
      have hq : q = tileAt (selectedVertex i.1) := by
        dsimp [q]
        exact congrArg tileAt i.2.symm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hq] at h
      simpa [supportOfIndex] using h⟩
    have hf : Function.Injective f := by
      intro i j hij
      have hval : i.1 = j.1 := by
        simpa [f] using congrArg (fun z : ↥fixed => z.1) hij
      apply Subtype.ext
      exact hval
    have hle : Fintype.card (Fiber v) ≤ Fintype.card ↥fixed :=
      Fintype.card_le_of_injective f hf
    have hfixed : Fintype.card ↥fixed = fixed.card := Fintype.card_coe fixed
    have hOverlap : (Finset.univ.filter fun j : ↥eligible =>
        q ∈ periodicFootprintPattern φ (supportOfIndex j)).card ≤ 25 :=
      periodicFootprintPattern_overlap φ supportOfIndex hdisj q
    have hfixedEq : fixed = Finset.univ.filter (fun j : ↥eligible =>
        q ∈ periodicFootprintPattern φ (supportOfIndex j)) := by
      ext j
      simp [fixed]
    have hfixed' : Fintype.card ↥fixed ≤ 25 := by
      calc
        Fintype.card ↥fixed = fixed.card := hfixed
        _ = (Finset.univ.filter (fun j : ↥eligible =>
            q ∈ periodicFootprintPattern φ (supportOfIndex j))).card :=
              congrArg Finset.card hfixedEq
        _ ≤ 25 := hOverlap
    exact hle.trans hfixed'
  let f : ↥eligible → Σ v : ↥A, Fiber v := fun i =>
    ⟨selectedVertex i, ⟨i, rfl⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hsecond := congrArg (fun z : Σ v : ↥A, Fiber v => z.2.1) hij
    exact hsecond
  have hIcard : Fintype.card ↥eligible = eligible.card := Fintype.card_coe eligible
  calc
    (hmsosDefectListRepresentative φ A σ).card ≤ eligible.card := Finset.card_image_le
    _ = Fintype.card ↥eligible := hIcard.symm
    _ ≤ Fintype.card (Σ v : ↥A, Fiber v) := Fintype.card_le_of_injective f hf
    _ = ∑ v : ↥A, Fintype.card (Fiber v) := Fintype.card_sigma
    _ ≤ ∑ _v : ↥A, 25 := Finset.sum_le_sum fun v _ => hfiberCard v
    _ = 25 * A.card := by simp [Nat.mul_comm]

/-- A defect activity is determined by the reference heights on the neighborhood of its
footprint. This is the local replacement theorem for the exact HMSOS gas activity
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosConditionalLocality_activity_eq_of_localHeight {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (K : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
        ψ.height (x + (K, K)) = φ.height x + K) :
    periodicHmsosDefectActivity φ β D =
      periodicHmsosDefectActivity ψ β (periodicLocalitySupportTranslation K D) :=
  periodicHmsosDefectActivity_eq_of_localHeight β φ ψ K D hheight

/-- A truncated configuration is a state of the exact periodic HMSOS gas for which every
present defect has footprint inside the radius-`r` reference ball. -/
def HmsosRadiusTruncatedState {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) : Prop :=
  HMSOSLocalMonotonicity σ.1 ∧
    ∀ D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ),
      hmsosFootprintContainedInBall φ D o r

/-- The transverse coordinate monotonicity conditions follow from the three-dimensional
monotonicity of a sorted HMSOS spin. -/
theorem hmsos_antitone_of_monotone3 {σ : Cube → Bool}
    (hmono : Monotone3 σ) (i : Fin 3) : AntitoneIn i σ := by
  intro c
  change σ (stepCube c i) ≤ σ c
  cases hnext : σ (stepCube c i) with
  | false => simp
  | true =>
      have hprev := hmono (stepCube c i) i hnext
      have hcoord : stepCube c i - TiltedIsing.unitVec i = c := by
        fin_cases i <;>
          simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec] <;> ext <;> simp
      rw [hcoord] at hprev
      simp [hnext, hprev]

/-- States of the radius-truncated gas, retaining the cutoff as an actual carrier predicate. -/
abbrev HmsosRadiusTruncatedStateSpace {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) :=
  {σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
    HmsosRadiusTruncatedState φ o r σ}

/-- Boltzmann weight on a state in the truncated carrier. -/
noncomputable def hmsosRadiusTruncatedStateWeight {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (s : HmsosRadiusTruncatedStateSpace φ o r) : ENNReal :=
  ENNReal.ofReal (quotientFiberBoltzmannWeight β
    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.val)

/-- The truncated-state partition sum is positive and finite whenever the complete periodic
fiber has a summable Boltzmann weight. -/
theorem hmsosRadiusTruncatedStateWeight_normalizer_good {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight)) :
    ((∑' s : HmsosRadiusTruncatedStateSpace φ o r,
      hmsosRadiusTruncatedStateWeight β φ o r s) ≠ 0) ∧
    ((∑' s : HmsosRadiusTruncatedStateSpace φ o r,
      hmsosRadiusTruncatedStateWeight β φ o r s) ≠ ⊤) := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let w := hmsosRadiusTruncatedStateWeight β φ o r
  let f : QuotientOneStepFiber Q φ.quotientHeight → NNReal := fun σ =>
    ⟨quotientFiberBoltzmannWeight β Q φ.quotientHeight σ,
      (quotientFiberBoltzmannWeight_pos β Q φ.quotientHeight σ).le⟩
  obtain ⟨β₀, hβ₀, hs⟩ := hβ
  have hreal : Summable (fun σ => (f σ : ℝ)) := by
    apply (show (fun σ => (f σ : ℝ)) =
      quotientFiberBoltzmannWeight β Q φ.quotientHeight from ?_) ▸ hs
    funext σ
    rfl
  have htopFull : (∑' σ, (f σ : ENNReal)) ≠ ⊤ :=
    (ENNReal.tsum_coe_ne_top_iff_summable_coe).2 hreal
  have hweight_eq (s : HmsosRadiusTruncatedStateSpace φ o r) :
      w s = (f s.val : ENNReal) := by
    change ENNReal.ofReal (quotientFiberBoltzmannWeight β Q φ.quotientHeight s.val) = _
    rw [ENNReal.ofReal_eq_coe_nnreal
      (quotientFiberBoltzmannWeight_pos β Q φ.quotientHeight s.val).le]
    rfl
  have hsum_le : (∑' s : HmsosRadiusTruncatedStateSpace φ o r, w s) ≤
      ∑' σ, (f σ : ENNReal) := by
    calc
      _ = ∑' s : HmsosRadiusTruncatedStateSpace φ o r, (f s.val : ENNReal) := by
        apply tsum_congr
        exact hweight_eq
      _ = ∑' σ, if HmsosRadiusTruncatedState φ o r σ then (f σ : ENNReal) else 0 := by
        let S : Set (QuotientOneStepFiber Q φ.quotientHeight) :=
          {σ | HmsosRadiusTruncatedState φ o r σ}
        change (∑' s : S, (f s.1 : ENNReal)) = _
        rw [tsum_subtype S (fun σ => (f σ : ENNReal))]
        rfl
      _ ≤ ∑' σ, (f σ : ENNReal) := ENNReal.tsum_le_tsum fun σ => by
        split_ifs <;> simp
  have htop : (∑' s : HmsosRadiusTruncatedStateSpace φ o r, w s) ≠ ⊤ :=
    ne_top_of_le_ne_top htopFull hsum_le
  let σ₀ := quotientGraphFiberState Q φ.quotientHeight
  have hmono : HMSOSLocalMonotonicity σ₀.1 := by
    have hσ₀ : σ₀.1 = φ.sortSpin := by
      simpa [σ₀, quotientGraphFiberState] using φ.quotientHeight_spin
    rw [hσ₀]
    exact ⟨hmsos_antitone_of_monotone3 φ.sortSpin_monotone 0,
      hmsos_antitone_of_monotone3 φ.sortSpin_monotone 1⟩
  have hstate : HmsosRadiusTruncatedState φ o r σ₀ := by
    refine ⟨hmono, ?_⟩
    intro D hD
    have hsupport : quotientFiberDefectSupportFinset Q φ.quotientHeight σ₀ = ∅ := by
      ext v
      simp [σ₀, quotientFiberDefectSupportFinset, quotientFiberDefectSupport,
        quotientGraphFiberState, PlaneDiffSupport]
    have hfamily : quotientSupportComponentFamily Q ∅ = ∅ := by
      simp [quotientSupportComponentFamily, quotientSupportComponentFinset]
    rw [hsupport, hfamily] at hD
    simp at hD
  let s₀ : HmsosRadiusTruncatedStateSpace φ o r := ⟨σ₀, hstate⟩
  have hwpos : 0 < w s₀ := by
    change 0 < ENNReal.ofReal (quotientFiberBoltzmannWeight β Q φ.quotientHeight σ₀)
    exact ENNReal.ofReal_pos.mpr (quotientFiberBoltzmannWeight_pos β Q φ.quotientHeight σ₀)
  have hle := ENNReal.le_tsum (f := w) s₀
  exact ⟨ne_of_gt (hwpos.trans_le hle), htop⟩

/-- The actual truncated gas as a probability law on precisely the radius-truncated fiber states. -/
noncomputable def hmsosRadiusTruncatedStatePMF_of_summable {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight)) :
    PMF (HmsosRadiusTruncatedStateSpace φ o r) := by
  let hsum := hmsosRadiusTruncatedStateWeight_normalizer_good β φ o r hβ
  exact PMF.normalize (hmsosRadiusTruncatedStateWeight β φ o r) hsum.1 hsum.2

/-- The complete-fiber Boltzmann weight, including the two transverse HMSOS monotonicity
constraints of the physical carrier (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosCompleteGasWeight {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) : ENNReal :=
  if HMSOSLocalMonotonicity σ.1 then
    ENNReal.ofReal (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ)
  else 0

/-- The absolute high-temperature threshold supplied by the complete periodic-fiber
summability theorem. -/
noncomputable def hmsosConditionalLocalityBetaThreshold : ℝ :=
  Classical.choose quotientFiberBoltzmannWeight_summable

/-- Above the source high-temperature threshold, the complete periodic fiber has finite
partition function at every reference height. -/
theorem hmsosConditionalLocalityWeightSummable_of_largeBeta {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β) :
    Summable (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight) := by
  exact (Classical.choose_spec quotientFiberBoltzmannWeight_summable) β
    (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight hβ

/-- The exact gas conditioned to defects with footprints in `B(o,r)`, as an actual PMF on the
quotient fiber. The normalization is the hard-core gas normalization from
`sec:interaction-cost#gas-setup`; `lem:polymer-factorization` identifies its support marginal
with the compatible support gas. -/
noncomputable def hmsosRadiusTruncatedGasPMF_of_summable {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight)) :
    PMF (QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) := by
  classical
  let w : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight → ENNReal :=
    fun σ => if HmsosRadiusTruncatedState φ o r σ then
      hmsosCompleteGasWeight β φ σ else 0
  have hsum : (∑' σ, w σ) ≠ ⊤ := by
    obtain ⟨β₀, hβ₀, hs⟩ := hβ
    let f : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight → NNReal :=
      fun σ => ⟨quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ,
        (quotientFiberBoltzmannWeight_pos β (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ).le⟩
    have hreal : Summable (fun σ => (f σ : ℝ)) := by
      apply (show (fun σ => (f σ : ℝ)) =
        quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight from ?_) ▸ hs
      funext σ
      rfl
    have htop : (∑' σ, (f σ : ENNReal)) ≠ ⊤ :=
      (ENNReal.tsum_coe_ne_top_iff_summable_coe).2 hreal
    have hle : ∀ σ, w σ ≤ (f σ : ENNReal) := by
      intro σ
      simp only [w, hmsosCompleteGasWeight]
      split_ifs with hstate hmono
      · rw [ENNReal.ofReal_eq_coe_nnreal
          (quotientFiberBoltzmannWeight_pos β (periodicFootprintQuotient n Θ₁ Θ₂)
            φ.quotientHeight σ).le]
        exact le_rfl
      · simp [f]
      · simp [f]
    have hsumle := ENNReal.tsum_le_tsum hle
    exact ne_top_of_le_ne_top htop hsumle
  have hsum_pos : (∑' σ, w σ) ≠ 0 := by
    let σ₀ := quotientGraphFiberState (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight
    have hmono : HMSOSLocalMonotonicity σ₀.1 := by
      have hσ₀ : σ₀.1 = φ.sortSpin := by
        simpa [σ₀, quotientGraphFiberState] using φ.quotientHeight_spin
      rw [hσ₀]
      exact ⟨hmsos_antitone_of_monotone3 φ.sortSpin_monotone 0,
        hmsos_antitone_of_monotone3 φ.sortSpin_monotone 1⟩
    have hstate : HmsosRadiusTruncatedState φ o r σ₀ := by
      refine ⟨hmono, ?_⟩
      intro D hD
      have hsupport : quotientFiberDefectSupportFinset
          (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ₀ = ∅ := by
        ext v
        simp [σ₀, quotientFiberDefectSupportFinset, quotientFiberDefectSupport,
          quotientGraphFiberState, PlaneDiffSupport]
      have hfamily : quotientSupportComponentFamily
          (periodicFootprintQuotient n Θ₁ Θ₂) ∅ = ∅ := by
        classical
        simp [quotientSupportComponentFamily, quotientSupportComponentFinset]
      rw [hsupport, hfamily] at hD
      simp at hD
    have hwpos : 0 < w σ₀ := by
      have hw : w σ₀ = ENNReal.ofReal (quotientFiberBoltzmannWeight β
          (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ₀) := by
        simp [w, hmsosCompleteGasWeight, hstate, hmono]
      rw [hw]
      exact ENNReal.ofReal_pos.mpr
        (quotientFiberBoltzmannWeight_pos β (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ₀)
    have hle := ENNReal.le_tsum (f := w) σ₀
    exact ne_of_gt (hwpos.trans_le hle)
  exact PMF.normalize w hsum_pos hsum

/-- `K_{A,r}`: the law of `D_A` under the gas restricted to defects whose footprints lie in
`B(o,r)`. -/
noncomputable def hmsosConditionalLocalityKernel_of_summable {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight)) :
    PMF (HmsosLocalDefectList n Θ₁ Θ₂) :=
  (hmsosRadiusTruncatedStatePMF_of_summable β φ o r hβ).map
    (fun s => hmsosDefectList φ A s.val)

/-- Source kernel-setup carrier: local defect lists, their radius-truncated gas law, and the
finite local window used by the footprint dependence argument (§6.3.1 [`sec:hmsos-reconstruction`]). -/
structure HmsosConditionalLocalityKernelSetup (n Θ₁ Θ₂ : ℕ+)
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) where
  windowInsideHalfBall : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
    hmsosReferenceBall o (r / 2)
  defectCount : ∀ σ : QuotientOneStepFiber
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight,
    (hmsosDefectListRepresentative φ A σ).card ≤ 25 * A.card
  largeTemperature : ∃ β₀ : ℝ, β₀ ≤ β ∧
    Summable (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight)
  truncatedGas : PMF (HmsosRadiusTruncatedStateSpace φ o r)
  truncatedGas_eq : truncatedGas =
    hmsosRadiusTruncatedStatePMF_of_summable β φ o r largeTemperature
  defects : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight →
    HmsosLocalDefectList n Θ₁ Θ₂
  defects_eq : defects = hmsosDefectList φ A
  kernel : PMF (HmsosLocalDefectList n Θ₁ Θ₂)
  kernel_eq : kernel =
    hmsosConditionalLocalityKernel_of_summable β φ A o r largeTemperature

/-- The source kernel-setup declaration: for a finite window in the half-radius ball and
temperature above the absolute complete-fiber threshold, package the defect list, restricted
gas, and its image law (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosConditionalLocality_kernelCarrier_of_largeBeta {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2)) :
    HmsosConditionalLocalityKernelSetup n Θ₁ Θ₂ β φ A o r := by
  let hgas := hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ
  refine {
    windowInsideHalfBall := hA
    defectCount := hmsosDefectListRepresentative_card_le φ A
    largeTemperature := ⟨hmsosConditionalLocalityBetaThreshold, hβ, hgas⟩
    truncatedGas := hmsosRadiusTruncatedStatePMF_of_summable β φ o r
      ⟨hmsosConditionalLocalityBetaThreshold, hβ, hgas⟩
    truncatedGas_eq := rfl
    defects := hmsosDefectList φ A
    defects_eq := rfl
    kernel := hmsosConditionalLocalityKernel_of_summable β φ A o r
      ⟨hmsosConditionalLocalityBetaThreshold, hβ, hgas⟩
    kernel_eq := rfl }

end TiltedIsing.Impl.Hmsos

end

/-!
## Kernel-setup carrier for Proposition 6.16 [`prop:hmsos-conditional-locality`]

Lean declaration, verbatim:

```lean
noncomputable def hmsosConditionalLocality_kernelCarrier_of_largeBeta {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2)) :
    HmsosConditionalLocalityKernelSetup n Θ₁ Θ₂ β φ A o r
```

* Reference surface `h`: `φ`.
* Finite reference-triangle window and half-ball condition: `A` and `hA`.
* Radius and high-temperature regime: `r` and `hβ`; the threshold is chosen from the
  complete-fiber summability theorem.
* `D_A` with full isolated spin changes: the `defects` field is `hmsosDefectList φ A`.
  Its actual range is countable by `hmsosDefectList_countable`.
* At most `25|A|` entries: the `defectCount` field, proved by
  `hmsosDefectListRepresentative_card_le` using the component-to-triangle assignment and
  `periodicFootprintPattern_overlap`.
* Common diagonal lift: the list carrier is the quotient by `hmsosDefectListSetoid`; its
  relation translates every mark by the same amount.
* Restricted gas `π_h^(r)`: `truncatedGas` is constrained by
  `truncatedGas_eq` to equal the normalized quotient-fiber PMF
  `hmsosRadiusTruncatedStatePMF_of_summable` with the footprint-ball cutoff.
* Full marked defect list `D_A`: `defects` is constrained by `defects_eq` to equal
  `hmsosDefectList φ A`, whose atom stores the support and full cube-wise spin change.
* `K_{A,r}`: `kernel` is constrained by `kernel_eq` to equal the image law of `defects`
  under `truncatedGas`.
* Individual activity locality: `hmsosConditionalLocality_activity_eq_of_localHeight` applies the
  local-height activity theorem.
* Dependence on data in `B(o,r+C)`: the companion source declaration
  `hmsosConditionalLocality_kernelSetup` in a module not included in this release compares two carriers.
  Its mask paste is a weight-preserving equivalence of the complete radius-truncated state
  spaces; the defect-list identity preserves all marks, and
  `normalizedMarkedLaw_map_eq_of_equiv` reindexes the normalized image laws.
* Fiber geometry for the paste: `ConditionalLocalityGeometry.lean` proves footprint containment
  in the reference mask and local fiber membership for the three constraints of
  `QuotientOneStepFiber` (quotient periodicity, no bubbles, and the per-column charge equation).

-/
