-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalNestedAnchor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedWindows
import Mathlib.Tactic

/-! # The retained window cut by a position predicate, and the length inequalities on it

For a position predicate `Ω` the retained window `uvPlaneCellWindow full Ω` keeps all the carry,
self and branching data of `full` and those internal tuples all of whose positions satisfy `Ω`.
A nested address lies outside this window precisely when some internal position violates `Ω`.
For a nonzero datum address with a fast child every position, internal or external, lies within
the length of the address of the anchor set (`…NestedAnchor`); hence, if `Ω` fails only at
distance at least `R` from the anchor set, every omitted nonzero address has length at least `R`
(`hlong`) and at least the distance of each output from the anchor set (`hdist`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The retained window: all data of `full`, and the internal tuples of `full` all of whose
positions satisfy `Ω`. -/
@[expose] noncomputable def uvPlaneCellWindow (full : PhysicalT3PlaneShellCutoff) (Ω : Pt → Prop) :
    PhysicalT3PlaneShellCutoff where
  self := full.self
  branch := full.branch
  scalar := full.scalar
  internal := fun q => (full.internal q).filter fun z => ∀ k, Ω (z k).2

theorem uvPlaneCellWindow_self_subset (full : PhysicalT3PlaneShellCutoff) (Ω : Pt → Prop) :
    (uvPlaneCellWindow full Ω).self ⊆ full.self := Finset.Subset.refl _

theorem uvPlaneCellWindow_branch_subset (full : PhysicalT3PlaneShellCutoff) (Ω : Pt → Prop) :
    (uvPlaneCellWindow full Ω).branch ⊆ full.branch := Finset.Subset.refl _

theorem uvPlaneCellWindow_internal_subset (full : PhysicalT3PlaneShellCutoff) (Ω : Pt → Prop)
    (q : ℕ) : (uvPlaneCellWindow full Ω).internal q ⊆ full.internal q :=
  Finset.filter_subset _ _

/-- A datum address outside the cell window has an internal position violating `Ω`. -/
theorem uvPlaneDatumAddress_exists_not_omega {full : PhysicalT3PlaneShellCutoff} (Ω : Pt → Prop)
    {s : ℕ} {dd : JetKernelOneStepColorDatum (s + 1)} {H : Type*}
    (a : UVPlaneDatumAddress full dd H)
    (hn : ¬ a.1.2.2.1.val ∈ (uvPlaneCellWindow full Ω).internal dd.pairs) :
    ∃ k, ¬ Ω ((a.1.2.2.1.val k).2) := by
  by_contra hno
  push Not at hno
  exact hn (Finset.mem_filter.mpr ⟨a.1.2.2.1.property, hno⟩)

/-- Geometry of a nonzero datum address with a fast child: every output position and every
internal position is within the length of the address of the anchor set. -/
theorem uvPlaneDatumAddress_geometry
    {F : PhysicalT3PlaneShellCutoff} {s : ℕ} {dd : JetKernelOneStepColorDatum (s + 1)}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {b : ℕ}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (row : UVPlaneFastRawAddress A O b → SourceWord → (n : ℕ) → (Fin n → JetLeg) →
      (Fin n → Pt) → ℂ)
    (sites : ℕ ≃ HexCoord) (Y : Finset Pt) (hY : Y.Nonempty)
    (hinl : ∀ (u : Unit) w m α x, row (Sum.inl u) w m α x ≠ 0 → ∀ i j, x i = x j)
    (hinr : ∀ c w m α x, row (Sum.inr c) w m α x ≠ 0 → ∀ t,
      uvPlaneAnchorDist Y hY (x t) ≤
        UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites (Sum.inr c))
    (out : Fin 4 → JetLeg × Pt) (a : UVPlaneDatumAddress F dd (UVPlaneFastRawAddress A O b))
    (hw : a.weight g row out ≠ 0) (hfast : ∃ i c, a.2 i = Sum.inr c) :
    (∀ pin : Fin 4, uvPlaneAnchorDist Y hY (out pin).2 ≤
      a.length (UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites)) ∧
    ∀ k : Fin (dd.pairs + dd.pairs), uvPlaneAnchorDist Y hY ((a.1.2.2.1.val k).2) ≤
      a.length (UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites) := by
  obtain ⟨he, hσ⟩ := uvPlaneDatumAddress_slot_anchor_le_length g row sites Y hY hinl hinr out a hw
    hfast
  constructor
  · intro pin
    let j : Fin dd.external := a.1.2.1.symm (Fin.cast he.symm pin)
    have h1 := hσ (Fin.natAdd (dd.pairs + dd.pairs) j)
    have h2 : (physicalT3PlaneOccurrences (a := dd.family) (word := [])
        (S := F.internal dd.pairs) (Prod.fst ∘ out ∘ Fin.cast he) (Prod.snd ∘ out ∘ Fin.cast he)
        a.1 (Fin.natAdd (dd.pairs + dd.pairs) j)).2 = (out pin).2 := by
      show (Fin.append (a.1.2.2.1.val) (fun i => (((Prod.fst ∘ out ∘ Fin.cast he) ∘ a.1.2.1) i,
        ((Prod.snd ∘ out ∘ Fin.cast he) ∘ a.1.2.1) i))
        (Fin.natAdd (dd.pairs + dd.pairs) j)).2 = _
      rw [Fin.append_right]
      simp [j]
    exact (congrArg (uvPlaneAnchorDist Y hY) h2).symm.le.trans h1
  · intro k
    have h1 := hσ (Fin.castAdd dd.external k)
    have h2 : (physicalT3PlaneOccurrences (a := dd.family) (word := [])
        (S := F.internal dd.pairs) (Prod.fst ∘ out ∘ Fin.cast he) (Prod.snd ∘ out ∘ Fin.cast he)
        a.1 (Fin.castAdd dd.external k)).2 = (a.1.2.2.1.val k).2 := by
      show (Fin.append (a.1.2.2.1.val) (fun i => (((Prod.fst ∘ out ∘ Fin.cast he) ∘ a.1.2.1) i,
        ((Prod.snd ∘ out ∘ Fin.cast he) ∘ a.1.2.1) i))
        (Fin.castAdd dd.external k)).2 = _
      rw [Fin.append_left]
    exact (congrArg (uvPlaneAnchorDist Y hY) h2).symm.le.trans h1

/-- A tagged monomial has positive fast degree when some tag of the fast children occurs. -/
@[expose] def uvPlaneFastDegreePos {ι : Type*} (ν : Option ι →₀ ℕ) : Prop :=
  ∃ j : ι, ν (some j) ≠ 0

/-- A datum address whose multidegree has positive fast degree has a fast child. -/
theorem uvPlaneDatumAddress_hasFast_of_degree {ι : Type*} [DecidableEq ι]
    {F : PhysicalT3PlaneShellCutoff} {s : ℕ} {dd : JetKernelOneStepColorDatum (s + 1)}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {b : ℕ}
    (tag : TorusFirstTreesPlanarInput → ι)
    (a : UVPlaneDatumAddress F dd (UVPlaneFastRawAddress A O b))
    (hP : uvPlaneFastDegreePos (∑ i, UVPlaneFastRawAddress.multidegree tag (a.2 i))) :
    ∃ i c, a.2 i = Sum.inr c := by
  by_contra hno
  push Not at hno
  obtain ⟨j, hj⟩ := hP
  apply hj
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rcases hai : a.2 i with u | c
  · simp [UVPlaneFastRawAddress.multidegree]
  · exact absurd hai (hno i c)

/-- The length inequalities on the cell window. A nested address outside the window, with positive
fast degree and nonzero weight, has length at least `R` and at least the distance of each output
from the anchor set, when `Ω` fails only at distance at least `R` from the anchor set. -/
theorem uvPlaneNested_length_of_not_inWindow
    {ι : Type*} [DecidableEq ι] {p : Fin 2 → ℝ × ℝ} {full : PhysicalT3PlaneShellCutoff}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {b : ℕ}
    (g : JetKernelOneStepPairingData p) (tag : TorusFirstTreesPlanarInput → ι)
    (row : UVPlaneFastRawAddress A O b → SourceWord → (n : ℕ) → (Fin n → JetLeg) →
      (Fin n → Pt) → ℂ)
    (sites : ℕ ≃ HexCoord) (Y : Finset Pt) (hY : Y.Nonempty)
    (hinl : ∀ (u : Unit) w m α x, row (Sum.inl u) w m α x ≠ 0 → ∀ i j, x i = x j)
    (hinr : ∀ c w m α x, row (Sum.inr c) w m α x ≠ 0 → ∀ t,
      uvPlaneAnchorDist Y hY (x t) ≤
        UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites (Sum.inr c))
    (Ω : Pt → Prop) (R : ℝ) (hΩ : ∀ q, ¬ Ω q → R ≤ uvPlaneAnchorDist Y hY q)
    (out : Fin 4 → JetLeg × Pt)
    (h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A O b))
    (hnot : ¬ h.inWindow (uvPlaneCellWindow full Ω))
    (hP : uvPlaneFastDegreePos (h.multidegree (UVPlaneFastRawAddress.multidegree tag)))
    (hw : h.weight g row out (fun _ _ => 1) ≠ 0) :
    R ≤ h.length (UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites) ∧
      ∀ pin : Fin 4, uvPlaneAnchorDist Y hY (out pin).2 ≤
        h.length (UVPlaneFastRawAddress.length (P := A) (O := O) (d := b) sites) := by
  rcases h with hh | ⟨d, a⟩ | ⟨d, a⟩
  · exact absurd trivial hnot
  · have hnot' : ¬ a.1.2.2.1.val ∈ (uvPlaneCellWindow full Ω).internal d.val.datum.pairs :=
      fun hin => hnot ⟨d.property, hin⟩
    obtain ⟨k, hk⟩ := uvPlaneDatumAddress_exists_not_omega Ω a hnot'
    have hw' : a.weight g.value row out ≠ 0 := by
      intro h0
      apply hw
      simp [UVPlaneQuartetNestedAddress.weight, h0]
    have hfast := uvPlaneDatumAddress_hasFast_of_degree tag a hP
    obtain ⟨h1, h2⟩ := uvPlaneDatumAddress_geometry g.value row sites Y hY hinl hinr out a hw' hfast
    exact ⟨(hΩ _ hk).trans (h2 k), h1⟩
  · have hnot' : ¬ a.1.2.2.1.val ∈ (uvPlaneCellWindow full Ω).internal d.val.2.pairs :=
      fun hin => hnot ⟨d.property, hin⟩
    obtain ⟨k, hk⟩ := uvPlaneDatumAddress_exists_not_omega Ω a hnot'
    have hw' : a.weight g.value row out ≠ 0 := by
      intro h0
      apply hw
      simp [UVPlaneQuartetNestedAddress.weight, h0]
    have hfast := uvPlaneDatumAddress_hasFast_of_degree tag a hP
    obtain ⟨h1, h2⟩ := uvPlaneDatumAddress_geometry g.value row sites Y hY hinl hinr out a hw' hfast
    exact ⟨(hΩ _ hk).trans (h2 k), h1⟩

end TiltedIsing.Impl.RG.Packet3
