-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPeriodicMarks
public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarPhysicalActivity
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityPlanarKernelIdentification
public import TiltedIsing.Impl.Sos.SmallLocalityEnergy
public import TiltedIsing.Impl.Lozenge.TorusBounds
public import TiltedIsing.Impl.Lozenge.TorusSetting
public import TiltedIsing.Impl.Tetris.ActivitiesBudgetArrows

/-! # Native planar restricted gas and kernel identification

§6.3.1 [`sec:hmsos-reconstruction`], with the canonical quotient interpretation 
and the graph-ball convention permitted. The plane kernel is the
normalized sum of the actual finite compatible defect families, with
their full isolated physical bond excess. No torus realization is part
of a planar state or a weight.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos
open scoped Classical ENNReal BigOperators
noncomputable section

instance : MeasurableSpace HmsosPlanarCommonList := ⊤

/-- The actual plane radius-r restriction of the allowed family. -/
abbrev HmsosPlanarRadiusGasState (φ : PlanarFootprintReference) (o : HexVertex) (r : ℕ) :=
  {F : Finset HmsosPlanarDefectMark //
    (∀ d ∈ F, HmsosPlanarMarkAdmissible φ d) ∧
    (∀ d ∈ F, ∀ e ∈ F, d ≠ e → ¬ footprintIncompatible d.1 e.1) ∧
    ∀ d ∈ F, ∀ t ∈ footprintStackPattern φ.spin d.1,
      t.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ t.2 ∈ honeycomb.ball o (r : ℕ∞)}

/-- The full isolated bond excess of a finite changed-cube mark. The
relative bond weight has finite support because the change set is finite. -/
def hmsosPlanarMarkExcess (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark) : ℤ :=
  ∑' b : Bond, sosLocalityBondWeight (hmsosPlanarMarkedSpin φ d) φ.spin b

/-- A direction-labelled physical bond meets a planar support if one endpoint projects to a
support square (§6.3.1 [`sec:hmsos-reconstruction`]). -/
def hmsosPlanarBondMeetsSupport (S : Finset Square) (b : Bond) : Prop :=
  squareOfCube b.1 ∈ S ∨ squareOfCube (b.1 + TiltedIsing.unitVec b.2) ∈ S

/-- A mark changes no cube over a square outside its complete support. -/
private theorem hmsosPlanarMark_eq_reference_of_square_not_mem
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hadm : HmsosPlanarMarkAdmissible φ d) {c : Cube}
    (hc : squareOfCube c ∉ d.1) : hmsosPlanarMarkedSpin φ d c = φ.spin c := by
  have hnot : c ∉ d.2 := by
    intro hmem
    apply hc
    rw [← hadm.2.2.1]
    exact Finset.mem_image.mpr ⟨c, hmem, rfl⟩
  simp [hmsosPlanarMarkedSpin, hnot]

/-- (a) The full physical-bond excess is supported on bonds meeting the defect support; bonds
disjoint from it have identical endpoint spins before and after the mark. This is the first of the
three per-mark bond identities (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarMarkExcess_eq_sum_bonds_meeting_support
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hadm : HmsosPlanarMarkAdmissible φ d) :
    hmsosPlanarMarkExcess φ d =
      ∑' b : {b : Bond // hmsosPlanarBondMeetsSupport d.1 b},
        sosLocalityBondWeight (hmsosPlanarMarkedSpin φ d) φ.spin b.1 := by
  classical
  let f : Bond → ℤ := fun b =>
    sosLocalityBondWeight (hmsosPlanarMarkedSpin φ d) φ.spin b
  let M : Set Bond := {b | hmsosPlanarBondMeetsSupport d.1 b}
  have hsupport : Function.support f ⊆ M := by
    intro b hb
    change f b ≠ 0 at hb
    by_contra hnot
    have hbase : squareOfCube b.1 ∉ d.1 := by
      intro hmem
      exact hnot (Or.inl hmem)
    have htip : squareOfCube (b.1 + TiltedIsing.unitVec b.2) ∉ d.1 := by
      intro hmem
      exact hnot (Or.inr hmem)
    have h0 := hmsosPlanarMark_eq_reference_of_square_not_mem φ d hadm hbase
    have h1 := hmsosPlanarMark_eq_reference_of_square_not_mem φ d hadm htip
    apply hb
    simp [f, sosLocalityBondWeight, h0, h1]
  change (∑' b : Bond, f b) = ∑' b : {b : Bond // b ∈ M}, f b.1
  rw [(tsum_subtype_eq_of_support_subset (f := f) (s := M) hsupport).symm]

/-- A direction-labelled bond contributes to the finite column energy exactly when its vertical
column is in `S`, or when a horizontal bond has an endpoint in `S`. The convention matches the
dot-and-arrow carriers in `interfaceEnergyOn` (§2.2 [`sec:enumeration`]). -/
def hmsosPlanarBondInEnergyRegion (S : Finset Square) (b : Bond) : Prop :=
  if b.2 = 2 then squareOfCube b.1 ∈ S else
    squareOfCube b.1 ∈ S ∨ squareOfCube (b.1 + TiltedIsing.unitVec b.2) ∈ S

private theorem hmsosPlanar_sqAdj_four {x y : Square} (h : SqAdj x y) :
    (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨
      (x.1 = y.1 + 1 ∧ x.2 = y.2) ∨
      (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
      (x.1 = y.1 ∧ x.2 = y.2 + 1) := by
  simp only [SqAdj] at h
  omega

private theorem hmsosPlanar_squareNeighbor_of_sqAdj {x y : Square}
    (h : SqAdj x y) : y ∈ squareNeighbors x ∧ x ∈ squareNeighbors y := by
  rcases hmsosPlanar_sqAdj_four h with h | h | h | h <;>
    rcases h with ⟨h₁, h₂⟩ <;>
    simp [squareNeighbors, h₁, h₂, Prod.ext_iff]

/-- A directed arrow occurrence is a physical horizontal disagreement bond. -/
private theorem hmsosPlanarArrowOccurrence_bondDisagreement
    (σ : Cube → Bool) (e : Square × Square) (z : ℤ)
    (he : SqAdj e.1 e.2) (hz : z ∈ arrowLevels σ e.1 e.2) :
    IsReferencePlaquette σ (budgetArrowBond e z) := by
  have hlevels : column σ e.1 z = false ∧ column σ e.2 z = true := by
    simpa [arrowLevels] using hz
  rcases e with ⟨⟨x, y⟩, ⟨u, v⟩⟩
  have hlevels' : σ (x, y, z) = false ∧ σ (u, v, z) = true := by
    simpa [column, fiber, setCubeCoord] using hlevels
  have hfour : (v = y ∧ u = x + 1) ∨ (v = y ∧ x = u + 1) ∨
      (u = x ∧ v = y + 1) ∨ (u = x ∧ y = v + 1) :=
    by simp only [SqAdj] at he; omega
  rcases hfour with hxy | hxy | hxy | hxy <;>
    rcases hxy with ⟨h₁, h₂⟩ <;>
    simp_all [IsReferencePlaquette, budgetArrowBond, TiltedIsing.unitVec,
      Prod.add_def]

/-- `budgetArrowBond` is never vertical when its square arguments are adjacent. -/
private theorem hmsosPlanarArrowBond_direction_ne_two
    (e : Square × Square) (z : ℤ) (he : SqAdj e.1 e.2) :
    (budgetArrowBond e z).2 ≠ 2 := by
  rcases hmsosPlanar_sqAdj_four he with h | h | h | h <;>
    rcases h with ⟨h₁, h₂⟩ <;>
    simp [budgetArrowBond, h₁, h₂]

/-- For a horizontal bond, its ordered reference endpoint squares recover the physical bond in
either direction. -/
private theorem hmsosPlanarBudgetArrowBond_eq_of_referenceSquares
    (b : Bond) (hb : b.2 ≠ 2) :
    budgetArrowBond (referenceBondSquares b) b.1.2.2 = b ∧
      budgetArrowBond ((referenceBondSquares b).2, (referenceBondSquares b).1)
        b.1.2.2 = b := by
  rcases b with ⟨⟨x, y, z⟩, i⟩
  fin_cases i <;> simp_all [budgetArrowBond, referenceBondSquares,
    TiltedIsing.unitVec, min_def, Prod.ext_iff]

/-- Equal arrow bonds from directed false-to-true occurrences have the same directed square
edge and level. The spin values determine the arrow orientation. -/
private theorem hmsosPlanarArrowBond_injective
    (σ : Cube → Bool) {e f : Square × Square} {z w : ℤ}
    (he : SqAdj e.1 e.2) (hf : SqAdj f.1 f.2)
    (hz : z ∈ arrowLevels σ e.1 e.2) (hw : w ∈ arrowLevels σ f.1 f.2)
    (hbond : budgetArrowBond e z = budgetArrowBond f w) : e = f ∧ z = w := by
  have hend := congrArg referenceBondSquares hbond
  have heEnds := budgetArrowBond_endpoints e z he
  have hfEnds := budgetArrowBond_endpoints f w hf
  have hzw : z = w := by
    have := congrArg (fun b : Bond => b.1.2.2) hbond
    exact this
  rcases heEnds with heEnds | heEnds <;>
    rcases hfEnds with hfEnds | hfEnds
  · have hedges : e = f := by rw [heEnds, hfEnds] at hend; exact hend
    exact ⟨hedges, hzw⟩
  · have hrev : e = (f.2, f.1) := by rw [heEnds, hfEnds] at hend; exact hend
    have hlevelsE : column σ e.1 z = false ∧ column σ e.2 z = true := by
      simpa [arrowLevels] using hz
    have hlevelsF : column σ f.1 z = false ∧ column σ f.2 z = true := by
      simpa [hzw, arrowLevels] using hw
    rcases f with ⟨a, b⟩
    change e = (b, a) at hrev
    subst e
    have hfalseTrue : column σ b z = false ∧ column σ b z = true :=
      ⟨hlevelsE.1, hlevelsF.2⟩
    cases hfalseTrue.1.symm.trans hfalseTrue.2
  · have hrev : e = (f.2, f.1) := by
      rw [heEnds, hfEnds] at hend
      exact congrArg Prod.swap hend
    have hlevelsE : column σ e.1 z = false ∧ column σ e.2 z = true := by
      simpa [arrowLevels] using hz
    have hlevelsF : column σ f.1 z = false ∧ column σ f.2 z = true := by
      simpa [hzw, arrowLevels] using hw
    rcases f with ⟨a, b⟩
    change e = (b, a) at hrev
    subst e
    have hfalseTrue : column σ b z = false ∧ column σ b z = true :=
      ⟨hlevelsE.1, hlevelsF.2⟩
    cases hfalseTrue.1.symm.trans hfalseTrue.2
  · have hedges : e = f := by
      rw [heEnds, hfEnds] at hend
      simpa using congrArg Prod.swap hend
    exact ⟨hedges, hzw⟩

/-- Every horizontal arrow bond has one of the two directed square orientations represented by
its `referenceBondSquares`. -/
private theorem hmsosPlanarBondSquares_horizontal
    (b : Bond) (hb : b.2 ≠ 2) :
    SqAdj (referenceBondSquares b).1 (referenceBondSquares b).2 := by
  rcases b with ⟨⟨x, y, z⟩, i⟩
  fin_cases i <;> simp_all [referenceBondSquares, SqAdj, TiltedIsing.unitVec] <;> norm_num

/-- The reference endpoint squares are the actual cube endpoint columns at the bond height. -/
private theorem hmsosPlanarBond_endpoint_columns (σ : Cube → Bool) (b : Bond)
    (hb : b.2 ≠ 2) :
    σ b.1 = column σ (referenceBondSquares b).1 b.1.2.2 ∧
      σ (b.1 + TiltedIsing.unitVec b.2) =
        column σ (referenceBondSquares b).2 b.1.2.2 := by
  rcases b with ⟨⟨x, y, z⟩, i⟩
  fin_cases i <;> simp_all [referenceBondSquares, column, fiber, setCubeCoord,
    TiltedIsing.unitVec, Prod.add_def]

/-- The square endpoints in `referenceBondSquares` are the projections of the two cube
endpoints, for a horizontal physical bond. -/
private theorem hmsosPlanarBond_referenceSquares_projection (b : Bond) (hb : b.2 ≠ 2) :
    (referenceBondSquares b).1 = squareOfCube b.1 ∧
      (referenceBondSquares b).2 =
        squareOfCube (b.1 + TiltedIsing.unitVec b.2) := by
  rcases b with ⟨⟨x, y, z⟩, i⟩
  fin_cases i <;> simp_all [referenceBondSquares, squareOfCube,
    TiltedIsing.unitVec, Prod.add_def]

private theorem hmsosPlanarIncidentDirectedEdges_of_endpoints
    (S : Finset Square) (e : Square × Square) (he : SqAdj e.1 e.2)
    (hend : e.1 ∈ S ∨ e.2 ∈ S) :
    e ∈ incidentDirectedEdges (S : Set Square) (by simp) := by
  classical
  rcases hend with h | h
  · simp only [incidentDirectedEdges, Finset.finite_toSet_toFinset,
      Finset.mem_biUnion]
    refine ⟨e.1, h, ?_⟩
    simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨e.2, (hmsosPlanar_squareNeighbor_of_sqAdj he).1, rfl⟩
  · simp only [incidentDirectedEdges, Finset.finite_toSet_toFinset,
      Finset.mem_biUnion]
    refine ⟨e.2, h, ?_⟩
    simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨e.1, (hmsosPlanar_squareNeighbor_of_sqAdj he).2, rfl⟩

/-- Finite-region physical disagreements are represented by exactly one vertical-dot or
directed-horizontal-arrow occurrence. -/
private noncomputable def hmsosPlanarEnergyBondToOccurrence
    (σ : Cube → Bool) (S : Finset Square) (hS : (S : Set Square).Finite)
    (hends : HasVerticalEnds σ) :
    {b : Bond // hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette σ b} →
      {a : (Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ) //
        a ∈ EnergyOccurrences σ (S : Set Square) hS hends} := by
  classical
  intro b
  by_cases hv : b.1.2 = 2
  · let x := squareOfCube b.1.1
    let z := b.1.1.2.2
    have hregion : x ∈ S := by
      simpa [hmsosPlanarBondInEnergyRegion, hv, x] using b.2.1
    have hlevel : z ∈ dotLevels σ x := by
      change column σ x z ≠ column σ x (z + 1)
      have hdis : σ b.1.1 ≠ σ (b.1.1 + TiltedIsing.unitVec 2) := by
        simpa [IsReferencePlaquette, hv] using b.2.2
      simpa [x, z, squareOfCube, column, fiber, setCubeCoord,
        TiltedIsing.unitVec, Prod.add_def] using hdis
    have htoken : (⟨x, z⟩ : Σ x : Square, ℤ) ∈
        VerticalEnergyOccurrences σ (S : Set Square) hS hends := by
      simp only [VerticalEnergyOccurrences, Finset.mem_sigma]
      exact ⟨hS.mem_toFinset.mpr hregion,
        (dotLevels_finite (hends x)).mem_toFinset.mpr hlevel⟩
    refine ⟨Sum.inl ⟨x, z⟩, ?_⟩
    change Sum.inl ⟨x, z⟩ ∈
      (VerticalEnergyOccurrences σ (S : Set Square) hS hends).disjSum
        (HorizontalEnergyOccurrences σ (S : Set Square) hS hends)
    rw [Finset.inl_mem_disjSum (t :=
      HorizontalEnergyOccurrences σ (S : Set Square) hS hends)]
    exact htoken
  · let e := referenceBondSquares b.1
    let z := b.1.1.2.2
    have he : SqAdj e.1 e.2 := hmsosPlanarBondSquares_horizontal b.1 hv
    have hproj := hmsosPlanarBond_referenceSquares_projection b.1 hv
    have hcols := hmsosPlanarBond_endpoint_columns σ b.1 hv
    have hregion : e.1 ∈ S ∨ e.2 ∈ S := by
      simpa [hmsosPlanarBondInEnergyRegion, hv, e, hproj.1, hproj.2] using b.2.1
    have hne : σ b.1.1 ≠ σ (b.1.1 + TiltedIsing.unitVec b.1.2) := b.2.2
    by_cases hbase : σ b.1.1 = false
    · have htip : σ (b.1.1 + TiltedIsing.unitVec b.1.2) = true := by
        have hne' := hne
        rw [hbase] at hne'
        cases hval : σ (b.1.1 + TiltedIsing.unitVec b.1.2) <;> simp_all
      have hlevel : z ∈ arrowLevels σ e.1 e.2 := by
        change column σ e.1 z = false ∧ column σ e.2 z = true
        rw [← hcols.1, ← hcols.2]
        exact ⟨hbase, htip⟩
      have hinc := hmsosPlanarIncidentDirectedEdges_of_endpoints S e he hregion
      have htoken : (⟨e, z⟩ : Σ e : Square × Square, ℤ) ∈
          HorizontalEnergyOccurrences σ (S : Set Square) hS hends := by
        simp only [HorizontalEnergyOccurrences, Finset.mem_sigma]
        exact ⟨hinc,
          (arrowLevels_finite (hends e.1) (hends e.2)).mem_toFinset.mpr hlevel⟩
      refine ⟨Sum.inr ⟨e, z⟩, ?_⟩
      change Sum.inr ⟨e, z⟩ ∈
        (VerticalEnergyOccurrences σ (S : Set Square) hS hends).disjSum
          (HorizontalEnergyOccurrences σ (S : Set Square) hS hends)
      rw [Finset.inr_mem_disjSum (s :=
        VerticalEnergyOccurrences σ (S : Set Square) hS hends)]
      exact htoken
    · have hbase' : σ b.1.1 = true := by
        cases hval : σ b.1.1 <;> simp_all
      have htip : σ (b.1.1 + TiltedIsing.unitVec b.1.2) = false := by
        have hne' := hne
        rw [hbase'] at hne'
        cases hval : σ (b.1.1 + TiltedIsing.unitVec b.1.2) <;> simp_all
      let e' : Square × Square := (e.2, e.1)
      have he' : SqAdj e'.1 e'.2 := by
        simp only [e', SqAdj] at he ⊢
        omega
      have hregion' : e'.1 ∈ S ∨ e'.2 ∈ S := by
        rcases hregion with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hlevel : z ∈ arrowLevels σ e'.1 e'.2 := by
        change column σ e'.1 z = false ∧ column σ e'.2 z = true
        rw [← hcols.2, ← hcols.1]
        exact ⟨htip, hbase'⟩
      have hinc := hmsosPlanarIncidentDirectedEdges_of_endpoints S e' he' hregion'
      have htoken : (⟨e', z⟩ : Σ e : Square × Square, ℤ) ∈
          HorizontalEnergyOccurrences σ (S : Set Square) hS hends := by
        simp only [HorizontalEnergyOccurrences, Finset.mem_sigma]
        exact ⟨hinc,
          (arrowLevels_finite (hends e'.1) (hends e'.2)).mem_toFinset.mpr hlevel⟩
      refine ⟨Sum.inr ⟨e', z⟩, ?_⟩
      change Sum.inr ⟨e', z⟩ ∈
        (VerticalEnergyOccurrences σ (S : Set Square) hS hends).disjSum
          (HorizontalEnergyOccurrences σ (S : Set Square) hS hends)
      rw [Finset.inr_mem_disjSum (s :=
        VerticalEnergyOccurrences σ (S : Set Square) hS hends)]
      exact htoken

/-- The direction-labelled physical bond represented by a vertical-dot or horizontal-arrow
energy occurrence. -/
private def hmsosPlanarEnergyOccurrenceBondValue :
    (Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ) → Bond
  | .inl ⟨x, z⟩ => ((x.1, x.2, z), 2)
  | .inr ⟨e, z⟩ => budgetArrowBond e z

private theorem hmsosPlanarEnergyBondToOccurrence_value
    (σ : Cube → Bool) (S : Finset Square) (hS : (S : Set Square).Finite)
    (hends : HasVerticalEnds σ)
    (b : {b : Bond // hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette σ b}) :
    hmsosPlanarEnergyOccurrenceBondValue
      (hmsosPlanarEnergyBondToOccurrence σ S hS hends b).1 = b.1 := by
  classical
  by_cases hv : b.1.2 = 2
  · simp only [hmsosPlanarEnergyBondToOccurrence, hmsosPlanarEnergyOccurrenceBondValue,
      hv, ↓reduceDIte]
    apply Prod.ext
    · rcases b.1.1 with ⟨x, y, z⟩
      rfl
    · exact hv.symm
  · have heq := hmsosPlanarBudgetArrowBond_eq_of_referenceSquares b.1 hv
    by_cases hbase : σ b.1.1 = false
    · simp [hmsosPlanarEnergyBondToOccurrence, hmsosPlanarEnergyOccurrenceBondValue,
        hv, hbase, heq.1]
    · simp [hmsosPlanarEnergyBondToOccurrence, hmsosPlanarEnergyOccurrenceBondValue,
        hv, hbase, heq.2]

private theorem hmsosPlanarIncidentDirectedEdges_spec
    (S : Finset Square) (e : Square × Square)
    (he : e ∈ incidentDirectedEdges (S : Set Square) (by simp)) :
    SqAdj e.1 e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S) := by
  classical
  simp only [incidentDirectedEdges, Finset.finite_toSet_toFinset,
    Finset.mem_biUnion, directedEdgesAt, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨x, hx, ⟨y, hy, he⟩ | ⟨y, hy, he⟩⟩ <;> subst e
  · simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inl hx
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inl hx
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inl hx
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inl hx
  · simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inr hx
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inr hx
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inr hx
    · subst y
      constructor
      · norm_num [SqAdj]
      · exact Or.inr hx

/-- An energy occurrence is exactly one direction-labelled physical disagreement bond in the
finite column region. -/
private theorem hmsosPlanarEnergyOccurrenceBondValue_mem
    (σ : Cube → Bool) (S : Finset Square) (hS : (S : Set Square).Finite)
    (hends : HasVerticalEnds σ)
    {a : (Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ)}
    (ha : a ∈ EnergyOccurrences σ (S : Set Square) hS hends) :
    hmsosPlanarBondInEnergyRegion S (hmsosPlanarEnergyOccurrenceBondValue a) ∧
      IsReferencePlaquette σ (hmsosPlanarEnergyOccurrenceBondValue a) := by
  classical
  rcases a with a | a
  · have ha' : a ∈ VerticalEnergyOccurrences σ (S : Set Square) hS hends := by
      change Sum.inl a ∈
        (VerticalEnergyOccurrences σ (S : Set Square) hS hends).disjSum
          (HorizontalEnergyOccurrences σ (S : Set Square) hS hends) at ha
      exact (Finset.inl_mem_disjSum (t :=
        HorizontalEnergyOccurrences σ (S : Set Square) hS hends)).mp ha
    simp only [VerticalEnergyOccurrences, Finset.mem_sigma] at ha'
    rcases a with ⟨x, z⟩
    have hxs : x ∈ S := hS.mem_toFinset.mp ha'.1
    have hdot : z ∈ dotLevels σ x :=
      (dotLevels_finite (hends x)).mem_toFinset.mp ha'.2
    constructor
    · change squareOfCube (hmsosPlanarEnergyOccurrenceBondValue
        (Sum.inl ⟨x, z⟩)).1 ∈ S
      simpa [hmsosPlanarEnergyOccurrenceBondValue, squareOfCube] using hxs
    · change σ (x.1, x.2, z) ≠
        σ ((x.1, x.2, z) + TiltedIsing.unitVec 2)
      simpa [dotLevels, column, fiber, setCubeCoord, TiltedIsing.unitVec,
        Prod.add_def] using hdot
  · have ha' : a ∈ HorizontalEnergyOccurrences σ (S : Set Square) hS hends := by
      change Sum.inr a ∈
        (VerticalEnergyOccurrences σ (S : Set Square) hS hends).disjSum
          (HorizontalEnergyOccurrences σ (S : Set Square) hS hends) at ha
      exact (Finset.inr_mem_disjSum (s :=
        VerticalEnergyOccurrences σ (S : Set Square) hS hends)).mp ha
    simp only [HorizontalEnergyOccurrences, Finset.mem_sigma] at ha'
    rcases a with ⟨e, z⟩
    have hinc := hmsosPlanarIncidentDirectedEdges_spec S e ha'.1
    have hlevel : z ∈ arrowLevels σ e.1 e.2 :=
      (arrowLevels_finite (hends e.1) (hends e.2)).mem_toFinset.mp ha'.2
    have hbond := hmsosPlanarArrowOccurrence_bondDisagreement σ e z hinc.1 hlevel
    have hbdir := hmsosPlanarArrowBond_direction_ne_two e z hinc.1
    have hend := budgetArrowBond_endpoints e z hinc.1
    have hreg : (referenceBondSquares (budgetArrowBond e z)).1 ∈ S ∨
        (referenceBondSquares (budgetArrowBond e z)).2 ∈ S := by
      rcases hend with h | h
      · simpa [h] using hinc.2
      · rcases hinc.2 with hleft | hright
        · exact Or.inr (by simpa [h] using hleft)
        · exact Or.inl (by simpa [h] using hright)
    have hproj := hmsosPlanarBond_referenceSquares_projection
      (budgetArrowBond e z) hbdir
    simp only [hmsosPlanarEnergyOccurrenceBondValue]
    constructor
    · simpa [hmsosPlanarBondInEnergyRegion, hbdir, hproj.1, hproj.2] using hreg
    · exact hbond

private theorem hmsosPlanarEnergyArrowOccurrence_data
    (σ : Cube → Bool) (S : Finset Square) (hS : (S : Set Square).Finite)
    (hends : HasVerticalEnds σ) {e : Square × Square} {z : ℤ}
    (ha : Sum.inr (⟨e, z⟩ : Σ e : Square × Square, ℤ) ∈
      EnergyOccurrences σ (S : Set Square) hS hends) :
    SqAdj e.1 e.2 ∧ z ∈ arrowLevels σ e.1 e.2 := by
  have ha' : (⟨e, z⟩ : Σ e : Square × Square, ℤ) ∈
      HorizontalEnergyOccurrences σ (S : Set Square) hS hends := by
    change Sum.inr (⟨e, z⟩ : Σ e : Square × Square, ℤ) ∈
      (VerticalEnergyOccurrences σ (S : Set Square) hS hends).disjSum
        (HorizontalEnergyOccurrences σ (S : Set Square) hS hends) at ha
    exact (Finset.inr_mem_disjSum (s :=
      VerticalEnergyOccurrences σ (S : Set Square) hS hends)).mp ha
  simp only [HorizontalEnergyOccurrences, Finset.mem_sigma] at ha'
  exact ⟨(hmsosPlanarIncidentDirectedEdges_spec S e ha'.1).1,
    (arrowLevels_finite (hends e.1) (hends e.2)).mem_toFinset.mp ha'.2⟩

private theorem hmsosPlanarEnergyOccurrenceBondValue_injective
    (σ : Cube → Bool) (S : Finset Square) (hS : (S : Set Square).Finite)
    (hends : HasVerticalEnds σ) :
    Function.Injective (fun a : {a : (Σ x : Square, ℤ) ⊕
      (Σ e : Square × Square, ℤ) // a ∈ EnergyOccurrences σ (S : Set Square) hS hends} =>
        hmsosPlanarEnergyOccurrenceBondValue a.1) := by
  classical
  intro a b hab
  apply Subtype.ext
  change hmsosPlanarEnergyOccurrenceBondValue a.1 =
    hmsosPlanarEnergyOccurrenceBondValue b.1 at hab
  cases hA : a.1 with
  | inl x =>
    cases hB : b.1 with
    | inl y =>
      simp [hmsosPlanarEnergyOccurrenceBondValue, hA, hB] at hab
      have hx1 : x.1.1 = y.1.1 := hab.1
      have hx2 : x.1.2 = y.1.2 := hab.2.1
      have hz : x.2 = y.2 := hab.2.2
      exact congrArg Sum.inl (Sigma.ext (Prod.ext hx1 hx2) (heq_of_eq hz))
    | inr y =>
      simp [hmsosPlanarEnergyOccurrenceBondValue, hA, hB] at hab
      have hdir := congrArg (fun q : Bond => q.2) hab
      have hyMem : Sum.inr y ∈ EnergyOccurrences σ (S : Set Square) hS hends := by
        simpa [hB] using b.2
      have hydata := hmsosPlanarEnergyArrowOccurrence_data σ S hS hends hyMem
      have hne := hmsosPlanarArrowBond_direction_ne_two y.1 y.2 hydata.1
      exact False.elim (hne hdir.symm)
  | inr x =>
    cases hB : b.1 with
    | inl y =>
      simp [hmsosPlanarEnergyOccurrenceBondValue, hA, hB] at hab
      have hdir := congrArg (fun q : Bond => q.2) hab
      have hxMem : Sum.inr x ∈ EnergyOccurrences σ (S : Set Square) hS hends := by
        simpa [hA] using a.2
      have hxdata := hmsosPlanarEnergyArrowOccurrence_data σ S hS hends hxMem
      have hne := hmsosPlanarArrowBond_direction_ne_two x.1 x.2 hxdata.1
      exact False.elim (hne hdir)
    | inr y =>
      simp [hmsosPlanarEnergyOccurrenceBondValue, hA, hB] at hab
      have hxMem : Sum.inr x ∈ EnergyOccurrences σ (S : Set Square) hS hends := by
        simpa [hA] using a.2
      have hyMem : Sum.inr y ∈ EnergyOccurrences σ (S : Set Square) hS hends := by
        simpa [hB] using b.2
      have hxdata := hmsosPlanarEnergyArrowOccurrence_data σ S hS hends hxMem
      have hydata := hmsosPlanarEnergyArrowOccurrence_data σ S hS hends hyMem
      have hxy := hmsosPlanarArrowBond_injective σ hxdata.1 hydata.1
        hxdata.2 hydata.2 hab
      exact congrArg Sum.inr (Sigma.ext hxy.1 (heq_of_eq hxy.2))

/-- The occurrence carrier and the actual disagreement bonds in a finite column region are
bijection-equivalent. This counts the unique directed arrow on each disagreeing horizontal bond
(§2.2 [`sec:enumeration`]). -/
private noncomputable def hmsosPlanarEnergyBondOccurrenceEquiv
    (σ : Cube → Bool) (S : Finset Square) (hS : (S : Set Square).Finite)
    (hends : HasVerticalEnds σ) :
    {b : Bond // hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette σ b} ≃
      {a : (Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ) //
        a ∈ EnergyOccurrences σ (S : Set Square) hS hends} := by
  classical
  apply Equiv.ofBijective (hmsosPlanarEnergyBondToOccurrence σ S hS hends)
  constructor
  · intro b b' hbb'
    apply Subtype.ext
    calc
      b.1 = hmsosPlanarEnergyOccurrenceBondValue
          (hmsosPlanarEnergyBondToOccurrence σ S hS hends b).1 :=
            (hmsosPlanarEnergyBondToOccurrence_value σ S hS hends b).symm
      _ = hmsosPlanarEnergyOccurrenceBondValue
          (hmsosPlanarEnergyBondToOccurrence σ S hS hends b').1 :=
            congrArg hmsosPlanarEnergyOccurrenceBondValue (congrArg Subtype.val hbb')
      _ = b'.1 := hmsosPlanarEnergyBondToOccurrence_value σ S hS hends b'
  · intro a
    let bval := hmsosPlanarEnergyOccurrenceBondValue a.1
    have hb := hmsosPlanarEnergyOccurrenceBondValue_mem σ S hS hends a.2
    refine ⟨⟨bval, hb⟩, ?_⟩
    apply hmsosPlanarEnergyOccurrenceBondValue_injective σ S hS hends
    exact hmsosPlanarEnergyBondToOccurrence_value σ S hS hends ⟨bval, hb⟩

/-- The finite-column interface energy is the number of direction-labelled physical disagreement
bonds in its region. -/
theorem hmsosPlanarInterfaceEnergy_eq_activeBondCard
    (σ : Cube → Bool) (S : Finset Square) (hS : (S : Set Square).Finite)
    (hends : HasVerticalEnds σ) :
    interfaceEnergyOn σ (S : Set Square) hS hends =
      {b : Bond | hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette σ b}.ncard := by
  classical
  let active : Set Bond :=
    {b : Bond | hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette σ b}
  let e := hmsosPlanarEnergyBondOccurrenceEquiv σ S hS hends
  letI : Fintype {a : (Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ) //
      a ∈ EnergyOccurrences σ (S : Set Square) hS hends} := Fintype.ofFinite _
  letI : Fintype active :=
    Fintype.ofEquiv _ e.symm
  calc
    interfaceEnergyOn σ (S : Set Square) hS hends =
        Fintype.card {a : (Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ) //
          a ∈ EnergyOccurrences σ (S : Set Square) hS hends} := by
      simp [interfaceEnergyOn]
    _ = Fintype.card active :=
      Fintype.card_congr e.symm
    _ = {b : Bond | hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette σ b}.ncard := by
      change Fintype.card active = active.ncard
      rw [← Nat.card_eq_fintype_card (α := active)]
      exact Nat.card_coe_set_eq active

private theorem hmsosPlanarIndicatorTsum_eq_ncard (A : Set Bond) (hA : A.Finite) :
    (∑' b : Bond, if b ∈ A then (1 : ℤ) else 0) = (A.ncard : ℤ) := by
  classical
  calc
    (∑' b : Bond, if b ∈ A then (1 : ℤ) else 0) =
        ∑ b ∈ hA.toFinset, if b ∈ A then (1 : ℤ) else 0 :=
      tsum_eq_sum (s := hA.toFinset) (by
        intro b hb
        have hnot : b ∉ A := fun h => hb (hA.mem_toFinset.mpr h)
        simp [hnot])
    _ = (hA.toFinset.card : ℤ) := by
      calc
        _ = ∑ b ∈ hA.toFinset, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [hA.mem_toFinset.mp hb]
        _ = _ := by simp
    _ = (A.ncard : ℤ) := by exact_mod_cast (Set.ncard_eq_toFinset_card A hA).symm

private theorem hmsosPlanarBondEndpoints_not_in_region
    (S : Finset Square) (b : Bond)
    (hreg : ¬ hmsosPlanarBondInEnergyRegion S b) :
    squareOfCube b.1 ∉ S ∧
      squareOfCube (b.1 + TiltedIsing.unitVec b.2) ∉ S := by
  by_cases hd : b.2 = 2
  · have hbase : squareOfCube b.1 ∉ S := by
      simpa [hmsosPlanarBondInEnergyRegion, hd] using hreg
    refine ⟨hbase, ?_⟩
    simpa [squareOfCube, TiltedIsing.unitVec, hd] using hbase
  · have hboth : ¬ (squareOfCube b.1 ∈ S ∨
        squareOfCube (b.1 + TiltedIsing.unitVec b.2) ∈ S) := by
      simpa [hmsosPlanarBondInEnergyRegion, hd] using hreg
    exact not_or.mp hboth

private theorem hmsosPlanarMarkWeight_eq_activeIndicators
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hadm : HmsosPlanarMarkAdmissible φ d) (b : Bond) :
    sosLocalityBondWeight (hmsosPlanarMarkedSpin φ d) φ.spin b =
      (if b ∈ {b : Bond | hmsosPlanarBondInEnergyRegion d.1 b ∧
            IsReferencePlaquette (hmsosPlanarMarkedSpin φ d) b}
        then (1 : ℤ) else 0) -
      (if b ∈ {b : Bond | hmsosPlanarBondInEnergyRegion d.1 b ∧
            IsReferencePlaquette φ.spin b}
        then (1 : ℤ) else 0) := by
  classical
  by_cases hreg : hmsosPlanarBondInEnergyRegion d.1 b
  · simp [sosLocalityBondWeight, IsReferencePlaquette, hreg]
  · obtain ⟨hbase, htip⟩ := hmsosPlanarBondEndpoints_not_in_region d.1 b hreg
    have hσbase := hmsosPlanarMark_eq_reference_of_square_not_mem φ d hadm hbase
    have hσtip := hmsosPlanarMark_eq_reference_of_square_not_mem φ d hadm htip
    simp [sosLocalityBondWeight, hreg, hσbase, hσtip]

/-- A finite mark's full physical-bond excess is the difference of the two finite-column
interface energies. The occurrence-to-bond bijection counts each vertical dot and each directed
horizontal arrow exactly once (§2.2 [`sec:enumeration`]; §6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarMarkExcess_eq_interfaceEnergyDiff
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hadm : HmsosPlanarMarkAdmissible φ d) :
    hmsosPlanarMarkExcess φ d =
      (interfaceEnergyOn (hmsosPlanarMarkedSpin φ d) (d.1 : Set Square)
          (by simp) hadm.2.2.2.1.1 : ℤ) -
        interfaceEnergyOn φ.spin (d.1 : Set Square) (by simp)
          (by
            intro x
            change HasEnds (fiber 2 φ.spin (x.1, x.2, 0))
            exact φ.ends 2 (x.1, x.2, 0)) := by
  classical
  let σ := hmsosPlanarMarkedSpin φ d
  let S := d.1
  let Aσ : Set Bond :=
    {b | hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette σ b}
  let Aφ : Set Bond :=
    {b | hmsosPlanarBondInEnergyRegion S b ∧ IsReferencePlaquette φ.spin b}
  have hφends : HasVerticalEnds φ.spin := by
    intro x
    change HasEnds (fiber 2 φ.spin (x.1, x.2, 0))
    exact φ.ends 2 (x.1, x.2, 0)
  letI : Fintype Aσ := Fintype.ofEquiv _
    (hmsosPlanarEnergyBondOccurrenceEquiv σ S (by simp) hadm.2.2.2.1.1).symm
  letI : Fintype Aφ := Fintype.ofEquiv _
    (hmsosPlanarEnergyBondOccurrenceEquiv φ.spin S (by simp)
      hφends).symm
  have hAσ : Aσ.Finite := Finite.of_fintype _
  have hAφ : Aφ.Finite := Finite.of_fintype _
  have hweight : ∀ b : Bond,
      sosLocalityBondWeight σ φ.spin b =
        (if b ∈ Aσ then (1 : ℤ) else 0) -
          (if b ∈ Aφ then (1 : ℤ) else 0) := by
    intro b
    exact hmsosPlanarMarkWeight_eq_activeIndicators φ d hadm b
  let F := hAσ.toFinset ∪ hAφ.toFinset
  have hAσSub : hAσ.toFinset ⊆ F := Finset.subset_union_left
  have hAφSub : hAφ.toFinset ⊆ F := Finset.subset_union_right
  have hAσFilter : F.filter (fun b => b ∈ Aσ) = hAσ.toFinset := by
    ext b
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact hAσ.mem_toFinset.mpr h.2
    · intro h
      exact ⟨hAσSub h, hAσ.mem_toFinset.mp h⟩
  have hAφFilter : F.filter (fun b => b ∈ Aφ) = hAφ.toFinset := by
    ext b
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact hAφ.mem_toFinset.mpr h.2
    · intro h
      exact ⟨hAφSub h, hAφ.mem_toFinset.mp h⟩
  have hσsum : (∑ b ∈ F, if b ∈ Aσ then (1 : ℤ) else 0) =
      (Aσ.ncard : ℤ) := by
    rw [Finset.sum_boole, hAσFilter]
    exact_mod_cast (Set.ncard_eq_toFinset_card Aσ hAσ).symm
  have hφsum : (∑ b ∈ F, if b ∈ Aφ then (1 : ℤ) else 0) =
      (Aφ.ncard : ℤ) := by
    rw [Finset.sum_boole, hAφFilter]
    exact_mod_cast (Set.ncard_eq_toFinset_card Aφ hAφ).symm
  have htsum : (∑' b : Bond, sosLocalityBondWeight σ φ.spin b) =
      (Aσ.ncard : ℤ) - (Aφ.ncard : ℤ) := by
    calc
      (∑' b : Bond, sosLocalityBondWeight σ φ.spin b) =
          ∑ b ∈ F, sosLocalityBondWeight σ φ.spin b :=
        tsum_eq_sum (s := F) (by
          intro b hb
          have hbσ : b ∉ Aσ := fun h => hb (Finset.mem_union.mpr
            (Or.inl (hAσ.mem_toFinset.mpr h)))
          have hbφ : b ∉ Aφ := fun h => hb (Finset.mem_union.mpr
            (Or.inr (hAφ.mem_toFinset.mpr h)))
          simp [hweight b, hbσ, hbφ])
      _ = ∑ b ∈ F,
          ((if b ∈ Aσ then (1 : ℤ) else 0) -
            (if b ∈ Aφ then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro b hb
        exact hweight b
      _ = (Aσ.ncard : ℤ) - (Aφ.ncard : ℤ) := by
        rw [Finset.sum_sub_distrib, hσsum, hφsum]
  have hcountσ := hmsosPlanarInterfaceEnergy_eq_activeBondCard σ S (by simp)
    hadm.2.2.2.1.1
  have hcountφ := hmsosPlanarInterfaceEnergy_eq_activeBondCard φ.spin S (by simp)
    hφends
  have hcountσ' : interfaceEnergyOn σ (S : Set Square) (by simp)
      hadm.2.2.2.1.1 = Aσ.ncard := by simpa [Aσ] using hcountσ
  have hcountφ' : interfaceEnergyOn φ.spin (S : Set Square) (by simp)
      hφends = Aφ.ncard := by simpa [Aφ] using hcountφ
  rw [show hmsosPlanarMarkExcess φ d = ∑' b : Bond,
      sosLocalityBondWeight σ φ.spin b by rfl, htsum]
  have hσcast : (interfaceEnergyOn σ (S : Set Square) (by simp)
      hadm.2.2.2.1.1 : ℤ) = (Aσ.ncard : ℤ) := by exact_mod_cast hcountσ'
  have hφcast : (interfaceEnergyOn φ.spin (S : Set Square) (by simp)
      hφends : ℤ) = (Aφ.ncard : ℤ) := by exact_mod_cast hcountφ'
  change (Aσ.ncard : ℤ) - (Aφ.ncard : ℤ) =
    (interfaceEnergyOn σ (S : Set Square) (by simp) hadm.2.2.2.1.1 : ℤ) -
      interfaceEnergyOn φ.spin (S : Set Square) (by simp) hφends
  rw [← hσcast, ← hφcast]

/-- The closed cube-edge collar of a finite cube patch. Every endpoint of a bond meeting the
patch lies here; supplies injectivity of the quotient map on this unit neighborhood. -/
def hmsosPlanarCubeUnitNeighborhood (S : Set Cube) : Set Cube :=
  {c | c ∈ S ∨ ∃ x ∈ S, ∃ i : Fin 3,
    c = x + TiltedIsing.unitVec i ∨ c = x - TiltedIsing.unitVec i}

/-- A cube bond meets a finite modification when one endpoint lies in that modification. -/
def hmsosPlanarBondMeetsCubePatch (S : Set Cube) (b : Bond) : Prop :=
  b.1 ∈ S ∨ b.1 + TiltedIsing.unitVec b.2 ∈ S

/-- The projected quotient bond still carries its direction label. -/
def hmsosPlanarQuotientBondMeetsCubePatch {n Θ₁ Θ₂ : ℕ+}
    (S : Set Cube) (b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3) : Prop :=
  b.1 ∈ (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S ∨
    b.1 + QuotientAddGroup.mk (TiltedIsing.unitVec b.2) ∈
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' S

/-- Physical-bond projection to a direction-labelled quotient orbit. -/
def hmsosPlanarBondProjection {n Θ₁ Θ₂ : ℕ+} (b : Bond) :
    (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3 :=
  (QuotientAddGroup.mk b.1, b.2)

/-- (b) Under injectivity on the one-step cube neighborhood, bonds meeting a finite mark are in
bijection with the quotient bonds meeting its image. Direction labels and the physical endpoints
are retained. This is the bond reindexing underlying (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosPlanarBondNeighborhoodEquiv {n Θ₁ Θ₂ : ℕ+}
    (S : Set Cube)
    (hπ : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (hmsosPlanarCubeUnitNeighborhood S)) :
    {b : Bond // hmsosPlanarBondMeetsCubePatch S b} ≃
      {b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3 //
        hmsosPlanarQuotientBondMeetsCubePatch S b} := by
  classical
  let e : {b : Bond // hmsosPlanarBondMeetsCubePatch S b} →
      {b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3 //
        hmsosPlanarQuotientBondMeetsCubePatch S b} := fun b =>
    ⟨hmsosPlanarBondProjection b.1, by
      rcases b.2 with hb | hb
      · exact Or.inl ⟨b.1.1, hb, rfl⟩
      · exact Or.inr ⟨b.1.1 + TiltedIsing.unitVec b.1.2, hb, by
          simp [hmsosPlanarBondProjection, QuotientAddGroup.mk_add]⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro b b' h
    apply Subtype.ext
    have hdir : b.1.2 = b'.1.2 := congrArg (fun q => q.1.2) h
    have hbase : (QuotientAddGroup.mk b.1.1 : Cube ⧸ physicalLattice n Θ₁ Θ₂) =
        QuotientAddGroup.mk b'.1.1 := congrArg (fun q => q.1.1) h
    have hnb (b : {b : Bond // hmsosPlanarBondMeetsCubePatch S b}) :
        b.1.1 ∈ hmsosPlanarCubeUnitNeighborhood S := by
      rcases b.2 with hb | hb
      · exact Or.inl hb
      · exact Or.inr ⟨b.1.1 + TiltedIsing.unitVec b.1.2, hb, b.1.2,
          Or.inr (by simp)⟩
    exact Prod.ext (hπ (hnb b) (hnb b') hbase) hdir
  · intro q
    rcases q.2 with ⟨c, hc, hq⟩ | ⟨c, hc, hq⟩
    · refine ⟨⟨(c, q.1.2), Or.inl hc⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext hq rfl
    · refine ⟨⟨(c - TiltedIsing.unitVec q.1.2, q.1.2), Or.inr ?_⟩, ?_⟩
      · simpa only [sub_add_cancel] using hc
      · apply Subtype.ext
        apply Prod.ext
        · change QuotientAddGroup.mk (c - TiltedIsing.unitVec q.1.2) = q.1.1
          rw [QuotientAddGroup.mk_sub, hq]
          exact add_sub_cancel_right _ _
        · rfl

/-- The bond correspondence preserves each relative physical bond energy. This is the local
weight clause paired with `hmsosPlanarBondNeighborhoodEquiv`. -/
theorem hmsosPlanarBondProjection_preserves_weight {n Θ₁ Θ₂ : ℕ+}
    (S T : Set Cube) (hST : S ⊆ T)
    (hπ : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
    (σ τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S)
    (b : Bond) (hb : hmsosPlanarBondMeetsCubePatch S b)
    (hbase : b.1 ∈ T)
    (htip : b.1 + TiltedIsing.unitVec b.2 ∈ T) :
    sosLocalityOrbitBondWeight n Θ₁ Θ₂
      (LocalCopy.copy _ f S σ).1 (LocalCopy.copy _ f S τ).1
      (hmsosPlanarBondProjection b) = sosLocalityBondWeight σ.1 τ.1 b := by
  have hσ₀ := LocalCopy.copy_on_neighborhood _ f S hST hπ σ hbase
  have hσ₁ := LocalCopy.copy_on_neighborhood _ f S hST hπ σ htip
  have hτ₀ := LocalCopy.copy_on_neighborhood _ f S hST hπ τ hbase
  have hτ₁ := LocalCopy.copy_on_neighborhood _ f S hST hπ τ htip
  change sosLocalityOrbitBondWeight n Θ₁ Θ₂ _ _
      (QuotientAddGroup.mk b.1, b.2) = _
  simp only [sosLocalityOrbitBondWeight, sosLocalityBondWeight,
    hmsosPlanarBondProjection, ← QuotientAddGroup.mk_add, hσ₀, hσ₁, hτ₀, hτ₁]

/-- The bond-neighborhood bijection preserves the full relative energy, after summing over all
physical bonds and quotient bond orbits. Terms outside the modification patch vanish on both
sides. This is the summed form of clause (b), using the neighborhood hypotheses to place every
possibly changed bond inside the injective chart (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarBondNeighborhood_fullExcess_eq {n Θ₁ Θ₂ : ℕ+}
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hπ : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (σ τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S) :
    (∑' b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3,
      sosLocalityOrbitBondWeight n Θ₁ Θ₂
        (LocalCopy.copy _ f S σ).1 (LocalCopy.copy _ f S τ).1 b) =
      ∑' b : Bond, sosLocalityBondWeight σ.1 τ.1 b := by
  exact sosSmallLocality_relativeBondEnergy_copy n Θ₁ Θ₂ f S T hST hπ hnb σ τ

/-- Literal physical Boltzmann weight of a compatible planar family. -/
def hmsosPlanarRadiusGasWeight (β : ℝ) (φ : PlanarFootprintReference)
    (o : HexVertex) (r : ℕ) (F : HmsosPlanarRadiusGasState φ o r) : ℝ≥0∞ :=
  ∏ d ∈ F.1, ENNReal.ofReal (Real.exp (-β * (hmsosPlanarMarkExcess φ d : ℝ)))

/-- The finite cube changes of a planar state restricted to its finite support. -/
noncomputable def hmsosPlanarChangedCubesOn (S : Finset Square) (σ τ : Cube → Bool)
    (hσ : HasVerticalEnds σ) (hτ : HasVerticalEnds τ) : Finset Cube := by
  classical
  let E : Set Cube := {c | squareOfCube c ∈ S ∧ σ c ≠ τ c}
  have hE : E.Finite := by
    have hcolumn (x : Square) :
        {z : ℤ | column σ x z ≠ column τ x z}.Finite := by
      exact hmsosColumnChanges_finite (column σ x) (column τ x)
        (hσ x) (hτ x)
    have hcover : (⋃ x ∈ S, (fun z : ℤ => (x.1, x.2, z)) ''
        {z : ℤ | column σ x z ≠ column τ x z}).Finite :=
      S.finite_toSet.biUnion (fun x _ => (hcolumn x).image _)
    apply hcover.subset
    rintro c ⟨hcS, hchange⟩
    refine Set.mem_iUnion.mpr ⟨squareOfCube c, Set.mem_iUnion.mpr ⟨hcS, ?_⟩⟩
    refine ⟨c.2.2, ?_, ?_⟩
    · simpa [column, fiber, setCubeCoord, squareOfCube] using hchange
    · rfl
  exact hE.toFinset

/-- Membership in the finite changed-cube carrier is the literal change condition. -/
theorem mem_hmsosPlanarChangedCubesOn (S : Finset Square) (σ τ : Cube → Bool)
    (hσ : HasVerticalEnds σ) (hτ : HasVerticalEnds τ) (c : Cube) :
    c ∈ hmsosPlanarChangedCubesOn S σ τ hσ hτ ↔
      squareOfCube c ∈ S ∧ σ c ≠ τ c := by
  classical
  simp [hmsosPlanarChangedCubesOn, Set.Finite.mem_toFinset]

/-- A column differs exactly when one of its cube coordinates differs. -/
theorem hmsosColumn_ne_iff_exists_level (σ τ : Cube → Bool) (x : Square) :
    column σ x ≠ column τ x ↔ ∃ z : ℤ, column σ x z ≠ column τ x z := by
  constructor
  · intro h
    by_contra hn
    apply h
    funext z
    exact not_ne_iff.mp (not_exists.mp hn z)
  · rintro ⟨z, hz⟩ h
    exact hz (congrFun h z)

/-- The full planar mark has precisely its declared square support, when its changed-cube set
projects to that support. -/
theorem hmsosPlanarMarkSpin_planeDiffSupport
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (himage : d.2.image squareOfCube = d.1) :
    PlaneDiffSupport (hmsosPlanarMarkedSpin φ d)
      (TiltedIsing.columnHeight φ.spin) = (d.1 : Set Square) := by
  classical
  ext x
  rw [PlaneDiffSupport, Set.mem_setOf_eq, φ.sosSpin_columnHeight]
  rw [hmsosColumn_ne_iff_exists_level]
  constructor
  · rintro ⟨z, hz⟩
    have hc : (x.1, x.2, z) ∈ d.2 := by
      by_contra hc
      have heq : hmsosPlanarMarkedSpin φ d (x.1, x.2, z) =
          φ.spin (x.1, x.2, z) := by simp [hmsosPlanarMarkedSpin, hc]
      exact hz (by simpa [column, fiber, setCubeCoord] using heq)
    have hx : x ∈ d.2.image squareOfCube :=
      Finset.mem_image.mpr ⟨(x.1, x.2, z), hc, rfl⟩
    simpa [himage] using hx
  · intro hx
    have hx' : x ∈ d.2.image squareOfCube := by simpa [himage] using hx
    obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp hx'
    refine ⟨c.2.2, ?_⟩
    subst x
    have hc' : ((squareOfCube c).1, (squareOfCube c).2, c.2.2) ∈ d.2 := by
      simpa [squareOfCube] using hc
    simp [column, fiber, setCubeCoord, hmsosPlanarMarkedSpin, hc']

/-- The planar marked-state carrier over one support, including connectedness. -/
abbrev HmsosPlanarMarkFiberState (φ : PlanarFootprintReference) (S : Finset Square) :=
  {σ : Cube → Bool // IsAdmissiblePreimage σ (TiltedIsing.columnHeight φ.spin) ∧
    PlaneDiffSupport σ (TiltedIsing.columnHeight φ.spin) = (S : Set Square) ∧
    HMSOSLocalMonotonicity σ ∧ S.Nonempty ∧ SqStarConnected (S : Set Square)}

/-- Planar marked defects on one support are exactly the one-step fiber states on that support,
with the whole finite cube-change mark retained. -/
abbrev HmsosPlanarMarksOnSupport (φ : PlanarFootprintReference) (S : Finset Square) :=
  {d : HmsosPlanarDefectMark // d.1 = S ∧ HmsosPlanarMarkAdmissible φ d}

/-- The reference height graph has the required vertical ends. -/
theorem hmsosPlanarReferenceVerticalEnds (φ : PlanarFootprintReference) :
    HasVerticalEnds φ.spin := by
  intro x
  change HasEnds (fiber 2 φ.spin (x.1, x.2, 0))
  exact φ.ends 2 (x.1, x.2, 0)

/-- A finite planar mark has the same excess in the dot-and-arrow preimage convention and in the
full signed physical-bond convention (§2.2 [`sec:enumeration`]; §6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarMarkExcess_eq_preimageExcessOn
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hadm : HmsosPlanarMarkAdmissible φ d) :
    (preimageExcessOn (hmsosPlanarMarkedSpin φ d) d.1 : ℤ) =
      hmsosPlanarMarkExcess φ d := by
  let h := TiltedIsing.columnHeight φ.spin
  let σ := hmsosPlanarMarkedSpin φ d
  have hφ : sosSpin h = φ.spin := by
    funext c
    exact (footprintStack_graph φ.spin φ.monotone (φ.ends 2)
      (c.1, c.2.1) c.2.2).symm
  have hpre : IsAdmissiblePreimage σ h := by
    apply (admissiblePreimage_iff_tetris_eq σ h).2
    refine ⟨hadm.2.2.2.1, ?_⟩
    calc
      tetris 2 σ = φ.spin := hadm.2.2.2.2.2
      _ = sosSpin h := hφ.symm
  have hpreEnergy := preimageExcessOn_eq_finiteEnergyDiff σ h hpre d.1
  have hmarkEnergy := hmsosPlanarMarkExcess_eq_interfaceEnergyDiff φ d hadm
  have hmarkEnergy' : hmsosPlanarMarkExcess φ d =
      (interfaceEnergyOn σ (d.1 : Set Square) (by simp) hadm.2.2.2.1.1 : ℤ) -
        interfaceEnergyOn (sosSpin h) (d.1 : Set Square) (by simp)
          (sosSpin_hasVerticalEnds h) := by
    simpa only [σ, ← hφ] using hmarkEnergy
  exact hpreEnergy.trans hmarkEnergy'.symm

/-- Extract the complete finite cube-change mark from a planar fiber state. -/
noncomputable def hmsosPlanarMarkOfFiberState (φ : PlanarFootprintReference)
    (S : Finset Square) (σ : HmsosPlanarMarkFiberState φ S) : HmsosPlanarDefectMark :=
  (S, hmsosPlanarChangedCubesOn S σ.1 φ.spin σ.2.1.1.1
    (hmsosPlanarReferenceVerticalEnds φ))

/-- A fiber state and its extracted finite mark have exactly the same spin field. -/
theorem hmsosPlanarMarkOfFiberState_spin (φ : PlanarFootprintReference)
    (S : Finset Square) (σ : HmsosPlanarMarkFiberState φ S) (c : Cube) :
    hmsosPlanarMarkedSpin φ (hmsosPlanarMarkOfFiberState φ S σ) c = σ.1 c := by
  classical
  let C := (hmsosPlanarMarkOfFiberState φ S σ).2
  have hmem (c : Cube) : c ∈ C ↔
      squareOfCube c ∈ S ∧ σ.1 c ≠ φ.spin c := by
    exact mem_hmsosPlanarChangedCubesOn S σ.1 φ.spin σ.2.1.1.1
      (hmsosPlanarReferenceVerticalEnds φ) c
  have hchanged (c : Cube) : c ∈ C ↔ σ.1 c ≠ φ.spin c := by
    constructor
    · intro hc
      exact (hmem c).mp hc |>.2
    · intro hne
      have hcolumn : column σ.1 (squareOfCube c) ≠
          column (sosSpin (TiltedIsing.columnHeight φ.spin)) (squareOfCube c) := by
        intro heq
        exact hne (by
          have hz := congrFun heq c.2.2
          simpa [column, fiber, setCubeCoord, squareOfCube,
            φ.sosSpin_columnHeight] using hz)
      have hsquare : squareOfCube c ∈ S := by
        have hdiff : squareOfCube c ∈
            PlaneDiffSupport σ.1 (TiltedIsing.columnHeight φ.spin) := by
          change column σ.1 (squareOfCube c) ≠
            column (sosSpin (TiltedIsing.columnHeight φ.spin)) (squareOfCube c)
          exact hcolumn
        simpa [σ.2.2.1] using hdiff
      exact (hmem c).mpr ⟨hsquare, hne⟩
  change (if c ∈ C then !(φ.spin c) else φ.spin c) = σ.1 c
  by_cases hne : σ.1 c ≠ φ.spin c
  · have hc : c ∈ C := (hchanged c).mpr hne
    cases hσ : σ.1 c <;> cases hφ : φ.spin c <;>
      simp_all [hc]
  · have hsame : σ.1 c = φ.spin c := by simpa using hne
    have hc : c ∉ C := fun hc => hne ((hchanged c).mp hc)
    simp [hc, hsame]

/-- Convert a planar fiber state to its exact-support marked defect. -/
noncomputable def hmsosPlanarMarkOfFiberStateEquivMap (φ : PlanarFootprintReference)
    (S : Finset Square) (σ : HmsosPlanarMarkFiberState φ S) : HmsosPlanarMarksOnSupport φ S := by
  classical
  rcases σ.2 with ⟨hfiberPre, hsupp, hmono, hnonempty, hconn⟩
  let d := hmsosPlanarMarkOfFiberState φ S σ
  have himage : d.2.image squareOfCube = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp hx
      subst x
      have hdiff : column σ.1 (squareOfCube c) ≠
          column (sosSpin (TiltedIsing.columnHeight φ.spin)) (squareOfCube c) := by
        intro heq
        have hz := congrFun heq c.2.2
        exact ((mem_hmsosPlanarChangedCubesOn S σ.1 φ.spin hfiberPre.1.1
          (hmsosPlanarReferenceVerticalEnds φ) c).mp hc).2
          (by simpa [column, fiber, setCubeCoord, squareOfCube,
            φ.sosSpin_columnHeight] using hz)
      have hmem : squareOfCube c ∈ PlaneDiffSupport σ.1
          (TiltedIsing.columnHeight φ.spin) := by
        change column σ.1 (squareOfCube c) ≠
          column (sosSpin (TiltedIsing.columnHeight φ.spin)) (squareOfCube c)
        exact hdiff
      have hmem' : squareOfCube c ∈ (S : Set Square) := by
        simpa only [hsupp] using hmem
      simpa only [Finset.mem_coe] using hmem'
    · intro hx
      have hxSet : x ∈ (S : Set Square) := by
        simpa only [Finset.mem_coe] using hx
      have hmem : x ∈ PlaneDiffSupport σ.1 (TiltedIsing.columnHeight φ.spin) := by
        rw [hsupp]
        exact hxSet
      change column σ.1 x ≠
        column (sosSpin (TiltedIsing.columnHeight φ.spin)) x at hmem
      obtain ⟨z, hz⟩ := (hmsosColumn_ne_iff_exists_level σ.1
        (sosSpin (TiltedIsing.columnHeight φ.spin)) x).mp hmem
      let c : Cube := (x.1, x.2, z)
      have hc : squareOfCube c ∈ S ∧ σ.1 c ≠ φ.spin c := by
        refine ⟨hx, ?_⟩
        simpa [c, column, fiber, setCubeCoord, φ.sosSpin_columnHeight] using hz
      have hC := (mem_hmsosPlanarChangedCubesOn S σ.1 φ.spin hfiberPre.1.1
        (hmsosPlanarReferenceVerticalEnds φ) c).mpr hc
      exact Finset.mem_image.mpr ⟨c, hC, by simp [c, squareOfCube]⟩
  have hspin : hmsosPlanarMarkedSpin φ d = σ.1 := by
    funext c
    exact hmsosPlanarMarkOfFiberState_spin φ S σ c
  have hmarkPre : IsAdmissiblePreimage (hmsosPlanarMarkedSpin φ d)
      (TiltedIsing.columnHeight φ.spin) := by
    simpa only [hspin] using hfiberPre
  have hmark : HmsosPlanarMarkAdmissible φ d := by
    have hspin : hmsosPlanarMarkedSpin φ d = σ.1 := by
      funext c
      exact hmsosPlanarMarkOfFiberState_spin φ S σ c
    have hmonoMark : HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin φ d) := by
      rw [hspin]
      exact hmono
    have htetMark : tetris 2 (hmsosPlanarMarkedSpin φ d) = φ.spin := by
      rw [hspin]
      have h := (admissiblePreimage_iff_tetris_eq σ.1
        (TiltedIsing.columnHeight φ.spin)).mp hfiberPre
      simpa [φ.sosSpin_columnHeight] using h.2
    refine ⟨hnonempty, hconn, himage, hmarkPre.1, hmonoMark, htetMark⟩
  exact ⟨d, rfl, hmark⟩

/-- Turn an admissible planar mark into the fiber state it encodes. -/
noncomputable def hmsosPlanarFiberStateOfMark (φ : PlanarFootprintReference)
    (S : Finset Square) (d : HmsosPlanarMarksOnSupport φ S) :
    HmsosPlanarMarkFiberState φ S := by
  classical
  have hd := d.2.2
  rcases hd with ⟨hnonempty, hconn, himage, hadm, hmono, htet⟩
  have hpre : IsAdmissiblePreimage (hmsosPlanarMarkedSpin φ d.1)
      (TiltedIsing.columnHeight φ.spin) := by
    apply (admissiblePreimage_iff_tetris_eq _ _).mpr
    refine ⟨hadm, ?_⟩
    rw [htet, φ.sosSpin_columnHeight]
  have hS : d.1.1 = S := d.2.1
  have hps : PlaneDiffSupport (hmsosPlanarMarkedSpin φ d.1)
      (TiltedIsing.columnHeight φ.spin) = (S : Set Square) := by
    rw [hmsosPlanarMarkSpin_planeDiffSupport φ d.1 himage, hS]
  have hnonemptyS : S.Nonempty := hS ▸ hnonempty
  have hconnS : SqStarConnected (S : Set Square) := by
    simpa [hS] using hconn
  exact ⟨hmsosPlanarMarkedSpin φ d.1,
    ⟨hpre, hps, hmono, hnonemptyS, hconnS⟩⟩

/-- The fixed-support bijection between full planar marks and fiber states. -/
noncomputable def hmsosPlanarMarkFiberEquiv (φ : PlanarFootprintReference) (S : Finset Square) :
    HmsosPlanarMarkFiberState φ S ≃ HmsosPlanarMarksOnSupport φ S where
  toFun := hmsosPlanarMarkOfFiberStateEquivMap φ S
  invFun := hmsosPlanarFiberStateOfMark φ S
  left_inv σ := by
    apply Subtype.ext
    change hmsosPlanarMarkedSpin φ (hmsosPlanarMarkOfFiberState φ S σ) = σ.1
    funext c
    exact hmsosPlanarMarkOfFiberState_spin φ S σ c
  right_inv d := by
    apply Subtype.ext
    rcases d with ⟨⟨S', C⟩, hd⟩
    rcases hd with ⟨hS, hmark⟩
    change S' = S at hS
    subst S'
    rcases hmark with ⟨hnonempty, hconn, himage, hadm, hmono, htet⟩
    apply Prod.ext
    · rfl
    · ext c
      change c ∈ hmsosPlanarChangedCubesOn S
        (hmsosPlanarMarkedSpin φ (S, C)) φ.spin hadm.1
        (hmsosPlanarReferenceVerticalEnds φ) ↔ c ∈ C
      rw [mem_hmsosPlanarChangedCubesOn]
      constructor
      · intro hc
        exact (by simpa [hmsosPlanarMarkedSpin] using hc.2)
      · intro hc
        have hx : squareOfCube c ∈ S := by
          have hi : squareOfCube c ∈ C.image squareOfCube :=
            Finset.mem_image.mpr ⟨c, hc, rfl⟩
          simpa [himage] using hi
        refine ⟨hx, ?_⟩
        simp [hmsosPlanarMarkedSpin, hc]

/-- On one embedded support, a quotient fiber mark is equivalent to the full finite planar
spin-change mark. The quotient state is first cut and pasted through the chart; the planar
state-to-mark equivalence then retains every changed cube, not only its restriction to an
observation window (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosPlanarPeriodicFiberMarkEquiv
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (S : Finset Square)
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S)
    (hplanar : IsPlanarDefectSupport S) :
    HmsosConditionalLocalityPlanarFiberState ψ S ≃
      HmsosPlanarMarksOnSupport (periodicSortingPlanarReference ψ) S := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let φ := periodicSortingPlanarReference ψ
  let hbase : HMSOSLocalMonotonicity (sosSpin ψ.quotientHeight.val) := by
    rw [ψ.quotientHeight_spin]
    exact ⟨hmsos_antitone_of_monotone3 ψ.sortSpin_monotone 0,
      hmsos_antitone_of_monotone3 ψ.sortSpin_monotone 1⟩
  let hheight : TiltedIsing.columnHeight φ.spin = ψ.quotientHeight.val :=
    periodicSortingPlanarReference_height ψ
  let e := quotientPlanarHmsosFiberEquiv Q ψ.quotientHeight S hS hbase
  let cast : {σ : Cube → Bool //
      IsAdmissiblePreimage σ ψ.quotientHeight.val ∧
        PlaneDiffSupport σ ψ.quotientHeight.val = (S : Set Square) ∧
          HMSOSLocalMonotonicity σ} ≃ HmsosConditionalLocalityPlanarLiftState ψ S := {
    toFun σ := ⟨σ.1, by
      rcases σ.2 with ⟨hpre, hsupp, hmono⟩
      exact ⟨hheight.symm ▸ hpre, hheight.symm ▸ hsupp, hmono⟩⟩
    invFun σ := ⟨σ.1, by
      rcases σ.2 with ⟨hpre, hsupp, hmono⟩
      exact ⟨hheight ▸ hpre, hheight ▸ hsupp, hmono⟩⟩
    left_inv σ := by apply Subtype.ext; rfl
    right_inv σ := by apply Subtype.ext; rfl
  }
  let enrich : HmsosConditionalLocalityPlanarLiftState ψ S ≃
      HmsosPlanarMarkFiberState φ S := {
    toFun σ := ⟨σ.1, σ.2.1, σ.2.2.1, σ.2.2.2,
      hplanar.1, hplanar.2⟩
    invFun σ := ⟨σ.1, ⟨σ.2.1, σ.2.2.1, σ.2.2.2.1⟩⟩
    left_inv σ := by apply Subtype.ext; rfl
    right_inv σ := by apply Subtype.ext; rfl
  }
  exact e.trans (cast.trans (enrich.trans (hmsosPlanarMarkFiberEquiv φ S)))

/-- The fixed-support quotient fiber and its full planar marked defect have identical excesses.
This composes `quotientPlanarFiberEquiv_excess` with the per-mark physical-bond identity above. -/
theorem hmsosPlanarPeriodicFiberMarkEquiv_excess
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (S : Finset Square)
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S)
    (hplanar : IsPlanarDefectSupport S)
    (s : HmsosConditionalLocalityPlanarFiberState ψ S) :
    (quotientFiberExcess (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight s.val : ℤ) =
      hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ)
        (hmsosPlanarPeriodicFiberMarkEquiv ψ S hS hplanar s).1 := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let φ := periodicSortingPlanarReference ψ
  let hbase : HMSOSLocalMonotonicity (sosSpin ψ.quotientHeight.val) := by
    rw [ψ.quotientHeight_spin]
    exact ⟨hmsos_antitone_of_monotone3 ψ.sortSpin_monotone 0,
      hmsos_antitone_of_monotone3 ψ.sortSpin_monotone 1⟩
  let hheight : TiltedIsing.columnHeight φ.spin = ψ.quotientHeight.val :=
    periodicSortingPlanarReference_height ψ
  let e := quotientPlanarHmsosFiberEquiv Q ψ.quotientHeight S hS hbase
  let cast : {σ : Cube → Bool //
      IsAdmissiblePreimage σ ψ.quotientHeight.val ∧
        PlaneDiffSupport σ ψ.quotientHeight.val = (S : Set Square) ∧
          HMSOSLocalMonotonicity σ} ≃ HmsosConditionalLocalityPlanarLiftState ψ S := {
    toFun σ := ⟨σ.1, by
      rcases σ.2 with ⟨hpre, hsupp, hmono⟩
      exact ⟨hheight.symm ▸ hpre, hheight.symm ▸ hsupp, hmono⟩⟩
    invFun σ := ⟨σ.1, by
      rcases σ.2 with ⟨hpre, hsupp, hmono⟩
      exact ⟨hheight ▸ hpre, hheight ▸ hsupp, hmono⟩⟩
    left_inv σ := by apply Subtype.ext; rfl
    right_inv σ := by apply Subtype.ext; rfl
  }
  let enrich : HmsosConditionalLocalityPlanarLiftState ψ S ≃
      HmsosPlanarMarkFiberState φ S := {
    toFun σ := ⟨σ.1, σ.2.1, σ.2.2.1, σ.2.2.2,
      hplanar.1, hplanar.2⟩
    invFun σ := ⟨σ.1, ⟨σ.2.1, σ.2.2.1, σ.2.2.2.1⟩⟩
    left_inv σ := by apply Subtype.ext; rfl
    right_inv σ := by apply Subtype.ext; rfl
  }
  let d := hmsosPlanarPeriodicFiberMarkEquiv ψ S hS hplanar s
  have hspin₁ : hmsosPlanarMarkedSpin φ d.1 = (e s).val := by
    change hmsosPlanarMarkedSpin φ
      (hmsosPlanarMarkOfFiberState φ S (enrich (cast (e s)))) = (e s).val
    funext c
    exact hmsosPlanarMarkOfFiberState_spin φ S (enrich (cast (e s))) c
  let qstate :=
    (quotientPlanarFiberEquiv Q ψ.quotientHeight S hS
      ⟨s.val, s.property.1⟩).val
  have hspin : hmsosPlanarMarkedSpin φ d.1 = qstate := by
    calc
      hmsosPlanarMarkedSpin φ d.1 = (e s).val := hspin₁
      _ = qstate := rfl
  have henergy := quotientPlanarFiberEquiv_excess Q ψ.quotientHeight S hS
    ⟨s.val, s.property.1⟩
  have hmarkPre := hmsosPlanarMarkExcess_eq_preimageExcessOn φ d.1 d.2.2
  have hmarkPre' : (preimageExcessOn qstate S : ℤ) = hmsosPlanarMarkExcess φ d.1 := by
    simpa only [hspin, d.2.1] using hmarkPre
  have hmarkPre'' :
      (preimageExcessOn
        (quotientPlanarFiberEquiv Q ψ.quotientHeight S hS
          ⟨s.val, s.property.1⟩).val S : ℤ) = hmsosPlanarMarkExcess φ d.1 := by
    simpa only [qstate] using hmarkPre'
  exact (congrArg (fun x : ℕ => (x : ℤ)) henergy).trans hmarkPre''

/-- The source list of the finite allowed family, modulo one common
diagonal lift, observed on the finite triangle window A. -/
def hmsosPlanarRadiusGasObservation (φ : PlanarFootprintReference) (o : HexVertex)
    (r : ℕ) (A : Finset HexVertex) (F : HmsosPlanarRadiusGasState φ o r) :
    HmsosPlanarCommonList :=
  Quotient.mk _ (F.1.filter fun d => ∃ v ∈ A, ∃ t ∈ footprintStackPattern φ.spin d.1,
    v = t.1 ∨ v = t.2)

/-- The actual planar restricted marked kernel, §6.3.1 [`sec:hmsos-reconstruction`].
The normalization is the full sum over the allowed finite families.
The statement below requires it to be a probability law in the source
large-β regime; finiteness is not supplied as a new source premise. -/
def hmsosPlanarRadiusKernel (β : ℝ) (φ : PlanarFootprintReference)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) : Measure HmsosPlanarCommonList :=
  (∑' F, hmsosPlanarRadiusGasWeight β φ o r F)⁻¹ •
    Measure.sum (fun F : HmsosPlanarRadiusGasState φ o r =>
      hmsosPlanarRadiusGasWeight β φ o r F •
        Measure.dirac (hmsosPlanarRadiusGasObservation φ o r A F))

/-- Change from sorting coordinates to the original physical diagonal
triangles, induced by `footprintSortCube (x,y,z)=(z,x,y)`.
The black/white offsets are forced by `plaquetteEdge`. -/
def hmsosSortHex (v : HexVertex) : HexVertex :=
  ((-v.1.2 - 1, v.1.1 - v.1.2 - if v.2 then 0 else 1), v.2)

/-- The coordinate map is the actual projected cyclic cube permutation,
including the triangle offsets at every plaquette orientation. -/
theorem hmsosSortHex_plaquetteEdge (c : Cube) (i : Fin 3) :
    (hmsosSortHex (plaquetteEdge c i).1, hmsosSortHex (plaquetteEdge c i).2) =
      plaquetteEdge (footprintSortCube c) ⟨(i.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ := by
  fin_cases i <;>
    simp [hmsosSortHex, plaquetteEdge, footprintSortCube, diagProj,
      blackVertex, whiteVertex, Prod.sub_def, Prod.mk.injEq] <;> omega

/-- Canonical quotient on the source diagonal triangles, with the
explicit sorting-coordinate change retained. -/
def hmsosPlanarTriangleProjection (n Θ₁ Θ₂ : ℕ+) (v : HexVertex) :
    QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
  quotientHex (diagonalLattice n Θ₁ Θ₂) (hmsosSortHex v)

/-- Equality of the actual local reference tilings, in a common diagonal
patch. No equality of an auxiliary gas or activity is assumed. -/
def HmsosPlanarPeriodicReferenceAgreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PlanarFootprintReference) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : HexVertex) (r : ℕ) : Prop :=
  ∀ e : HexVertex × HexVertex,
    e.1 ∈ honeycomb.ball o (r : ℕ∞) ∨ e.2 ∈ honeycomb.ball o (r : ℕ∞) →
      (e ∈ φ.tiling ↔ e ∈ surfacePlaquetteImage ψ.sortSpin)

/-- The existing periodic restricted gas observed through its full sheet
pullback, with common-lift classes as in the native planar kernel. -/
def hmsosPulledBackPeriodicRadiusKernel {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β) : Measure HmsosPlanarCommonList :=
  ((hmsosRadiusTruncatedStatePMF_of_summable β ψ
    (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r
    ⟨hmsosConditionalLocalityBetaThreshold, hβ,
      hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ hβ⟩).map
    (fun σ => (Quotient.mk hmsosPlanarCommonListSetoid
      (hmsosEmbeddedPeriodicList ψ σ.val
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S) : HmsosPlanarCommonList))).toMeasure

/-! The source's fixed-radius lifting claim is stated under its standing
compact-positive-slope regime (§3.1.3 [`sec:periodic-hmsos`]), so the threshold may
depend on both the radius and that compact set. The chart is a coordinate
ball in the transverse cover; graph-radius footprints lie in such a ball
by the local metric comparison. -/

/-- `prop:hmsos-conditional-locality#planar-kernel-identification`, geometric chart clause,
restated with the standing slope regime (§6.3.1 [`sec:hmsos-reconstruction`]; §3.1.3 [`sec:periodic-hmsos`]). -/
def HmsosPlanarKernelIdentificationChartStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (r : ℕ),
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ center : Square,
        Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
          {x | |x.1 - center.1| + |x.2 - center.2| ≤ (r + 5 : ℤ)}

/-- Compact positive slopes give a linear transverse systole. The coordinate length is at least
`c(K)n` for every nonzero transverse period, using the generators `(0, Θ₁)` and `(-n, Θ₂)`
(§3.1.3 [`sec:periodic-hmsos`]). -/
theorem hmsosPlanar_transverseSystoleLowerBound
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ v : HexCoord, v ≠ 0 → v ∈ transverseLattice n Θ₁ Θ₂ →
        c * (n : ℕ) ≤ coordinateLength (realHex v) := by
  obtain ⟨c, hc, hshort⟩ := compactSlopes_shortest_coordinate K hK
  refine ⟨c, hc, ?_⟩
  intro n Θ₁ Θ₂ hs v hne hv
  exact (hshort n Θ₁ Θ₂ hs v hne).1 hv

/-- Coordinate balls of radius `R` have one transverse quotient lift whenever their diameter is
below the compact-slope systole. -/
theorem hmsosPlanar_transverseCoordinateBall_injOn
    {K : Set (ℝ × ℝ)}
    (c : ℝ)
    (hshort : ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ v : HexCoord, v ≠ 0 → v ∈ transverseLattice n Θ₁ Θ₂ →
        c * (n : ℕ) ≤ coordinateLength (realHex v))
    (n Θ₁ Θ₂ : ℕ+) (hs :
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K)
    (R : ℕ) (center : Square)
    (hdiam : 2 * (R : ℝ) < c * (n : ℕ)) :
    Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      {x | |x.1 - center.1| + |x.2 - center.2| ≤ (R : ℤ)} := by
  intro x hx y hy hquot
  have hperiod : x - y ∈ transverseLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp hquot
  by_contra hne
  have hlower := hshort n Θ₁ Θ₂ hs (x - y) (sub_ne_zero.mpr hne) hperiod
  have hx' : |x.1 - center.1| + |x.2 - center.2| ≤ (R : ℤ) := hx
  have hy' : |y.1 - center.1| + |y.2 - center.2| ≤ (R : ℤ) := hy
  have h₁ := abs_sub_le x.1 center.1 y.1
  have h₂ := abs_sub_le x.2 center.2 y.2
  rw [abs_sub_comm center.1 y.1] at h₁
  rw [abs_sub_comm center.2 y.2] at h₂
  have hcoord : |x.1 - y.1| + |x.2 - y.2| ≤ 2 * (R : ℤ) := by
    linarith
  have hcoordR : coordinateLength (realHex (x - y)) ≤ 2 * (R : ℝ) := by
    change |((x.1 - y.1 : ℤ) : ℝ)| + |((x.2 - y.2 : ℤ) : ℝ)| ≤ _
    exact_mod_cast hcoord
  linarith

/-- Planar chart threshold: for each fixed coordinate radius and compact positive-slope
set, every sufficiently large transverse torus has an injective lift of that ball. -/
theorem hmsosPlanarKernelIdentificationChartStatement_proof :
  HmsosPlanarKernelIdentificationChartStatement := by
  intro K hK r
  obtain ⟨c, hc, hshort⟩ := hmsosPlanar_transverseSystoleLowerBound K hK
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * ((r + 5 : ℕ) : ℝ) / c)
  refine ⟨n₀, ?_⟩
  intro n Θ₁ Θ₂ hn hs center
  have hN : 2 * ((r + 5 : ℕ) : ℝ) / c < (n₀ : ℝ) := hn₀
  have hnn : (n₀ : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
  have hdiam : 2 * ((r + 5 : ℕ) : ℝ) < c * (n : ℕ) := by
    have h₁ : 2 * ((r + 5 : ℕ) : ℝ) < c * (n₀ : ℝ) := by
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp hN
    have h₂ : c * (n₀ : ℝ) ≤ c * (n : ℕ) :=
      mul_le_mul_of_nonneg_left hnn hc.le
    exact h₁.trans_le h₂
  exact hmsosPlanar_transverseCoordinateBall_injOn c hshort
    n Θ₁ Θ₂ hs (r + 5) center hdiam

/-- Full plane/torus kernel identity from the source, with the standing slope regime made
explicit. The chart and component-lift clauses are included as the source proof's finite lift;
the normalized marked-law equality is the final clause (§6.3.1 [`sec:hmsos-reconstruction`]). -/
def HmsosPlanarKernelIdentificationStatement : Prop :=
  ∃ β₀ : ℝ, ∃ hβ₀ : hmsosConditionalLocalityBetaThreshold ≤ β₀,
    0 < β₀ ∧ ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K → ∀ r : ℕ,
      ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
        ∀ (β : ℝ) (hβ : β₀ ≤ β)
          (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
          (o : HexVertex) (A : Finset HexVertex),
          (∀ v ∈ A, v ∈ honeycomb.ball o ((r / 2 : ℕ) : ℕ∞)) →
          ∃ S : Finset Square,
            Set.InjOn (fun x : Square =>
              (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) (nbhd2 (S : Set Square)) ∧
            (∀ σ : HmsosRadiusTruncatedStateSpace ψ
                (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
              ∀ D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
                (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
                  ψ.quotientHeight σ.val),
                let E := S.filter fun x => QuotientAddGroup.mk x ∈ D
                E.Nonempty ∧ SqStarConnected (E : Set Square) ∧
                  E.image (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D) ∧
            IsProbabilityMeasure
              (hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r) ∧
            hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
              hmsosPulledBackPeriodicRadiusKernel β ψ A o r S (hβ₀.trans hβ)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement — `HmsosPlanarKernelIdentificationStatement`

Lean statement, verbatim: the definition immediately above.

* Large temperature: `β₀`, `hβ₀`, `0 < β₀`, and `hβ : β₀ ≤ β`.
* slope regime and fixed radius: `K` with `CompactPositiveSlopes K` comes first, then `r`
 and `n₀(r,K)`; the period quantifiers include both `n₀ ≤ n` and slope membership in `K`.
* Local window: `o`, `A`, and the half-ball condition. The planar reference is the canonical
 sorting-coordinate lift `periodicSortingPlanarReference ψ`, so no reference-agreement premise
 is added to the source statement.
* Transverse chart: `S` and injectivity on `nbhd2 S`.
* No noncontractible defects in the cutoff: each quotient support component has a nonempty
 connected finite lift `E` with exact image `D`.
* Kernel identity: probability normalization of the planar law and equality to the pulled-back
 periodic truncated law.

The independently compiled chart clause is `HmsosPlanarKernelIdentificationChartStatement`,
proved by `hmsosPlanarKernelIdentificationChartStatement_proof`. The full statement is proved by
`hmsosPlanarKernelIdentification` (`HmsosPhysicalLocalLimitPlanarKernelIdentification.lean`).
-/
