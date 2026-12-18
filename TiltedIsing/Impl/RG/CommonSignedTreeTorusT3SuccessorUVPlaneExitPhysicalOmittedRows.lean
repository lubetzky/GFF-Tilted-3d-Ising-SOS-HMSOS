-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneMaskComplement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedWindows
import Mathlib.Tactic

/-! # The independent plane exit as the sum of its omitted rows

The exact tagged complement of the plane window is the signed sum of the
original `(alpha, x, h)` rows whose nested address `h` lies outside the retained
window. In particular the retained (short) rows cancel exactly, so that the
absolute coefficient mass of the exit is dominated by the absolute mass of the
omitted rows alone.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- Absolute coefficient mass of a tagged polynomial whose coefficients are
`c` times a sum of tagged rows is at most the absolute row mass, when `‖c‖ ≤ 1`. -/
theorem sum_norm_coeff_le_of_rows {ι : Type*} [DecidableEq (Option ι →₀ ℕ)]
    (P : MvPolynomial (Option ι) ℂ)
    {T : Type*} [Fintype T] (deg : T → Option ι →₀ ℕ) (val : T → ℂ) (c : ℂ)
    (hc : ‖c‖ ≤ 1)
    (hcoeff : ∀ ν, P.coeff ν = c * ∑ t, if deg t = ν then val t else 0) :
    ∑ ν ∈ P.support, ‖P.coeff ν‖ ≤ ∑ t, ‖val t‖ := by
  classical
  have hterm (ν : Option ι →₀ ℕ) :
      ‖P.coeff ν‖ ≤ ∑ t, if deg t = ν then ‖val t‖ else 0 := by
    rw [hcoeff ν, norm_mul]
    calc
      ‖c‖ * ‖∑ t, if deg t = ν then val t else 0‖ ≤
          1 * ‖∑ t, if deg t = ν then val t else 0‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ ∑ t, ‖if deg t = ν then val t else 0‖ := by
        rw [one_mul]
        exact norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  calc
    ∑ ν ∈ P.support, ‖P.coeff ν‖ ≤ ∑ ν ∈ P.support, ∑ t, if deg t = ν then ‖val t‖ else 0 :=
      Finset.sum_le_sum fun ν _ => hterm ν
    _ = ∑ t, ∑ ν ∈ P.support, if deg t = ν then ‖val t‖ else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ t, ‖val t‖ := by
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.sum_ite_eq]
      split_ifs <;> simp

/-- The same bound restricted to the tagged monomials satisfying a predicate `Pν`. -/
theorem sum_norm_coeff_filter_le_of_rows {ι : Type*} [DecidableEq (Option ι →₀ ℕ)]
    (P : MvPolynomial (Option ι) ℂ) (Pν : (Option ι →₀ ℕ) → Prop)
    {T : Type*} [Fintype T] (deg : T → Option ι →₀ ℕ) (val : T → ℂ) (c : ℂ)
    (hc : ‖c‖ ≤ 1)
    (hcoeff : ∀ ν, P.coeff ν = c * ∑ t, if deg t = ν then val t else 0) :
    ∑ ν ∈ P.support.filter Pν, ‖P.coeff ν‖ ≤ ∑ t, if Pν (deg t) then ‖val t‖ else 0 := by
  classical
  have hterm (ν : Option ι →₀ ℕ) :
      ‖P.coeff ν‖ ≤ ∑ t, if deg t = ν then ‖val t‖ else 0 := by
    rw [hcoeff ν, norm_mul]
    calc
      ‖c‖ * ‖∑ t, if deg t = ν then val t else 0‖ ≤
          1 * ‖∑ t, if deg t = ν then val t else 0‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ ∑ t, ‖if deg t = ν then val t else 0‖ := by
        rw [one_mul]
        exact norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
  calc
    ∑ ν ∈ P.support.filter Pν, ‖P.coeff ν‖ ≤
        ∑ ν ∈ P.support.filter Pν, ∑ t, if deg t = ν then ‖val t‖ else 0 :=
      Finset.sum_le_sum fun ν _ => hterm ν
    _ = ∑ t, ∑ ν ∈ P.support.filter Pν, if deg t = ν then ‖val t‖ else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ t, if Pν (deg t) then ‖val t‖ else 0 := by
      apply Finset.sum_le_sum
      intro t _
      rw [Finset.sum_ite_eq]
      by_cases h1 : deg t ∈ P.support.filter Pν
      · rw [if_pos h1]
        have := (Finset.mem_filter.mp h1).2
        rw [if_pos this]
      · rw [if_neg h1]
        split_ifs <;> simp

private theorem sum_subtype_eq_sum_ite {T : Type*} [Fintype T] (P : T → Prop) (F : T → ℂ) :
    ∑ a : {a // P a}, F a.val = ∑ a, if P a then F a else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) F).symm

/-- The coefficient of the exact plane exit is the signed sum of the original
`(α, x, h)` rows whose nested address lies outside the retained window `kept`.
The retained rows cancel between the complete and the retained polynomial. -/
theorem uvPlaneTaggedSectionMaskComplement_coeff_eq_omittedRows
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n b d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (hS : kept.self ⊆ full.self) (hB : kept.branch ⊆ full.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ full.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ full.internal d.2.pairs)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (ν : Option ι →₀ ℕ) :
    let raw := physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J
    let fastRow (h : UVPlaneFastRawAddress A orders b) (w : SourceWord)
        (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → Pt) :=
      if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0
    let degree (h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)) :=
      h.multidegree (UVPlaneFastRawAddress.multidegree tag)
    let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
    (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).coeff ν =
      (Nat.factorial 4 : ℂ)⁻¹ *
        ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
          ∑ h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b),
            if degree h = ν then
              (if h.inWindow kept then 0 else
                wedge α x * h.weight g fastRow
                  (fun i => (α i, (x i).val)) (fun _ _ => 1))
            else 0 := by
  classical
  intro raw fastRow degree wedge
  have hdecomp := uvPlaneTaggedSectionPolynomial_eq_mask_add_complements_of_subset
    full kept g hS hB hIS hIB raw V ix emit I
  have hexit : (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).coeff ν =
      (uvPlaneTaggedSectionPolynomial full g raw V ix emit I).coeff ν -
        (uvPlaneTaggedSectionPolynomial kept g raw V ix emit I).coeff ν := by
    have h := congrArg (fun P : MvPolynomial (Option ι) ℂ => P.coeff ν) hdecomp
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
    rw [h]
    ring
  have hfull := uvPlaneTaggedSectionPolynomial_coeff_eq_nestedRows full g C loc lift A amp tag
    orders sites J V ix emit I ν
  have hkept := uvPlaneTaggedSectionPolynomial_coeff_eq_nestedRows kept g C loc lift A amp tag
    orders sites J V ix emit I ν
  simp only at hfull hkept
  let N := UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)
  let deg := UVPlaneFastRawAddress.multidegree (A := A) (O := orders) (d := b) tag
  have key (α : Fin 4 → JetLeg) (x : Fin 4 → V) :
      (∑ h : N, if h.multidegree deg = ν then
          wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0) -
        (∑ h : UVPlaneQuartetNestedAddress kept (UVPlaneFastRawAddress A orders b),
          if h.multidegree deg = ν then
            wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0) =
        ∑ h : N, if h.multidegree deg = ν then
          (if h.inWindow kept then 0 else
            wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)) else 0 := by
    let Fk (a : N) : ℂ :=
      if a.multidegree deg = ν then
        a.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0
    have hwin : (∑ a : UVPlaneQuartetNestedAddress kept (UVPlaneFastRawAddress A orders b),
        if a.multidegree deg = ν then
          a.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0) =
        (∑ a : N, Fk a) - ∑ a : {a : N // ¬ a.inWindow kept}, Fk a.val := by
      have h := uvPlaneQuartetNested_sum_eq_complete_sub_omitted
        (F := kept) (G := full) (H := UVPlaneFastRawAddress A orders b) hS hB hIS hIB deg ν g
        fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)
      simp only at h
      simp only [Fk]
      convert h using 3 <;> (split_ifs <;> rfl)
    have e1 : (∑ h : N, if h.multidegree deg = ν then
        wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0) =
        wedge α x * ∑ a : N, Fk a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases h1 : h.multidegree deg = ν <;> simp [Fk, h1]
    have e2 : (∑ h : UVPlaneQuartetNestedAddress kept (UVPlaneFastRawAddress A orders b),
        if h.multidegree deg = ν then
          wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0) =
        wedge α x * ∑ a : UVPlaneQuartetNestedAddress kept (UVPlaneFastRawAddress A orders b),
          if a.multidegree deg = ν then
            a.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases h1 : h.multidegree deg = ν <;> simp [h1]
    have e3 : (∑ h : N, if h.multidegree deg = ν then
          (if h.inWindow kept then 0 else
            wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)) else 0) =
        wedge α x * ∑ a : {a : N // ¬ a.inWindow kept}, Fk a.val := by
      have hs : (∑ a : {a : N // ¬ a.inWindow kept}, Fk a.val) =
          ∑ a : N, if ¬ a.inWindow kept then Fk a else 0 :=
        by convert sum_subtype_eq_sum_ite (fun a : N => ¬ a.inWindow kept) Fk
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases h1 : h.multidegree deg = ν <;> by_cases h2 : h.inWindow kept <;> simp [Fk, h1, h2]
    rw [e1, e2, e3, hwin]
    ring
  rw [hexit, hfull, hkept, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact key α x

/-- The absolute coefficient mass of the plane exit on its own tagged support is at most
the absolute mass of its omitted `(α, x, h)` rows. -/
theorem uvPlaneTaggedSectionMaskComplement_support_coeffMass_le_omittedRows
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n b d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (hS : kept.self ⊆ full.self) (hB : kept.branch ⊆ full.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ full.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ full.internal d.2.pairs)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) :
    let raw := physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J
    let fastRow (h : UVPlaneFastRawAddress A orders b) (w : SourceWord)
        (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → Pt) :=
      if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0
    let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
    (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).support,
      ‖(uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).coeff ν‖) ≤
      ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
        ∑ h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b),
          if h.inWindow kept then 0 else
            ‖wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)‖ := by
  classical
  intro raw fastRow wedge
  let N := UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)
  let val (t : (Fin 4 → JetLeg) × (Fin 4 → V) × N) : ℂ :=
    if t.2.2.inWindow kept then 0 else
      wedge t.1 t.2.1 * t.2.2.weight g fastRow (fun i => (t.1 i, (t.2.1 i).val)) (fun _ _ => 1)
  have hcoeff (ν : Option ι →₀ ℕ) :
      (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).coeff ν =
        (Nat.factorial 4 : ℂ)⁻¹ * ∑ t : (Fin 4 → JetLeg) × (Fin 4 → V) × N,
          if t.2.2.multidegree (UVPlaneFastRawAddress.multidegree tag) = ν then val t else 0 := by
    rw [uvPlaneTaggedSectionMaskComplement_coeff_eq_omittedRows full kept g hS hB hIS hIB C loc
      lift A amp tag orders sites J V ix emit I ν]
    congr 1
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : a.multidegree (UVPlaneFastRawAddress.multidegree tag) = ν <;>
      by_cases h2 : a.inWindow kept <;> simp [val, h1, h2, wedge, fastRow]
  have hc : ‖(Nat.factorial 4 : ℂ)⁻¹‖ ≤ 1 := by norm_num [Nat.factorial]
  have h := sum_norm_coeff_le_of_rows
    (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I)
    (fun t : (Fin 4 → JetLeg) × (Fin 4 → V) × N =>
      t.2.2.multidegree (UVPlaneFastRawAddress.multidegree tag)) val _ hc hcoeff
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  by_cases hw : a.inWindow kept <;> simp [val, hw]

/-- The absolute coefficient mass of the plane exit on its own tagged support is at most
the absolute mass of its omitted `(α, x, h)` rows. -/
theorem uvPlaneTaggedSectionMaskComplement_support_filter_coeffMass_le_omittedRows
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n b d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (hS : kept.self ⊆ full.self) (hB : kept.branch ⊆ full.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ full.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ full.internal d.2.pairs)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (Pν : (Option ι →₀ ℕ) → Prop) :
    let raw := physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J
    let fastRow (h : UVPlaneFastRawAddress A orders b) (w : SourceWord)
        (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → Pt) :=
      if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0
    let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
    (∑ ν ∈ (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).support.filter Pν,
      ‖(uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).coeff ν‖) ≤
      ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
        ∑ h : UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b),
          if h.inWindow kept then 0 else
            if Pν (h.multidegree (UVPlaneFastRawAddress.multidegree tag)) then
              ‖wedge α x * h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)‖
            else 0 := by
  classical
  intro raw fastRow wedge
  let N := UVPlaneQuartetNestedAddress full (UVPlaneFastRawAddress A orders b)
  let val (t : (Fin 4 → JetLeg) × (Fin 4 → V) × N) : ℂ :=
    if t.2.2.inWindow kept then 0 else
      wedge t.1 t.2.1 * t.2.2.weight g fastRow (fun i => (t.1 i, (t.2.1 i).val)) (fun _ _ => 1)
  have hcoeff (ν : Option ι →₀ ℕ) :
      (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I).coeff ν =
        (Nat.factorial 4 : ℂ)⁻¹ * ∑ t : (Fin 4 → JetLeg) × (Fin 4 → V) × N,
          if t.2.2.multidegree (UVPlaneFastRawAddress.multidegree tag) = ν then val t else 0 := by
    rw [uvPlaneTaggedSectionMaskComplement_coeff_eq_omittedRows full kept g hS hB hIS hIB C loc
      lift A amp tag orders sites J V ix emit I ν]
    congr 1
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun a _ => ?_
    by_cases h1 : a.multidegree (UVPlaneFastRawAddress.multidegree tag) = ν <;>
      by_cases h2 : a.inWindow kept <;> simp [val, h1, h2, wedge, fastRow]
  have hc : ‖(Nat.factorial 4 : ℂ)⁻¹‖ ≤ 1 := by norm_num [Nat.factorial]
  have h := sum_norm_coeff_filter_le_of_rows
    (uvPlaneTaggedSectionMaskComplement full kept g raw V ix emit I) Pν
    (fun t : (Fin 4 → JetLeg) × (Fin 4 → V) × N =>
      t.2.2.multidegree (UVPlaneFastRawAddress.multidegree tag)) val _ hc hcoeff
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  by_cases hw : a.inWindow kept <;> by_cases hP : Pν (a.multidegree (UVPlaneFastRawAddress.multidegree tag)) <;> simp [val, hw, hP]

end TiltedIsing.Impl.RG.Packet3
