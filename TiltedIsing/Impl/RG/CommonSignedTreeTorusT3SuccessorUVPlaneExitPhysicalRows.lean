-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTaggedSection

/-! # Coefficient rows for the physical plane exit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

local notation "Pt" => ℤ × ℤ

/-- Expand the coefficient of a tagged section polynomial over its
original ordered quartet and nested plane-history addresses. The
section-coordinate and factorial factors remain attached to each row. -/
theorem uvPlaneTaggedSectionPolynomial_coeff_eq_nestedRows
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n b d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (lift : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2*d))) (ν : Option ι →₀ ℕ) :
    let raw := physicalT3TaggedPlaneFastRaw C loc lift A amp tag orders sites J
    let sectionRaw : PhysicalT3PolynomialRaw ι := fun w k α x =>
      if ∀ i, x i ∈ V then raw w k α x else 0
    let fastRow (h : UVPlaneFastRawAddress A orders b) (w : SourceWord)
        (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → Pt) :=
      if ∀ i, x i ∈ V then h.weight C loc lift amp sites J w k α x else 0
    let degree (h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b)) :=
      h.multidegree (UVPlaneFastRawAddress.multidegree tag)
    let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
    (uvPlaneTaggedSectionPolynomial F g raw V ix emit I).coeff ν =
      (Nat.factorial 4 : ℂ)⁻¹ *
        ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
          ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
            if degree h = ν then
              wedge α x * h.weight g fastRow
                (fun i => (α i, (x i).val)) (fun _ _ => 1)
            else 0 := by
  classical
  intro raw sectionRaw fastRow degree wedge
  let quartetContribution (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
    physicalT3PolynomialPlaneQuartic F g sectionRaw
      (fun i => (α i, (x i).val)) (fun _ _ => 1)
  have hquartet (α : Fin 4 → JetLeg) (x : Fin 4 → V) :
      quartetContribution α x =
        ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
          MvPolynomial.monomial (degree h)
            (h.weight g fastRow (fun i => (α i, (x i).val)) (fun _ _ => 1)) := by
    dsimp only [quartetContribution, degree]
    simpa only [sectionRaw, raw, fastRow] using
      uvPlaneTaggedQuartet_eq_sum_nestedRows F g C loc lift A amp tag orders sites J V
        (fun i => (α i, (x i).val)) (fun _ _ => 1)
  change (MvPolynomial.C ((Nat.factorial 4 : ℂ)⁻¹) *
    ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
      MvPolynomial.C (wedge α x) * quartetContribution α x).coeff ν = _
  simp only [MvPolynomial.coeff_C_mul, hquartet, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, degree, wedge]
  simp only [Finset.mul_sum, mul_ite, mul_zero]

/-- The exact tagged coefficient support is dominated by the absolute
mass of its unsampled `(α, x, h)` rows. This is the triangle-inequality
bridge before interpolation adds the sample fibre. -/
theorem uvPlaneTaggedSectionPolynomial_support_coeffMass_le_nestedRows
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence]
    {n b d m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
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
    let degree (h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b)) :=
      h.multidegree (UVPlaneFastRawAddress.multidegree tag)
    let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
      (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
    let row (α : Fin 4 → JetLeg) (x : Fin 4 → V)
        (h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b)) :=
      wedge α x * h.weight g fastRow
        (fun i => (α i, (x i).val)) (fun _ _ => 1)
    (∑ ν ∈ (uvPlaneTaggedSectionPolynomial F g raw V ix emit I).support,
      ‖(uvPlaneTaggedSectionPolynomial F g raw V ix emit I).coeff ν‖) ≤
      ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
        ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b), ‖row α x h‖ := by
  classical
  intro raw fastRow degree wedge row
  let P := uvPlaneTaggedSectionPolynomial F g raw V ix emit I
  let rsum (ν : Option ι →₀ ℕ) : ℂ :=
    ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
      ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
        if degree h = ν then wedge α x * h.weight g fastRow
          (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0
  have hcoeff (ν : Option ι →₀ ℕ) : P.coeff ν =
      (Nat.factorial 4 : ℂ)⁻¹ * rsum ν := by
    dsimp only [P, rsum]
    exact uvPlaneTaggedSectionPolynomial_coeff_eq_nestedRows F g C loc lift A amp tag orders
      sites J V ix emit I ν
  have hfactor : ‖(Nat.factorial 4 : ℂ)⁻¹‖ ≤ 1 := by norm_num [Nat.factorial]
  have hterm (ν : Option ι →₀ ℕ) : ‖P.coeff ν‖ ≤
      ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
        ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
          if degree h = ν then ‖row α x h‖ else 0 := by
    rw [hcoeff ν, norm_mul]
    calc
      ‖(Nat.factorial 4 : ℂ)⁻¹‖ * ‖rsum ν‖ ≤ 1 * ‖rsum ν‖ :=
        mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
      _ ≤ _ := by
        simp only [one_mul, rsum]
        calc
          _ ≤ ∑ α : Fin 4 → JetLeg,
                ‖∑ x : Fin 4 → V,
                  ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                    if degree h = ν then wedge α x * h.weight g fastRow
                      (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0‖ := norm_sum_le _ _
          _ ≤ ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
                ‖∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                  if degree h = ν then wedge α x * h.weight g fastRow
                    (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0‖ := by
                  apply Finset.sum_le_sum
                  intro α hα
                  exact norm_sum_le _ _
          _ ≤ ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
                ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                    if degree h = ν then ‖row α x h‖ else 0 := by
                  apply Finset.sum_le_sum
                  intro α hα
                  apply Finset.sum_le_sum
                  intro x hx
                  calc
                    _ ≤ ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                        ‖if degree h = ν then wedge α x * h.weight g fastRow
                          (fun i => (α i, (x i).val)) (fun _ _ => 1) else 0‖ := norm_sum_le _ _
                    _ = ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                        if degree h = ν then ‖row α x h‖ else 0 := by
                          apply Finset.sum_congr rfl
                          intro h hh
                          by_cases he : degree h = ν <;> simp [row, wedge, he]
  have htagSum (α : Fin 4 → JetLeg) (x : Fin 4 → V)
      (h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b)) :
      (∑ ν ∈ P.support, if degree h = ν then ‖row α x h‖ else 0) ≤
        ‖row α x h‖ := by
    by_cases hh : degree h ∈ P.support
    · rw [Finset.sum_eq_single (degree h)]
      · simp
      · intro ν hν hne
        have he : degree h ≠ ν := fun he => hne he.symm
        simp [he]
      · exact fun hn => (hn hh).elim
    · have hz : ∀ ν ∈ P.support, degree h ≠ ν := by
        intro ν hν heq
        exact hh (heq ▸ hν)
      calc
        _ = 0 := Finset.sum_eq_zero (by intro ν hν; simp [hz ν hν])
      _ ≤ ‖row α x h‖ := norm_nonneg _
  calc
    _ ≤ ∑ ν ∈ P.support,
        ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
          ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
            if degree h = ν then ‖row α x h‖ else 0 := by
      apply Finset.sum_le_sum
      intro ν hν
      exact hterm ν
    _ = ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
        ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
          ∑ ν ∈ P.support, if degree h = ν then ‖row α x h‖ else 0 := by
      calc
        _ = ∑ α : Fin 4 → JetLeg, ∑ ν ∈ P.support,
              ∑ x : Fin 4 → V, ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                if degree h = ν then ‖row α x h‖ else 0 := by
            rw [Finset.sum_comm (s := P.support) (t := Finset.univ)
              (f := fun ν α => ∑ x : Fin 4 → V,
                ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                  if degree h = ν then ‖row α x h‖ else 0)]
        _ = ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V, ∑ ν ∈ P.support,
              ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                if degree h = ν then ‖row α x h‖ else 0 := by
            apply Finset.sum_congr rfl
            intro α hα
            exact Finset.sum_comm (s := P.support) (t := Finset.univ)
              (f := fun ν x => ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b),
                if degree h = ν then ‖row α x h‖ else 0)
        _ = _ := by
            apply Finset.sum_congr rfl
            intro α hα
            apply Finset.sum_congr rfl
            intro x hx
            exact Finset.sum_comm (s := P.support) (t := Finset.univ)
              (f := fun ν h => if degree h = ν then ‖row α x h‖ else 0)
    _ ≤ ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
          ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A orders b), ‖row α x h‖ := by
      apply Finset.sum_le_sum
      intro α hα
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro h hh
      exact htagSum α x h

end TiltedIsing.Impl.RG.Packet3
