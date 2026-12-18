-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTaggedSection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CommonWindowReadout
import Mathlib.Tactic.Abel

/-! # Independent masks in the tagged plane parent -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

private theorem polynomialPlaneVertex_eq_window_add_complement {ι : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n)) (heven : ∀ i, Even (a.words i).length)
    (word : SourceWord) {full kept : Finset (Fin (q+q) → JetLeg × Pt)} (hw : kept ⊆ full)
    (mask : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : PhysicalT3PolynomialRaw ι)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3PolynomialPlaneVertex a word full mask g U α x =
      physicalT3PolynomialPlaneVertex a word kept mask g U α x +
        physicalT3PolynomialPlaneVertex a word (full \ kept) mask g U α x := by
  apply MvPolynomial.funext
  intro t
  rw [map_add]
  simp only [physicalT3_polynomialPlaneVertex_eval a heven, ← physicalT3PlaneFiniteVertex_const]
  exact physicalT3PlaneFiniteVertex_eq_window_add_complement a word hw mask g
    (fun _ w k b y => MvPolynomial.eval t (U w k b y)) α x

/-- Each original plane datum preserves its allocation and colour
test when its internal window is partitioned. Only the original
internal addresses in the complement contribute the extra term. -/
theorem physicalT3PolynomialPlaneDatum_eq_internal_add_complement_of_subset
    {ι : Type*} {p} {s : ℕ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (s+1)) (h : kept.internal d.pairs ⊆ full.internal d.pairs)
    (U : PhysicalT3PolynomialRaw ι) (out : Fin 4 → JetLeg × Pt) :
    physicalT3PolynomialPlaneDatum full g d U out =
      physicalT3PolynomialPlaneDatum kept g d U out +
        physicalT3PolynomialPlaneDatum
          { full with internal := fun q => full.internal q \ kept.internal q } g d U out := by
  have heven (i : Fin (s+1)) : Even (d.family.words i).length := by
    rw [d.length]
    exact d.even i
  simp only [physicalT3PolynomialPlaneDatum]
  split_ifs
  · exact polynomialPlaneVertex_eq_window_add_complement d.family heven [] h d.mask g.value U _ _
  · exact (zero_add 0).symm

private theorem sum_plane_mask {α A : Type*} [AddCommMonoid A] [DecidableEq α]
    {full kept : Finset α} (h : kept ⊆ full) (row retain exit : α → A)
    (hr : ∀ d ∈ kept, row d = retain d + exit d) :
    (∑ d ∈ full, row d) = (∑ d ∈ kept, retain d) +
      ((∑ d ∈ full \ kept, row d) + ∑ d ∈ kept, exit d) := by
  rw [← Finset.sum_sdiff (f := row) h]
  have hm : (∑ d ∈ kept, row d) = ∑ d ∈ kept, (retain d + exit d) :=
    Finset.sum_congr rfl hr
  rw [hm, Finset.sum_add_distrib]
  ac_rfl

/-- The independent plane correction distinguishes omitted self data,
omitted branch data and omitted internal assignments of retained data.
The carry term is counted once, on the retained side. -/
theorem physicalT3PolynomialPlaneQuartic_eq_mask_add_complements_of_subset
    {ι : Type*} {p}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (hS : kept.self ⊆ full.self) (hB : kept.branch ⊆ full.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ full.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ full.internal d.2.pairs)
    (U : PhysicalT3PolynomialRaw ι) (out : Fin 4 → JetLeg × Pt)
    (test : Fin 4 → JetLeg × Pt → ℂ) :
    let exit := { full with internal := fun q => full.internal q \ kept.internal q }
    physicalT3PolynomialPlaneQuartic full g U out test =
      physicalT3PolynomialPlaneQuartic kept g U out test +
        MvPolynomial.C (∏ i, test i (out i)) *
          (((∑ d ∈ full.self \ kept.self, physicalT3PolynomialPlaneDatum full g d.datum U out) +
            ∑ d ∈ kept.self, physicalT3PolynomialPlaneDatum exit g d.datum U out) +
            ((∑ d ∈ full.branch \ kept.branch, physicalT3PolynomialPlaneDatum full g d.2 U out) +
            ∑ d ∈ kept.branch, physicalT3PolynomialPlaneDatum exit g d.2 U out)) := by
  intro exit
  have hs :
      (∑ d ∈ full.self, physicalT3PolynomialPlaneDatum full g d.datum U out) =
        (∑ d ∈ kept.self, physicalT3PolynomialPlaneDatum kept g d.datum U out) +
          ((∑ d ∈ full.self \ kept.self, physicalT3PolynomialPlaneDatum full g d.datum U out) +
          ∑ d ∈ kept.self, physicalT3PolynomialPlaneDatum exit g d.datum U out) := by
    exact sum_plane_mask hS _ _ _ fun d hd =>
      physicalT3PolynomialPlaneDatum_eq_internal_add_complement_of_subset full kept g d.datum
        (hIS d hd) U out
  have hb :
      (∑ d ∈ full.branch, physicalT3PolynomialPlaneDatum full g d.2 U out) =
        (∑ d ∈ kept.branch, physicalT3PolynomialPlaneDatum kept g d.2 U out) +
          ((∑ d ∈ full.branch \ kept.branch, physicalT3PolynomialPlaneDatum full g d.2 U out) +
          ∑ d ∈ kept.branch, physicalT3PolynomialPlaneDatum exit g d.2 U out) := by
    exact sum_plane_mask hB _ _ _ fun d hd =>
      physicalT3PolynomialPlaneDatum_eq_internal_add_complement_of_subset full kept g d.2
        (hIB d hd) U out
  let carry := U [] 4 (Prod.fst ∘ out) (Prod.snd ∘ out)
  let factor := MvPolynomial.C (∏ i, test i (out i)) (σ := Option ι)
  let self (A : PhysicalT3PlaneShellCutoff) (d : JetKernelOneStepCanonicalSelfIndex) :=
    physicalT3PolynomialPlaneDatum A g d.datum U out
  let branch (A : PhysicalT3PlaneShellCutoff) (d : Σ k, JetKernelOneStepColorDatum (k+2)) :=
    physicalT3PolynomialPlaneDatum A g d.2 U out
  let omitSelf := (∑ d ∈ full.self \ kept.self, self full d) + ∑ d ∈ kept.self, self exit d
  let omitBranch := (∑ d ∈ full.branch \ kept.branch, branch full d) + ∑ d ∈ kept.branch, branch exit d
  change factor * ((carry + ∑ d : full.self, self full d.val) + ∑ d : full.branch, branch full d.val) =
    factor * ((carry + ∑ d : kept.self, self kept d.val) + ∑ d : kept.branch, branch kept d.val) +
      factor * (omitSelf + omitBranch)
  rw [Finset.sum_coe_sort full.self (self full), Finset.sum_coe_sort full.branch (branch full),
    Finset.sum_coe_sort kept.self (self kept), Finset.sum_coe_sort kept.branch (branch kept), hs, hb, ← mul_add]
  congr 1
  dsimp only [self, branch, omitSelf, omitBranch]
  abel

/-- The omitted plane data at the original ordered receiving test.
Each omitted self or branch datum uses its original internal window.
The other terms use the internal complement of a retained datum. -/
@[expose] noncomputable def uvPlaneTaggedSectionMaskComplement
    {ι : Type*} {m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (U : PhysicalT3PolynomialRaw ι) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (I : Finset (Fin (2*d))) :
    MvPolynomial (Option ι) ℂ :=
  let sectionU : PhysicalT3PolynomialRaw ι := fun w n α x =>
    if ∀ i, x i ∈ V then U w n α x else 0
  let exit := { full with internal := fun q => full.internal q \ kept.internal q }
  MvPolynomial.C ((Nat.factorial 4 : ℂ)⁻¹) *
    ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
      let out (i : Fin 4) := (α i, (x i).val)
      let wedge := (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
        (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
      MvPolynomial.C wedge *
        (((∑ e ∈ full.self \ kept.self, physicalT3PolynomialPlaneDatum full g e.datum sectionU out) +
          ∑ e ∈ kept.self, physicalT3PolynomialPlaneDatum exit g e.datum sectionU out) +
          ((∑ e ∈ full.branch \ kept.branch, physicalT3PolynomialPlaneDatum full g e.2 sectionU out) +
          ∑ e ∈ kept.branch, physicalT3PolynomialPlaneDatum exit g e.2 sectionU out))

/-- The exterior collection respects the independent plane history
and internal masks, coefficientwise in all primitive tags. -/
theorem uvPlaneTaggedSectionPolynomial_eq_mask_add_complements_of_subset
    {ι : Type*} {m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (full kept : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (hS : kept.self ⊆ full.self) (hB : kept.branch ⊆ full.branch)
    (hIS : ∀ d ∈ kept.self, kept.internal d.datum.pairs ⊆ full.internal d.datum.pairs)
    (hIB : ∀ d ∈ kept.branch, kept.internal d.2.pairs ⊆ full.internal d.2.pairs)
    (U : PhysicalT3PolynomialRaw ι) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (I : Finset (Fin (2*d))) :
    uvPlaneTaggedSectionPolynomial full g U V ix emit I =
      uvPlaneTaggedSectionPolynomial kept g U V ix emit I +
        uvPlaneTaggedSectionMaskComplement full kept g U V ix emit I := by
  let sectionU : PhysicalT3PolynomialRaw ι := fun w n α x =>
    if ∀ i, x i ∈ V then U w n α x else 0
  let exit := { full with internal := fun q => full.internal q \ kept.internal q }
  let extra (out : Fin 4 → JetLeg × Pt) :=
    (((∑ e ∈ full.self \ kept.self, physicalT3PolynomialPlaneDatum full g e.datum sectionU out) +
      ∑ e ∈ kept.self, physicalT3PolynomialPlaneDatum exit g e.datum sectionU out) +
      ((∑ e ∈ full.branch \ kept.branch, physicalT3PolynomialPlaneDatum full g e.2 sectionU out) +
      ∑ e ∈ kept.branch, physicalT3PolynomialPlaneDatum exit g e.2 sectionU out))
  have hrow (out : Fin 4 → JetLeg × Pt) :
      physicalT3PolynomialPlaneQuartic full g sectionU out (fun _ _ => 1) =
        physicalT3PolynomialPlaneQuartic kept g sectionU out (fun _ _ => 1) + extra out := by
    simpa only [Finset.prod_const_one, map_one, one_mul, extra, exit] using
      physicalT3PolynomialPlaneQuartic_eq_mask_add_complements_of_subset full kept g hS hB hIS hIB
        sectionU out (fun _ _ => 1)
  let wedge (α : Fin 4 → JetLeg) (x : Fin 4 → V) :=
    (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ 4
      (fun i => emit (vacuumPlanarSpatial_jetGenerator ix (α i, x i))))
  change (MvPolynomial.C ((Nat.factorial 4 : ℂ)⁻¹) * ∑ α : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
    MvPolynomial.C (wedge α x) * physicalT3PolynomialPlaneQuartic full g sectionU
      (fun i => (α i, (x i).val)) (fun _ _ => 1)) = _
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]
  rw [mul_add] <;> rfl

end TiltedIsing.Impl.RG.Packet3
