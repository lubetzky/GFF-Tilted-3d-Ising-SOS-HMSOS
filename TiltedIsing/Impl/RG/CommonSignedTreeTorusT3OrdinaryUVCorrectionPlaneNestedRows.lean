-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneFastRows
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! # The original plane carry, self and branch rows before exterior collection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped Classical

/-- A correction datum keeps its production vertex and one original
history in each ordered child slot. -/
abbrev UVPlaneDatumAddress (F : PhysicalT3PlaneShellCutoff)
    {s : ℕ} (d : JetKernelOneStepColorDatum (s+1)) (H : Type*) :=
  (@PhysicalT3ProductionVertex (s+1) d.pairs d.external d.family [] (F.internal d.pairs)) ×
    (Fin (s+1) → H)

noncomputable instance uvPlaneDatumAddressFintype (F : PhysicalT3PlaneShellCutoff)
    {s : ℕ} (d : JetKernelOneStepColorDatum (s+1)) (H : Type*) [Fintype H] :
    Fintype (UVPlaneDatumAddress F d H) := by
  classical
  change Fintype ((@PhysicalT3ProductionVertex (s+1) d.pairs d.external
    d.family [] (F.internal d.pairs)) × (Fin (s+1) → H))
  infer_instance

/-- The carry, self and branching addresses of the original plane
quartet. No identification is made between different histories that
emit the same ordered labels and positions. -/
abbrev UVPlaneQuartetNestedAddress (F : PhysicalT3PlaneShellCutoff) (H : Type*) :=
  H ⊕ ((Σ d : F.self, UVPlaneDatumAddress F d.val.datum H) ⊕
    (Σ d : F.branch, UVPlaneDatumAddress F d.val.2 H))

noncomputable instance uvPlaneQuartetNestedAddressFintype
    (F : PhysicalT3PlaneShellCutoff) (H : Type*) [Fintype H] :
    Fintype (UVPlaneQuartetNestedAddress F H) := by
  classical
  unfold UVPlaneQuartetNestedAddress
  infer_instance

/-- The multidegree at a nested quartet is the sum of the multidegrees
over the original ordered children. The carry contributes its sole
child once. -/
@[expose] noncomputable def UVPlaneQuartetNestedAddress.multidegree
    {F : PhysicalT3PlaneShellCutoff} {H ι : Type*}
    (degree : H → Option ι →₀ ℕ) : UVPlaneQuartetNestedAddress F H → Option ι →₀ ℕ
  | .inl h => degree h
  | .inr (.inl ⟨_, _, h⟩) => ∑ i, degree (h i)
  | .inr (.inr ⟨_, _, h⟩) => ∑ i, degree (h i)

/-- The signed weight on the production vertex and its chosen children.
The vertex factor includes the native normalization, selected lines
and grouped BBF residual; all child masks act at their original slots. -/
@[expose] noncomputable def UVPlaneDatumAddress.weight {F : PhysicalT3PlaneShellCutoff}
    {s : ℕ} {d : JetKernelOneStepColorDatum (s+1)} {H : Type*}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (row : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (out : Fin 4 → JetLeg × Pt) (h : UVPlaneDatumAddress F d H) : ℂ :=
  if he : d.external = 4 then
    let α := Prod.fst ∘ out ∘ Fin.cast he
    let x := Prod.snd ∘ out ∘ Fin.cast he
    @physicalT3PlaneVertexFactor s d.pairs d.external d.family [] (F.internal d.pairs) g h.1 *
      ∏ i,
        let y := @physicalT3PlaneChildWord (s+1) d.pairs d.external d.family []
          (F.internal d.pairs) α x h.1 i
        if d.mask i (Prod.fst ∘ y) then
          row (h.2 i) (subword [] h.1.1 i) (d.family.words i).length
            (Prod.fst ∘ y) (Prod.snd ∘ y)
        else 0
  else 0

/-- The nested plane weight, with the raw ordered receiving test applied
to the carry, self and branching terms in the same units. -/
@[expose] noncomputable def UVPlaneQuartetNestedAddress.weight {F : PhysicalT3PlaneShellCutoff}
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    (g : JetKernelOneStepPairingData p)
    (row : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (out : Fin 4 → JetLeg × Pt) (test : Fin 4 → JetLeg × Pt → ℂ)
    (h : UVPlaneQuartetNestedAddress F H) : ℂ :=
  (∏ i, test i (out i)) * (match h with
  | .inl h => row h [] 4 (Prod.fst ∘ out) (Prod.snd ∘ out)
  | .inr (.inl ⟨_, h⟩) => h.weight g.value row out
  | .inr (.inr ⟨_, h⟩) => h.weight g.value row out)

private theorem sum_monomials_planeDatum {F : PhysicalT3PlaneShellCutoff}
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {H ι : Type*} [Fintype H]
    (d : JetKernelOneStepColorDatum (s+1)) (g : JetKernelOneStepPairingData p)
    (degree : H → Option ι →₀ ℕ)
    (row : H → SourceWord → (n : ℕ) → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (out : Fin 4 → JetLeg × Pt) :
    let U : PhysicalT3PolynomialRaw ι := fun w n α x =>
      ∑ h, MvPolynomial.monomial (degree h) (row h w n α x)
    physicalT3PolynomialPlaneDatum F g d U out =
      ∑ h : UVPlaneDatumAddress F d H,
        MvPolynomial.monomial (∑ i, degree (h.2 i)) (h.weight g.value row out) := by
  classical
  intro U
  by_cases he : d.external = 4
  · simp only [physicalT3PolynomialPlaneDatum, dite_eq_left he, UVPlaneDatumAddress.weight]
    change _ = ∑ h : (@PhysicalT3ProductionVertex (s+1) d.pairs d.external
      d.family [] (F.internal d.pairs)) × (Fin (s+1) → H), _
    rw [Fintype.sum_prod_type]
    unfold physicalT3PolynomialPlaneVertex
    apply Finset.sum_congr rfl
    intro v _
    let y (i : Fin (s+1)) := @physicalT3PlaneChildWord (s+1) d.pairs d.external d.family []
      (F.internal d.pairs) (Prod.fst ∘ out ∘ Fin.cast he) (Prod.snd ∘ out ∘ Fin.cast he) v i
    let fac := @physicalT3PlaneVertexFactor s d.pairs d.external d.family []
      (F.internal d.pairs) g.value v
    let raw (i : Fin (s+1)) : MvPolynomial (Option ι) ℂ :=
      if d.mask i (Prod.fst ∘ y i) then
        U (subword [] v.1 i) (d.family.words i).length (Prod.fst ∘ y i) (Prod.snd ∘ y i)
      else 0
    let child (i : Fin (s+1)) (h : H) : ℂ :=
      if d.mask i (Prod.fst ∘ y i) then
        row h (subword [] v.1 i) (d.family.words i).length (Prod.fst ∘ y i) (Prod.snd ∘ y i)
      else 0
    change MvPolynomial.C fac * (∏ i, raw i) =
      ∑ h : Fin (s+1) → H, MvPolynomial.monomial (∑ i, degree (h i)) (fac * ∏ i, child i (h i))
    have hchild (i : Fin (s+1)) :
        raw i = ∑ h, MvPolynomial.monomial (degree h) (child i h) := by
      dsimp only [raw, child, U]
      split_ifs
      · rfl
      · simp only [map_zero, Finset.sum_const_zero]
    simp_rw [hchild]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [← MvPolynomial.monomial_sum_prod, MvPolynomial.C_mul_monomial]
  · simp [physicalT3PolynomialPlaneDatum, UVPlaneDatumAddress.weight, he]

/-- Expand the plane quartet into the original nested rows for each
tag multidegree, including the finite raw section test. The polynomial
identity leaves the signed BBF factors on the addresses, where their
length and independent windows can be evaluated. -/
theorem uvPlaneTaggedQuartet_eq_sum_nestedRows
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (g : JetKernelOneStepPairingData p)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (out : Fin 4 → JetLeg × Pt) (test : Fin 4 → JetLeg × Pt → ℂ) :
    let U : PhysicalT3PolynomialRaw ι := fun w m α x =>
      if ∀ i, x i ∈ V then physicalT3TaggedPlaneFastRaw C loc emit A amp tag O sites J w m α x
      else 0
    let row (h : UVPlaneFastRawAddress A O d) (w : SourceWord) (m : ℕ)
        (α : Fin m → JetLeg) (x : Fin m → Pt) :=
      if ∀ i, x i ∈ V then h.weight C loc emit amp sites J w m α x else 0
    physicalT3PolynomialPlaneQuartic F g U out test =
      ∑ h : UVPlaneQuartetNestedAddress F (UVPlaneFastRawAddress A O d),
        MvPolynomial.monomial (h.multidegree (UVPlaneFastRawAddress.multidegree tag))
          (h.weight g row out test) := by
  classical
  intro U row
  have hU : U = fun w m α x =>
      ∑ h, MvPolynomial.monomial (UVPlaneFastRawAddress.multidegree tag h) (row h w m α x) := by
    funext w m α x
    dsimp only [U, row]
    split_ifs
    · exact physicalT3TaggedPlaneFastRaw_eq_sum_monomials C loc emit A amp tag O sites J w m α x
    · simp
  have hc := congrFun (congrFun (congrFun (congrFun hU []) 4) (Prod.fst ∘ out))
    (Prod.snd ∘ out)
  have hd {s : ℕ} (datum : JetKernelOneStepColorDatum (s+1)) :
      physicalT3PolynomialPlaneDatum F g datum U out =
        ∑ h : UVPlaneDatumAddress F datum (UVPlaneFastRawAddress A O d),
          MvPolynomial.monomial (∑ i, (h.2 i).multidegree tag) (h.weight g.value row out) := by
    rw [hU]
    exact sum_monomials_planeDatum datum g (UVPlaneFastRawAddress.multidegree tag) row out
  simp only [physicalT3PolynomialPlaneQuartic, hc, hd, Fintype.sum_sum_type,
    Fintype.sum_sigma, UVPlaneQuartetNestedAddress.multidegree, UVPlaneQuartetNestedAddress.weight,
    mul_add, Finset.mul_sum, MvPolynomial.C_mul_monomial, add_assoc]

end TiltedIsing.Impl.RG.Packet3
