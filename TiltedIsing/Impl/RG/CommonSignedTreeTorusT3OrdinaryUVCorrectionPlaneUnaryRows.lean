-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneNestedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTaggedSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVUnaryPlaneReadout

/-! # The original independent unary plane parent on nested occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped Classical

/-- The original lower quartet consumed by the upper unary production
address, in its child order before exterior collection. -/
@[expose] noncomputable def UVPlaneUpperAddress.quartet {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) (u : Fin 2 → JetLeg × Pt) : Fin 4 → JetLeg × Pt :=
  let out := u ∘ Fin.cast a.1.property.2
  let Y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) a.2 0
  Y ∘ Fin.cast (uvPlaneUpperLength _ a.1.property.1 a.1.property.2).symm

/-- The native upper mask and the ordered test on each original plane
assignment. The (2!) comes from the emitted pair's readout. The
quartic order normalization remains inside the native vertex factor. -/
@[expose] noncomputable def UVPlaneUpperAddress.testFactor {F : PhysicalT3PlaneShellCutoff}
    (a : UVPlaneUpperAddress F) (u : Fin 2 → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (test : (Fin 2 → JetLeg × Pt) → Equiv.Perm (Fin 4) → ℂ) : ℂ :=
  let d := a.1.val.val.datum
  let out := u ∘ Fin.cast a.1.property.2
  let Y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) a.2 0
  if d.mask 0 (Prod.fst ∘ Y) then
    (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g a.2 * test a.internal a.order
  else 0

/-- The plane unary parent at a tag coefficient, expanded on the
original upper address, lower correction vertex and each fast or
compensator child. This retains the original upper internal mask and
keeps each lower BBF factor grouped. -/
theorem uvUnaryPlaneParent_eq_sum_nestedRows
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlanePrefixCutoff) (gc : JetKernelOneStepPairingData p)
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (P : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (orders : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p) (V : Finset Pt)
    (ν : Option ι →₀ ℕ) (u : Fin 2 → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (test : (Fin 2 → JetLeg × Pt) → Equiv.Perm (Fin 4) → ℂ) :
    let U : PhysicalT3PolynomialRaw ι := fun w m α x =>
      if ∀ i, x i ∈ V then physicalT3TaggedPlaneFastRaw C loc emit P amp tag orders sites J w m α x
      else 0
    let row (h : UVPlaneFastRawAddress P orders d) (w : SourceWord) (m : ℕ)
        (α : Fin m → JetLeg) (x : Fin m → Pt) :=
      if ∀ i, x i ∈ V then h.weight C loc emit amp sites J w m α x else 0
    (∑ a : UVPlaneUpperAddress (F.shell 0),
      let d := a.1.val.val.datum
      let out := u ∘ Fin.cast a.1.property.2
      let Y := physicalT3PlaneChildWord (Prod.fst ∘ out) (Prod.snd ∘ out) a.2 0
      if d.mask 0 (Prod.fst ∘ Y) then
        (Nat.factorial 2 : ℂ)⁻¹ * physicalT3PlaneVertexFactor g a.2 *
          (physicalT3PolynomialPlaneQuartic F.correction gc U (a.quartet u) (fun _ _ => 1)).coeff ν *
          test a.internal a.order
      else 0) =
      ∑ a : UVPlaneUpperAddress (F.shell 0),
        ∑ h : UVPlaneQuartetNestedAddress F.correction (UVPlaneFastRawAddress P orders d),
          if h.multidegree (UVPlaneFastRawAddress.multidegree tag) = ν then
            a.testFactor u g test * h.weight gc row (a.quartet u) (fun _ _ => 1)
          else 0 := by
  classical
  intro U row
  apply Finset.sum_congr rfl
  intro a _
  rw [show physicalT3PolynomialPlaneQuartic F.correction gc U (a.quartet u) (fun _ _ => 1) = _ from
    uvPlaneTaggedQuartet_eq_sum_nestedRows F.correction gc C loc emit P amp tag orders sites J V
      (a.quartet u) (fun _ _ => 1)]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, UVPlaneUpperAddress.testFactor]
  split_ifs with h
  · simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ac_rfl
  · simp

end TiltedIsing.Impl.RG.Packet3
