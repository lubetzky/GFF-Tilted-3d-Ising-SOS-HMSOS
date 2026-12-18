-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFastPlaneTags

/-! # Original plane fast histories at a raw ordered child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- A plane child of the correction is either the prescribed quadratic
compensator or a fast connected history with its original exterior
coordinate. The fast branch keeps the ordered primitive tuple, balanced
choice, tree, contraction history and emitted generator assignment. -/
abbrev UVPlaneFastRawAddress (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ) (d : ℕ) :=
  Unit ⊕ (Σ k : O, Σ _ : Finset (Fin (2*d)), Σ P : Fin (k.val+1) → A,
    PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)

/-- The multidegree records every original primitive occurrence, including
several occurrences of the same tag. -/
@[expose] noncomputable def UVPlaneFastRawAddress.multidegree
    {ι : Type*} [DecidableEq ι] {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ} {d : ℕ}
    (tag : TorusFirstTreesPlanarInput → ι) : UVPlaneFastRawAddress A O d → Option ι →₀ ℕ
  | .inl _ => Finsupp.single none 1
  | .inr ⟨_, _, P, _⟩ => physicalT3ChildTagCount (fun j => some (tag (P j).val))

/-- The coefficient weight of a fast history at the original raw word.
The fast branch keeps both exterior ordering signs and the Fermi phase.
The compensator branch is read directly in the original field units. -/
@[expose] noncomputable def UVPlaneFastRawAddress.weight
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) :
    UVPlaneFastRawAddress A O d → ℂ
  | .inl _ => if w = [] then J.value m α x else 0
  | .inr ⟨_, I, P, h⟩ =>
    if w = [] ∧ 2 ≤ m ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
      let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
      if I.image (firstTreeWindowOutput sites d) = Finset.univ.image v then
        (initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (α i).1) x) *
          (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d I) *
            physicalT3PlaneFastHistoryWeight C loc emit amp (Subtype.val ∘ P) I h)
      else 0
    else 0

/-- Expand the actual compensated plane input into its original labelled
addresses before multiplying the child rows or taking a coefficient. -/
theorem physicalT3TaggedPlaneFastRaw_eq_sum_monomials
    {ι : Type*} [DecidableEq ι] [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : Finset TorusFirstTreesPlanarInput) (amp : TorusFirstTreesPlanarInput → ℂ)
    (tag : TorusFirstTreesPlanarInput → ι) (O : Finset ℕ)
    (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (w : SourceWord) (m : ℕ) (α : Fin m → JetLeg) (x : Fin m → Pt) :
    physicalT3TaggedPlaneFastRaw C loc emit A amp tag O sites J w m α x =
      ∑ h : UVPlaneFastRawAddress A O d, MvPolynomial.monomial (h.multidegree tag)
        (h.weight C loc emit amp sites J w m α x) := by
  classical
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_unique]
  simp only [physicalT3TaggedPlaneFastRaw, UVPlaneFastRawAddress.multidegree,
    UVPlaneFastRawAddress.weight, Fintype.sum_sigma]
  by_cases hw : w = []
  · rw [ite_eq_left hw, ite_eq_left hw, add_comm]
    congr 1
    by_cases hm : 2 ≤ m ∧ ∀ i, (α i).2 = JetMultiIndex.zero
    · have hg : w = [] ∧ 2 ≤ m ∧ ∀ i, (α i).2 = JetMultiIndex.zero := ⟨hw, hm⟩
      simp only [ite_eq_left hm, ite_eq_left hg, physicalT3PlaneFastTagPolynomial, Fintype.sum_sigma,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro I _
      split_ifs
      · simp only [Finset.mul_sum, MvPolynomial.C_mul_monomial]
      · simp
    · have hg : ¬ (w = [] ∧ 2 ≤ m ∧ ∀ i, (α i).2 = JetMultiIndex.zero) :=
        fun h => hm h.2
      simp only [ite_eq_right hm, ite_eq_right hg, map_zero, Finset.sum_const_zero]
  · simp [hw]

end TiltedIsing.Impl.RG.Packet3
