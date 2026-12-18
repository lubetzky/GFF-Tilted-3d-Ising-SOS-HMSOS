-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortChartCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSector
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffIndex
import Mathlib.Tactic

/-! # Absolute summation on the full vacuum length partition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- The plane long slice retains the full relative lift. -/
abbrev PhysicalVacuumLongPlaneIndex {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :=
  Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner) (h : VacuumTorusTupleHistory p.val),
      let a : VacuumRegularAllocatedHistory D T (k := k+1) e := ⟨owner,p,h⟩
      {u : a.Lifts hT // vacuumTreeSystole T / 4 ≤ a.treeLength hT u}

/-- The omitted slice has the connected order and labelled owner
followed by the first omitted endpoint history. -/
abbrev PhysicalVacuumOmittedIndex {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) {E : Finset CoefficientRgEdge}
    {m : ℕ} (e : Fin (m+1) → E) :=
  Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)),
    VacuumOmittedPlanarHistory D (T := T) (Subtype.val ∘ e) owner

/-- The short slice retains the first changed endpoint, line or entry. -/
abbrev PhysicalVacuumShortIndex {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :=
  Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)), PhysicalVacuumRegularShortIndex D hT e owner

private abbrev VacuumCutoffBranches {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :=
  (Fin 2 × PhysicalVacuumShortIndex D hT e) ⊕
    (Fin 2 × PhysicalVacuumLongTorusIndex D hT e) ⊕
    (Fin 2 × PhysicalVacuumLongPlaneIndex D hT e) ⊕
    (Fin 2 × PhysicalVacuumExceptionalTorusIndex D T e) ⊕
    PhysicalVacuumOmittedIndex D T e

private def vacuumCutoffBranchesEquiv {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :
    VacuumCutoffBranches D hT e ≃ (Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT e k) where
  toFun
    | .inl ⟨j,⟨k,o,p,h,c⟩⟩ => ⟨k,.inl ⟨.short j ⟨o,p,h.val⟩ h.property c,trivial⟩⟩
    | .inr (.inl ⟨j,⟨k,o,⟨⟨p,h⟩,hl⟩⟩⟩) =>
        ⟨k,.inl ⟨.longTorus j ⟨o,p,h⟩ hl,trivial⟩⟩
    | .inr (.inr (.inl ⟨j,⟨k,o,p,h,u⟩⟩)) =>
        ⟨k,.inl ⟨.longPlane j ⟨o,p,h⟩ u.val u.property,trivial⟩⟩
    | .inr (.inr (.inr (.inl ⟨j,⟨k,o,x⟩⟩))) => ⟨k,.inr ⟨o,x,j⟩⟩
    | .inr (.inr (.inr (.inr ⟨k,o,h⟩))) => ⟨k,.inl ⟨.omitted o h,trivial⟩⟩
  invFun
    | ⟨k,.inl ⟨.short j ⟨o,p,h⟩ hl c,_⟩⟩ => .inl ⟨j,⟨k,o,p,⟨h,hl⟩,c⟩⟩
    | ⟨k,.inl ⟨.longTorus j ⟨o,p,h⟩ hl,_⟩⟩ => .inr (.inl ⟨j,⟨k,o,⟨⟨p,h⟩,hl⟩⟩⟩)
    | ⟨k,.inl ⟨.longPlane j ⟨o,p,h⟩ u hl,_⟩⟩ => .inr (.inr (.inl ⟨j,⟨k,o,p,h,⟨u,hl⟩⟩⟩))
    | ⟨_,.inl ⟨.exceptional ..,h⟩⟩ => h.elim
    | ⟨k,.inr ⟨o,h,j⟩⟩ => .inr (.inr (.inr (.inl ⟨j,⟨k,o,h⟩⟩)))
    | ⟨k,.inl ⟨.omitted o h,_⟩⟩ => .inr (.inr (.inr (.inr ⟨k,o,h⟩)))
  left_inv := by
    rintro (⟨_,⟨_,_,_,⟨_,_⟩,_⟩⟩ | ⟨_,⟨_,_,⟨⟨_,_⟩,_⟩⟩⟩ |
      ⟨_,⟨_,_,_,_,⟨_,_⟩⟩⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩) <;> rfl
  right_inv := by
    rintro ⟨k,⟨x,h⟩ | ⟨_,_,_⟩⟩
    · cases x with
      | short j a h c => obtain ⟨_,_,_⟩ := a; rfl
      | longTorus j a h => obtain ⟨_,_,_⟩ := a; rfl
      | longPlane j a u h => obtain ⟨_,_,_⟩ := a; rfl
      | exceptional => exact h.elim
      | omitted => rfl
    · rfl

private theorem twoCutoffs_mass_le {I : Type*} (f : Fin 2 × I → ℝ) {a : ℝ}
    (hn : ∀ i, 0 ≤ f i)
    (h : ∀ j, Summable (fun z => f (j,z)) ∧ (∑' z, f (j,z)) ≤ a) :
    Summable f ∧ (∑' z, f z) ≤ 2*a := by
  let e := Equiv.sigmaEquivProd (Fin 2) I
  have hg : Summable (f ∘ e) :=
    (summable_sigma_of_nonneg (fun i => hn (e i))).mpr ⟨fun j => (h j).1,Summable.of_finite⟩
  refine ⟨e.summable_iff.mp hg,?_⟩
  rw [← e.tsum_eq f]
  change (∑' i, (f ∘ e) i) ≤ _
  rw [hg.tsum_sigma, tsum_fintype, Fin.sum_univ_two, two_mul]
  exact add_le_add (h 0).2 (h 1).2

private theorem vacuumMass_sum {I J : Type*} {f : I → ℝ} {g : J → ℝ} {a b : ℝ}
    (hf : Summable f ∧ (∑' i, f i) ≤ a) (hg : Summable g ∧ (∑' i, g i) ≤ b) :
    Summable (Sum.elim f g) ∧ (∑' i, Sum.elim f g i) ≤ a+b := by
  refine ⟨Summable.sum _ hf.1 hg.1,?_⟩
  rw [Summable.tsum_sum (f := Sum.elim f g) hf.1 hg.1]
  exact add_le_add hf.2 hg.2

/-- Reassemble the absolute majorant over the full revised index from
the five separate contraction sums. Four branches carry an original
cutoff label. The omitted planar row already contains its signed
cutoff difference. -/
theorem physicalVacuumTreeSplitCutoff_jointMass_of_branchMasses
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (BS BT BP BX BO : ℝ) :
    let short (j : Fin 2) (i : PhysicalVacuumShortIndex D hT e) :=
      let z := i.2.2
      let a : VacuumRegularAllocatedHistory D T (k := i.1+1) e := ⟨i.2.1,z.1,z.2.1.val⟩
      physicalVacuumTreeSplitRow D β ξ hT G cut S O r e (k := i.1)
        (.short j a z.2.1.property z.2.2)
    let longTorus (j : Fin 2) (i : PhysicalVacuumLongTorusIndex D hT e) :=
      let z := i.2.2
      let a : VacuumRegularAllocatedHistory D T (k := i.1+1) e := ⟨i.2.1,z.val.1,z.val.2⟩
      physicalVacuumTreeSplitRow D β ξ hT G cut S O r e (k := i.1) (.longTorus j a z.property)
    let longPlane (j : Fin 2) (i : PhysicalVacuumLongPlaneIndex D hT e) :=
      let z := i.2.2
      let a : VacuumRegularAllocatedHistory D T (k := i.1+1) e := ⟨i.2.1,z.1,z.2.1⟩
      physicalVacuumTreeSplitRow D β ξ hT G cut S O r e (k := i.1)
        (.longPlane j a z.2.2.val z.2.2.property)
    let exception j (i : PhysicalVacuumExceptionalTorusIndex D T e) :=
      physicalVacuumExceptionalCutoffRow D β ξ hT G cut S O r e i.2.1 j i.2.2
    let omitted (i : PhysicalVacuumOmittedIndex D T e) :=
      physicalVacuumTreeSplitRow D β ξ hT G cut S O r e (.omitted i.2.1 i.2.2)
    (∀ j, Summable (fun i => ‖short j i‖) ∧ (∑' i, ‖short j i‖) ≤ BS) →
    (∀ j, Summable (fun i => ‖longTorus j i‖) ∧ (∑' i, ‖longTorus j i‖) ≤ BT) →
    (∀ j, Summable (fun i => ‖longPlane j i‖) ∧ (∑' i, ‖longPlane j i‖) ≤ BP) →
    (∀ j, Summable (fun i => ‖exception j i‖) ∧ (∑' i, ‖exception j i‖) ≤ BX) →
    (Summable (fun i => ‖omitted i‖) ∧ (∑' i, ‖omitted i‖) ≤ BO) →
    let row (z : Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT e k) :=
      physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r e z.2
    Summable (fun i => ‖row i‖) ∧ (∑' i, ‖row i‖) ≤ 2*BS + (2*BT + (2*BP + (2*BX + BO))) := by
  intro short longTorus longPlane exception omitted hS hT' hP hX hO row
  let fS (i : Fin 2 × PhysicalVacuumShortIndex D hT e) := ‖short i.1 i.2‖
  let fT (i : Fin 2 × PhysicalVacuumLongTorusIndex D hT e) := ‖longTorus i.1 i.2‖
  let fP (i : Fin 2 × PhysicalVacuumLongPlaneIndex D hT e) := ‖longPlane i.1 i.2‖
  let fX (i : Fin 2 × PhysicalVacuumExceptionalTorusIndex D T e) := ‖exception i.1 i.2‖
  let fO (i : PhysicalVacuumOmittedIndex D T e) := ‖omitted i‖
  let f := Sum.elim fS (Sum.elim fT (Sum.elim fP (Sum.elim fX fO)))
  have hs := twoCutoffs_mass_le fS (fun _ => norm_nonneg _) hS
  have ht := twoCutoffs_mass_le fT (fun _ => norm_nonneg _) hT'
  have hp := twoCutoffs_mass_le fP (fun _ => norm_nonneg _) hP
  have hx := twoCutoffs_mass_le fX (fun _ => norm_nonneg _) hX
  have hf := vacuumMass_sum hs (vacuumMass_sum ht (vacuumMass_sum hp (vacuumMass_sum hx hO)))
  let eqv := vacuumCutoffBranchesEquiv D hT e
  have he : (fun i => ‖row i‖) ∘ eqv = f := by
    funext i
    rcases i with
      (⟨_,⟨_,_,_,⟨_,_⟩,_⟩⟩ | ⟨_,⟨_,_,⟨⟨_,_⟩,_⟩⟩⟩ |
        ⟨_,⟨_,_,_,_,⟨_,_⟩⟩⟩ | ⟨_,_,_,_⟩ | ⟨_,_,_⟩) <;> rfl
  refine ⟨eqv.summable_iff.mp (he.symm ▸ hf.1),?_⟩
  exact ((eqv.tsum_eq (fun i => ‖row i‖)).symm.trans (congrArg tsum he)).le.trans hf.2

end TiltedIsing.Impl.RG.Packet3

