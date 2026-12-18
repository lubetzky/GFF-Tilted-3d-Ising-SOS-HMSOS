-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientRecursion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered

/-! # Binding the nested finite quotient history in the incoming field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The physically shifted quotient covariance for both the selected
line and the grouped residual entries of a shell history. -/
@[expose] noncomputable def quotientShellPairing {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (l m : JetLeg × Q[T]) : ℂ :=
  let D := physicalNativeShellChart A
  let g := criticalComplexShells D (physicalShellRatio (PhysicalT2BulkHistory.state A V k).1) false k
  finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist D) g
    (finiteVolumeBBFSiteLeg Γ[T] l) (finiteVolumeBBFSiteLeg Γ[T] m)

/-- A source-independent diagonal assignment keeps the original Fourier
mode and both receiving site coordinates. -/
@[expose] def PreparedDiagonalOccurrence {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (w : SourceWord) (v : QuotientWord T) :=
  {a : Fin G.modes × (Fin 2 → Q[T]) //
    w = [] ∧ ⟨2, physicalT3KineticSiteWord G a.1 a.1 a.2⟩ = v}

noncomputable instance preparedDiagonalOccurrenceFintype {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (w : SourceWord) (v : QuotientWord T) :
    Fintype (PreparedDiagonalOccurrence G w v) := by
  unfold PreparedDiagonalOccurrence
  infer_instance

/-- Read a signed diagonal insertion in raw kernel units, retaining
the original Fourier mode and one receiving site for each leg. -/
@[expose] noncomputable def preparedDiagonalSiteWeight {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (D : Fin G.modes → ℂ)
    (j : Fin G.modes) (x : Fin 2 → Q[T]) : ℂ :=
  (Nat.factorial 2 : ℂ) * D j *
    ∏ i, physicalT3AssignedSlotSiteCoefficient G (physicalT3KineticModeWord j j i) (x i)

/-- Read the independently specified diagonal insertion at its exact
receiving site word. Its nonempty source coefficients vanish. -/
@[expose] noncomputable def preparedDiagonalSiteCoefficient {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (D : Fin G.modes → ℂ)
    (w : SourceWord) (v : QuotientWord T) : ℂ :=
  if w = [] then
    ∑ j : Fin G.modes, ∑ x : Fin 2 → Q[T],
      if (⟨2, physicalT3KineticSiteWord G j j x⟩ : QuotientWord T) = v then
        preparedDiagonalSiteWeight G D j x
      else 0
  else 0

/-- A source-independent diagonal insertion distributes over the
original diagonal indices and the receiving site assignments. -/
theorem preparedDiagonalSiteCoefficient_eq_occurrenceSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (D : Fin G.modes → ℂ)
    (w : SourceWord) (v : QuotientWord T) :
    preparedDiagonalSiteCoefficient G D w v =
      ∑ a : PreparedDiagonalOccurrence G w v, preparedDiagonalSiteWeight G D a.val.1 a.val.2 := by
  let M := Fin G.modes × (Fin 2 → Q[T])
  let weight (a : M) := preparedDiagonalSiteWeight G D a.1 a.2
  let keep (a : M) := w = [] ∧ (⟨2, physicalT3KineticSiteWord G a.1 a.1 a.2⟩ : QuotientWord T) = v
  have h : preparedDiagonalSiteCoefficient G D w v =
      ∑ a : M, if keep a then weight a else 0 := by
    rw [Fintype.sum_prod_type]
    by_cases hw : w = [] <;> simp [preparedDiagonalSiteCoefficient, keep, weight, hw]
  rw [h, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun _ => by simp [keep]) _

/-- The actual signed kinetic entry in the incoming units. -/
@[expose] noncomputable def preparedKineticDiagonal {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (j : Fin G.modes) : ℂ :=
  let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
  ((1 + z)^(-(1/2 : ℂ))) ^ 2 * kineticSubtraction G A V k j j

section History

variable {T : RGTorusShape}
variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable (V : JetKernel A.shell.p)
variable (F : ℕ → QuotientShellCutoff T)

/-- Independent finite quotient recursion in raw kernel units. The
primitive cutoff belongs to the seed. Each subsequent formal contraction
uses the supplied native vertex windows, followed by the physical
projection, conversion and signed kinetic insertion at the next depth. -/
@[expose] noncomputable def preparedQuotientCoefficient
    (seed : SourceWord → QuotientWord T → ℂ) : ℕ → SourceWord → QuotientWord T → ℂ
  | 0 => seed
  | k + 1 => fun w v =>
      let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k + 1)).1
      (∑ b ∈ (F k).productions, b.preparedCoefficient G A (k + 1) z (quotientShellPairing G A V k)
        (preparedQuotientCoefficient seed k) w v) +
        preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V (k + 1)) w v

/-- The nested fibres keep a lower atom in every contributing child
slot at every depth. The seed includes the original primitive atoms,
including prescribed insertions made in that input. The regular
recursion itself inserts the signed kinetic subtraction. -/
@[expose] def PreparedQuotientAtom
    (Seed : SourceWord → QuotientWord T → Type) : ℕ → SourceWord → QuotientWord T → Type
  | 0 => Seed
  | k + 1 => fun w v =>
      (Σ b : ↥((F k).productions), b.val.PreparedOccurrence w v (PreparedQuotientAtom Seed k)) ⊕
        PreparedDiagonalOccurrence G w v

noncomputable instance preparedQuotientAtomFintype
    (Seed : SourceWord → QuotientWord T → Type) [∀ w v, Fintype (Seed w v)]
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    Fintype (PreparedQuotientAtom G F Seed k w v) := by
  induction k generalizing w v with
  | zero => exact inferInstanceAs (Fintype (Seed w v))
  | succ k ih =>
    letI (a : SourceWord) (u : QuotientWord T) := ih a u
    unfold PreparedQuotientAtom
    infer_instance

/-- The amplitude of a nested finite prepared occurrence. The child
weights are multiplied at the native vertex before exterior collection. -/
@[expose] noncomputable def preparedQuotientAtomWeight
    {Seed : SourceWord → QuotientWord T → Type}
    (seedWeight : ∀ w v, Seed w v → ℂ) :
    ∀ k w v, PreparedQuotientAtom G F Seed k w v → ℂ
  | 0, w, v, a => seedWeight w v a
  | k + 1, w, v, .inl a =>
      let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k + 1)).1
      a.1.val.preparedOccurrenceWeight G A (k + 1) z (quotientShellPairing G A V k) w v
        (preparedQuotientAtomWeight seedWeight k) a.2
  | k + 1, _, _, .inr a => preparedDiagonalSiteWeight G (preparedKineticDiagonal G A V (k + 1)) a.val.1 a.val.2

/-- An exact primitive cutoff binding propagates to each ordered child
coefficient of the independent finite quotient recursion. All dependent
fibres are finite, including at the empty source word. -/
theorem preparedQuotientCoefficient_eq_atomSum_of_seed
    (seed : SourceWord → QuotientWord T → ℂ)
    (Seed : SourceWord → QuotientWord T → Type) [∀ w v, Fintype (Seed w v)]
    (seedWeight : ∀ w v, Seed w v → ℂ)
    (hseed : ∀ w v, seed w v = ∑ a, seedWeight w v a)
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    preparedQuotientCoefficient G A V F seed k w v =
      ∑ a : PreparedQuotientAtom G F Seed k w v, preparedQuotientAtomWeight G A V F seedWeight k w v a := by
  induction k generalizing w v with
  | zero =>
    change seed w v = ∑ a ∈ @Finset.univ (Seed w v)
      (preparedQuotientAtomFintype G F Seed 0 w v), seedWeight w v a
    rw [show @Finset.univ (Seed w v) (preparedQuotientAtomFintype G F Seed 0 w v) =
      (Finset.univ : Finset (Seed w v)) from
        congrArg (@Finset.univ (Seed w v)) (Subsingleton.elim _ _)]
    exact hseed w v
  | succ k ih =>
    classical
    let P := PreparedQuotientAtom G F Seed k
    letI (w : SourceWord) (v : QuotientWord T) : Fintype (P w v) :=
      preparedQuotientAtomFintype G F Seed k w v
    let U := Σ b : ↥((F k).productions), b.val.PreparedOccurrence w v P
    letI : Fintype U := by unfold U; infer_instance
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k + 1)).1
    let g := quotientShellPairing G A V k
    let K := preparedQuotientCoefficient G A V F seed k
    let D := preparedKineticDiagonal G A V (k + 1)
    let inherited (b : U) := b.1.val.preparedOccurrenceWeight G A (k + 1) z g w v
      (preparedQuotientAtomWeight G A V F seedWeight k) b.2
    let kinetic (b : PreparedDiagonalOccurrence G w v) :=
      preparedDiagonalSiteWeight G D b.val.1 b.val.2
    calc
      _ = (∑ b : ↥((F k).productions), ∑ h, inherited ⟨b, h⟩) +
          ∑ h : PreparedDiagonalOccurrence G w v, kinetic h := by
        change (∑ b ∈ (F k).productions, b.preparedCoefficient G A (k + 1) z g K w v) +
          preparedDiagonalSiteCoefficient G D w v = _
        have hkin :
            preparedDiagonalSiteCoefficient G D w v = ∑ h, kinetic h :=
          preparedDiagonalSiteCoefficient_eq_occurrenceSum G D w v
        apply congrArg₂ (· + ·) _ hkin
        rw [← Finset.sum_coe_sort (F k).productions]
        apply Finset.sum_congr rfl
        intro b _
        exact b.val.preparedCoefficient_eq_occurrenceSum_of_childSum G A (k + 1) z g K P
          (preparedQuotientAtomWeight G A V F seedWeight k) ih w v
      _ = ∑ h : U ⊕ PreparedDiagonalOccurrence G w v, Sum.elim inherited kinetic h := by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        change _ = (∑ h : Σ b : ↥((F k).productions), b.val.PreparedOccurrence w v P,
          inherited h) + _
        rw [Fintype.sum_sigma]
      _ = _ := by
        change (∑ h : U ⊕ PreparedDiagonalOccurrence G w v, Sum.elim inherited kinetic h) =
          ∑ h ∈ @Finset.univ (U ⊕ PreparedDiagonalOccurrence G w v)
            (preparedQuotientAtomFintype G F Seed (k + 1) w v),
            preparedQuotientAtomWeight G A V F seedWeight (k + 1) w v h
        rw [show @Finset.univ (U ⊕ PreparedDiagonalOccurrence G w v)
            (preparedQuotientAtomFintype G F Seed (k + 1) w v) =
            (Finset.univ : Finset (U ⊕ PreparedDiagonalOccurrence G w v)) from
              congrArg (@Finset.univ (U ⊕ PreparedDiagonalOccurrence G w v)) (Subsingleton.elim _ _)]
        apply Finset.sum_congr rfl
        intro h _
        cases h <;> rfl

end History

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

