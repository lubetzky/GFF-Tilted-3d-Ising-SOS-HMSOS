-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionRelabel
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionOrbit
import Mathlib.Tactic

/-! # The four one-compensator insertions in the physical correction cut -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Relabel the two contracted slots and the four receiving slots for
an insertion at the indicated primitive leg. -/
@[expose] def receivingCorrectionRelabel (i : Fin 4) : Equiv.Perm (Fin 6) :=
  ![1, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 2 * Equiv.swap 2 4,
    Equiv.swap 0 2 * Equiv.swap 1 5] i

private theorem receivingCorrectionRelabel_sign (i : Fin 4) :
    (receivingCorrectionRelabel i).sign = 1 := by
  fin_cases i <;> norm_num [receivingCorrectionRelabel, Equiv.Perm.sign_swap]

private theorem relabeledCorrectionQuartic_owner (ρ : Equiv.Perm (Fin 6))
    (k : CorrectionOrbitIndex) (j : Fin 4) :
    ((relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2).symm
      (ρ (correctionOrbitBase (Fin.castAdd 2 j)))).1 = correctionQuarticChild k.1 := by
  let e := relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2
  have h := correctionOrbitOrder_quartic k.1 k.2.1 k.2.2 (k.2.1.symm j)
  rw [Equiv.apply_symm_apply] at h
  have he : e ⟨correctionQuarticChild k.1,
      Fin.cast (correctionOrbitQuartic_length k.1).symm (k.2.1.symm j)⟩ =
      ρ (correctionOrbitBase (Fin.castAdd 2 j)) := congrArg ρ h
  exact congrArg (fun x : Σ i : Fin 2, Fin (correctionOrbitDegree k.1 i + 2) => x.1) (e.symm_apply_eq.mpr he.symm)

private theorem relabeledCorrectionQuadratic_owner (ρ : Equiv.Perm (Fin 6))
    (k : CorrectionOrbitIndex) (j : Fin 2) :
    ((relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2).symm
      (ρ (correctionOrbitBase (Fin.natAdd 4 j)))).1 = correctionQuadraticChild k.1 := by
  let e := relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2
  have h := correctionOrbitOrder_quadratic k.1 k.2.1 k.2.2 (k.2.2.symm j)
  rw [Equiv.apply_symm_apply] at h
  have he : e ⟨correctionQuadraticChild k.1,
      Fin.cast (correctionOrbitQuadratic_length k.1).symm (k.2.2.symm j)⟩ =
      ρ (correctionOrbitBase (Fin.natAdd 4 j)) := congrArg ρ h
  exact congrArg (fun x : Σ i : Fin 2, Fin (correctionOrbitDegree k.1 i + 2) => x.1) (e.symm_apply_eq.mpr he.symm)

private theorem receivingCorrectionOrbit_join (i : Fin 4) (k : CorrectionOrbitIndex) :
    ((relabeledCorrectionOrbitOrder (receivingCorrectionRelabel i)
      k.1 k.2.1 k.2.2).symm 0).1 ≠
      ((relabeledCorrectionOrbitOrder (receivingCorrectionRelabel i)
        k.1 k.2.1 k.2.2).symm 1).1 := by
  have hn : correctionQuarticChild k.1 ≠ correctionQuadraticChild k.1 := by
    cases k.1 <;> decide
  fin_cases i
  · have h₀ := relabeledCorrectionQuartic_owner (receivingCorrectionRelabel 0) k 0
    have h₁ := relabeledCorrectionQuadratic_owner (receivingCorrectionRelabel 0) k 1
    rw [show receivingCorrectionRelabel 0 (correctionOrbitBase (Fin.castAdd 2 (0 : Fin 4))) = 0 by decide] at h₀
    rw [show receivingCorrectionRelabel 0 (correctionOrbitBase (Fin.natAdd 4 (1 : Fin 2))) = 1 by decide] at h₁
    intro h
    exact hn (h₀.symm.trans (h.trans h₁))
  · have h₀ := relabeledCorrectionQuadratic_owner (receivingCorrectionRelabel 1) k 0
    have h₁ := relabeledCorrectionQuartic_owner (receivingCorrectionRelabel 1) k 1
    rw [show receivingCorrectionRelabel 1 (correctionOrbitBase (Fin.natAdd 4 (0 : Fin 2))) = 0 by decide] at h₀
    rw [show receivingCorrectionRelabel 1 (correctionOrbitBase (Fin.castAdd 2 (1 : Fin 4))) = 1 by decide] at h₁
    intro h
    exact hn.symm (h₀.symm.trans (h.trans h₁))
  · have h₀ := relabeledCorrectionQuartic_owner (receivingCorrectionRelabel 2) k 2
    have h₁ := relabeledCorrectionQuadratic_owner (receivingCorrectionRelabel 2) k 1
    rw [show receivingCorrectionRelabel 2 (correctionOrbitBase (Fin.castAdd 2 (2 : Fin 4))) = 0 by decide] at h₀
    rw [show receivingCorrectionRelabel 2 (correctionOrbitBase (Fin.natAdd 4 (1 : Fin 2))) = 1 by decide] at h₁
    intro h
    exact hn (h₀.symm.trans (h.trans h₁))
  · have h₀ := relabeledCorrectionQuadratic_owner (receivingCorrectionRelabel 3) k 0
    have h₁ := relabeledCorrectionQuartic_owner (receivingCorrectionRelabel 3) k 3
    rw [show receivingCorrectionRelabel 3 (correctionOrbitBase (Fin.natAdd 4 (0 : Fin 2))) = 0 by decide] at h₀
    rw [show receivingCorrectionRelabel 3 (correctionOrbitBase (Fin.castAdd 2 (3 : Fin 4))) = 1 by decide] at h₁
    intro h
    exact hn.symm (h₀.symm.trans (h.trans h₁))

/-- The signed group at any of the four primitive legs on the actual
prefix correction carrier. Slot coincidences are allowed. -/
theorem physicalT3_receivingCorrectionOrbit_sum_of_mem
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (i : Fin 4)
    (F : PhysicalT3PlanePrefixCutoff) (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p) (test u z : ℂ) :
    let ρ := receivingCorrectionRelabel i
    let D := relabeledCorrectionOrbitDatum ρ full hB hW
    let d := fun k => (D k).val
    let P₀ : Fin 4 → JetLeg × Pt := full ∘ ρ ∘ correctionOrbitBase ∘ Fin.castAdd 2
    let Q₀ : Fin 2 → JetLeg × Pt := full ∘ ρ ∘ correctionOrbitBase ∘ Fin.natAdd 4
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let X := g (full 0) (full 1) * P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀) *
      J.value 2 (Prod.fst ∘ Q₀) (Prod.snd ∘ Q₀) * test
    (∀ k : CorrectionOrbitIndex,
      (⟨0,d k⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.correction.branch) →
    (∀ k, correctionOrbitInternal full (D k).property.1 ∈ F.correction.internal (d k).pairs) →
    ∃ e : CorrectionOrbitIndex ↪ BinaryBranchAddress F.correction,
      (∀ k, (e k).1.val = d k ∧
        binaryBranchLabels F.correction (e k) = List.ofFn (relabeledCorrectionOrbitPerm ρ k.1 k.2.1 k.2.2) ∧
        binaryBranchWeight F.correction full g K J test u z (e k) = u * z * (-X/96)) ∧
      (∑ k, binaryBranchWeight F.correction full g K J test u z (e k)) = -(u * z * X) :=
  physicalT3_relabeledCorrectionOrbit_sum_of_mem (receivingCorrectionRelabel i)
    (receivingCorrectionRelabel_sign i) (receivingCorrectionOrbit_join i) F.correction full hB hW g K J test u z

/-- Enlarge the prefix cutoff to contain all 96 labelled addresses of
one receiving-leg group, keeping the complete physical internal tuple. -/
theorem physicalT3_receivingCorrectionOrbit_cutCover
    (i : Fin 4) (F : PhysicalT3PlanePrefixCutoff) (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0) :
    let D := relabeledCorrectionOrbitDatum (receivingCorrectionRelabel i) full hB hW
    ∃ G : PhysicalT3PlanePrefixCutoff,
      F.correction.branch ⊆ G.correction.branch ∧
      (∀ q, F.correction.internal q ⊆ G.correction.internal q) ∧
      (∀ k : CorrectionOrbitIndex,
        (⟨0,(D k).val⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ G.correction.branch) ∧
      (∀ k, correctionOrbitInternal full (D k).property.1 ∈ G.correction.internal (D k).val.pairs) := by
  intro D
  let index (k : CorrectionOrbitIndex) : Σ j : ℕ, JetKernelOneStepColorDatum (j+2) :=
    ⟨0, (D k).val⟩
  let branch := Finset.univ.image index
  let internal (q : ℕ) : Finset (Fin (q+q) → JetLeg × Pt) :=
    if h : q = 1 then {correctionOrbitInternal full h} else ∅
  let B := F.correction
  let B' : PhysicalT3PlaneShellCutoff :=
    { B with branch := B.branch ∪ branch, internal := fun q => B.internal q ∪ internal q }
  let G : PhysicalT3PlanePrefixCutoff := { F with correction := B' }
  refine ⟨G, Finset.subset_union_left, fun q => Finset.subset_union_left, ?_, ?_⟩
  · intro k
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  · intro k
    apply Finset.mem_union_right
    change correctionOrbitInternal full (D k).property.1 ∈ internal (D k).val.pairs
    simpa only [internal, dite_eq_left (D k).property.1] using
      Finset.mem_singleton_self (correctionOrbitInternal full (D k).property.1)

/-- In primitive order the replaced leg is the only occurrence moved to
the internal block. The compensator keeps black-before-white order. -/
theorem receivingCorrectionRelabel_words (i : Fin 4) :
    let base := receivingCorrectionRelabel i * correctionOrbitBase
    (∀ j : Fin 4, base (Fin.castAdd 2 j) =
      if j = i then (if i.val % 2 = 0 then 0 else 1) else Fin.natAdd 2 j) ∧
    (∀ j : Fin 2, base (Fin.natAdd 4 j) =
      if i.val % 2 = j.val then Fin.natAdd 2 i else Fin.castAdd 4 j) := by
  fin_cases i <;> decide

end TiltedIsing.Impl.RG.Packet3
