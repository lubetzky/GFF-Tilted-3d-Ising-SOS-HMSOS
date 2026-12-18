-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRemainderAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBilinearAddress

/-! # One common occurrence index for the four finite observations -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

/-- The actual root address of each output. The unit read takes the
same address as the bilinear, with a different source input. -/
abbrev Atom (D : KernelChart) (j : ℕ) : Item5Observation → Type
  | .scalar (e, es) => Item5VacuumRootAddress (e :: es)
  | .remainder e n a x => RemainderMark D j e n a x
  | .bilinear e _ _ | .unit _ e _ _ _ _ => Item5BilinearMark e

/-- Apply the common complete window to each of the actual root types. -/
noncomputable def atomWindow (D : KernelChart) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) : (q : Item5Observation) → Finset (Atom D j q)
  | .scalar (e, es) => Item5VacuumRootAddress.window D j (F.lattice j) (e :: es)
  | .remainder e n a x => remainderWindow D F j e n a x
  | .bilinear e _ _ | .unit _ e _ _ _ _ => Item5BilinearMark.window D j F P e

/-- Signed coefficients at fixed observations, with the source insertion
chosen before the unit-column mark is evaluated. -/
noncomputable def atom (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow) (j : ℕ) :
    (q : Item5Observation) → Atom D j q → ℂ
  | .scalar (_, _), i =>
    Item5VacuumRootAddress.coefficient (j := j) (X.centeredPrefix F j) (Y.centeredPrefix F j)
      (fun t => X.history t.val) (fun t => Y.history t.val) (X.source j) (Y.source j)
      (X.paired j) (Y.paired j) i
  | .remainder e n a x, i => remainderMark X Y F j e n a x i
  | .bilinear e v w, i => Item5BilinearMark.coefficient X Y F j e v w i
  | .unit k e v w v' w', i => Item5BilinearMark.coefficient
      (X.withUnitSource k e v w) (Y.withUnitSource k e v w) F j e v' w' i

/-- The common finite signed sum of actual root atoms equals the change
of the corresponding finite evaluation. -/
theorem sum_atomWindow (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) (q : Item5Observation) :
    (∑ i ∈ atomWindow D F P j q, atom X Y F j q i) =
      finite Y F P j q - finite X F P j q := by
  rw [← addressedDifference_eq_sub]
  cases q with
  | scalar e => cases e; rfl
  | remainder e n a x => exact sum_remainderWindow X Y F P j e n a x
  | bilinear e v w => exact Item5BilinearMark.sum_window X Y F P j e v w
  | unit k e v w v' w' =>
    exact Item5BilinearMark.sum_window
      (X.withUnitSource k e v w) (Y.withUnitSource k e v w) F P j e v' w'

/-- A root atom in the finite chronological telescope has a unique
entry for the initial endpoint or the current primitive shell. -/
abbrev ChronologicalAtom (D : KernelChart) (j : ℕ) (q : Item5Observation) :=
  Σ _ : Option (Fin (j + 1)), Atom D j q

/-- The truncation is common to all the chronological buckets. -/
noncomputable def chronologicalWindow (D : KernelChart) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) (q : Item5Observation) : Finset (ChronologicalAtom D j q) :=
  Finset.univ.sigma fun _ => atomWindow D F P j q

/-- The actual term at an endpoint or shell switch uses the two adjacent
prefixes, with precisely the same finite probes. -/
noncomputable def chronologicalAtom (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (q : Item5Observation) : ChronologicalAtom D j q → ℂ
  | ⟨none, i⟩ => atom X (X.replaceBefore Y 0) F j q i
  | ⟨some t, i⟩ => atom (X.replaceBefore Y t.val) (X.replaceBefore Y (t.val + 1)) F j q i

/-- The finite signed chronological sum reassembles the scalar, remainder,
generated bilinear, and carry-subtracted unit column at a common cutoff. -/
theorem sum_chronologicalWindow (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) (q : Item5Observation) :
    (∑ i ∈ chronologicalWindow D F P j q, chronologicalAtom X Y F j q i) =
      finite Y F P j q - finite X F P j q := by
  rw [← sum_switch_finite X Y F P j q]
  simp only [chronologicalWindow, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  cases t <;> simp only [chronologicalAtom, sum_atomWindow, switch]

end TiltedIsing.Impl.RG.Packet3.Item5Observation
