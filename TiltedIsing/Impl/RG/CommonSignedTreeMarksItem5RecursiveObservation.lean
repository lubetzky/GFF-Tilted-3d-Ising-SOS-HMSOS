-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursivePrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredObservationAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteExpansionMass

/-! # Actual recursive occurrences of the four finite observations -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

/-- Descend from each complete signed vacuum atom to the actual incoming
ordinary or sourced child, on the same centered window. -/
noncomputable def expandScalar (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ)
    (e : PosWord) : Item5FiniteExpansion :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  .bind (Item5VacuumRootAddress.window D j (F.lattice j) (e.1 :: e.2)) fun i =>
    i.2.expandChildren (D := D) H H' (X.source j) (Y.source j) i.1.2.mask
      (X.paired j).value (Y.paired j).value
      (fun l => (Fin.cast i.1.2.vacuum l).elim0) (fun l => (Fin.cast i.1.2.vacuum l).elim0)
      (X.expandRemainder F hValid j) (Y.expandRemainder F hValid j)
      (X.expandRemainderChange Y F hValid j)

/-- The signed expanded vacuum atoms give the change of the connected scalar. -/
theorem value_expandScalar (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (j : ℕ) (e : PosWord) :
    (expandScalar X Y F hValid j e).value = Y.centeredScalar F j e - X.centeredScalar F j e := by
  simp only [expandScalar, Item5FiniteExpansion.value_bind, Item5PrimitivePrefix.centeredScalar]
  rw [← Item5VacuumRootAddress.sum_window]
  apply Finset.sum_congr rfl
  intro i _
  exact i.2.value_expandChildren (X.centeredPrefix F j) (Y.centeredPrefix F j)
    _ _ _ _ _ _ _ _ _ _ _ _ (X.value_expandRemainder F hValid j)
    (Y.value_expandRemainder F hValid j) (X.value_expandRemainderChange Y F hValid j)

/-- Expand the numerator mark and the old numerator in a ratio mark,
with the direct source carry already subtracted. -/
noncomputable def expandBilinear (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) : Item5FiniteExpansion :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  .bind (Item5BilinearMark.window D j F P e) fun b =>
    let π := b.2.1
    let l : Fin 2 → JetLeg :=
      fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) (π i), JetMultiIndex.zero)
    let x := fun i => b.1 (π i) + anchor e
    let c : ℂ := ((2 : ℕ).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
    match b.2.2 with
    | .inl i => .scale (c * (1 + Y.outgoing j)⁻¹)
      (i.2.expandChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
        (X.paired j).value (Y.paired j).value
        (fun k => l (Fin.cast i.1.external_eq k)) (fun k => x (Fin.cast i.1.external_eq k))
        (X.expandRemainder F hValid j) (Y.expandRemainder F hValid j)
        (X.expandRemainderChange Y F hValid j))
    | .inr i => .scale (c * ((1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹))
      (i.2.expandChildren (D := D) H (X.source j) i.1.datum.mask (X.paired j).value
        (fun k => l (Fin.cast i.1.external_eq k)) (fun k => x (Fin.cast i.1.external_eq k))
        (X.expandRemainder F hValid j))

/-- The recursively expanded bilinear comparison agrees with the actual
carry-subtracted finite reference read. -/
theorem value_expandBilinear (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    (expandBilinear X Y F P hValid j e v w).value =
      Y.centeredBilinearIncrement F P j e v w - X.centeredBilinearIncrement F P j e v w := by
  change _ = finite Y F P j (.bilinear e v w) - finite X F P j (.bilinear e v w)
  rw [← sum_atomWindow X Y F P j (.bilinear e v w)]
  simp only [expandBilinear, Item5FiniteExpansion.value_bind, atomWindow, atom]
  apply Finset.sum_congr rfl
  rintro ⟨x, π, i | i⟩ _
  · rw [Item5FiniteExpansion.value_scale, i.2.value_expandChildren
      (X.centeredPrefix F j) (Y.centeredPrefix F j) _ _ _ _ _ _ _ _ _ _ _ _
      (X.value_expandRemainder F hValid j) (Y.value_expandRemainder F hValid j)
      (X.value_expandRemainderChange Y F hValid j)]
    simp only [Item5BilinearMark.coefficient, Item5FieldRootAddress.coefficient]
    ring
  · rw [Item5FiniteExpansion.value_scale, i.2.value_expandChildren
      (X.centeredPrefix F j) _ _ _ _ _ _ _ (X.value_expandRemainder F hValid j)]
    simp only [Item5BilinearMark.coefficient, Item5UnmarkedFieldAddress.coefficient]
    ring

/-- Apply the same signed recursive expansion to each of the four
observations. The unit column uses the source injection at its original shell. -/
noncomputable def expand (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) : Item5Observation → Item5FiniteExpansion
  | .scalar e => expandScalar X Y F hValid j e
  | .remainder (e, es) n a x => X.expandRemainderChange Y F hValid (j + 1) ⟨e :: es, n, a, x⟩
  | .bilinear e v w => expandBilinear X Y F P hValid j e v w
  | .unit k e v w v' w' =>
    expandBilinear (X.withUnitSource k e v w) (Y.withUnitSource k e v w) F P hValid j e v' w'

/-- The four finite changes reassemble from the recursively expanded
terms, retaining both the signed Wick labels and the trim probes. -/
theorem value_expand (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (q : Item5Observation) :
    (expand X Y F P hValid j q).value = finite Y F P j q - finite X F P j q := by
  cases q with
  | scalar e => exact value_expandScalar X Y F hValid j e
  | remainder e n a x =>
    rcases e with ⟨e, es⟩
    exact X.value_expandRemainderChange Y F hValid (j + 1) ⟨e :: es, n, a, x⟩
  | bilinear e v w => exact value_expandBilinear X Y F P hValid j e v w
  | unit k e v w v' w' =>
    exact value_expandBilinear (X.withUnitSource k e v w) (Y.withUnitSource k e v w)
      F P hValid j e v' w'

/-- Record the chronological switch as the outer occurrence of every
descendant. The endpoint switch is distinct from the shell-zero switch. -/
noncomputable def expandChronological (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (q : Item5Observation) : Item5FiniteExpansion :=
  .bind (Finset.univ : Finset (Option (Fin (j + 1)))) fun
  | none => expand X (X.replaceBefore Y 0) F P hValid j q
  | some t => expand (X.replaceBefore Y t.val) (X.replaceBefore Y (t.val + 1)) F P hValid j q

/-- At every common finite cutoff the expanded chronological marks
reconstruct the difference. No absolute value is taken in this identity. -/
theorem value_expandChronological (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (j : ℕ) (q : Item5Observation) :
    (expandChronological X Y F P hValid j q).value = finite Y F P j q - finite X F P j q := by
  rw [← sum_switch_finite X Y F P j q, expandChronological, Item5FiniteExpansion.value_bind]
  apply Finset.sum_congr rfl
  intro t _
  cases t <;> simp only [value_expand, switch]

end TiltedIsing.Impl.RG.Packet3.Item5Observation
