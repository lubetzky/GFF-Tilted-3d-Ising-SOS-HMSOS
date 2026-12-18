-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3QuotientChildAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneVertex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass

/-! # Projecting a matched plane upper address to the native quotient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- On a window with unique lifts, project a native plane vertex into
the quotient cutoff. The inverse uses the window lift only for the
internal positions. Labelled allocation, output permutation and BBF
history are transported independently of the positions. -/
@[expose] noncomputable def physicalT3PlaneUpperWindowEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) {word lifted : SourceWord}
    (hw : word.length = lifted.length)
    {P : Finset (Fin (q + q) → JetLeg × Pt)}
    {N : Finset (Fin (q + q) → JetLeg × Q[Γ])}
    (e : ↥P ≃ ↥N) :
    PhysicalT3ProductionVertex a lifted P ≃
      PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ N) :=
  let allocation := (finCongr hw).symm.arrowCongr (Equiv.refl (Fin s))
  (allocation.prodCongr ((Equiv.refl _).prodCongr (e.prodCongr (Equiv.refl _)))).trans
    (physicalT3QuotientProductionEquiv Γ a word N).symm

/-- When the internal window map is quotient projection, the
correspondence reads the same child slot on both sides. The result
applies also to occurrences used as residual determinant entries. -/
theorem physicalT3PlaneUpperWindowEquiv_child
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) {word lifted : SourceWord}
    (hw : word.length = lifted.length)
    {P : Finset (Fin (q + q) → JetLeg × Pt)}
    {N : Finset (Fin (q + q) → JetLeg × Q[Γ])}
    (e : ↥P ≃ ↥N) (he : ∀ z : ↥P, (e z).val = physicalT3QuotientLeg Γ ∘ z.val)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : PhysicalT3ProductionVertex a lifted P) (i : Fin s) (j : Fin (a.words i).length) :
    let p := physicalT3PlaneUpperWindowEquiv Γ a hw e v
    let xQ := fun t => (x t : Q[Γ])
    let torus := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ N)
      α (fun t => (xQ t).out) p
    physicalT3QuotientLeg Γ (physicalT3PlaneChildWord α x v i j) =
      physicalT3QuotientLeg Γ (torus.children i j) := by
  intro p xQ torus
  rw [physicalT3QuotientProductionEquiv_child Γ a word N α xQ p i j]
  have h : (physicalT3QuotientProductionEquiv Γ a word N p).2 =
      (v.2.1, e v.2.2.1, v.2.2.2) := by
    change ((physicalT3QuotientProductionEquiv Γ a word N)
      ((physicalT3QuotientProductionEquiv Γ a word N).symm _)).2 = _
    rw [Equiv.apply_symm_apply] <;> rfl
  rw [h]
  change physicalT3QuotientLeg Γ
      (jetKernelOneStepOccurrences v.2.2.1.val (α ∘ v.2.1) (x ∘ v.2.1) _) =
    jetKernelOneStepOccurrences (e v.2.2.1).val (α ∘ v.2.1) (xQ ∘ v.2.1) _
  rw [he]
  generalize (a.words i).get j = t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · simp only [jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply]
  · simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply,
      physicalT3QuotientLeg, xQ]

/-- Transporting the ordered source labels without changing their
owners preserves the native factorials and the output sign. This
includes different translates of the same physical edge. -/
theorem physicalT3CutoffVertexFactor_eq_of_wordLength {s n : ℕ} {word lifted : SourceWord}
    (hw : word.length = lifted.length) (owner : Fin lifted.length → Fin s)
    (π : Equiv.Perm (Fin n)) :
    physicalT3CutoffVertexFactor word (owner ∘ finCongr hw) π =
      physicalT3CutoffVertexFactor lifted owner π := by
  classical
  have hlength (i : Fin s) :
      (subword word (owner ∘ finCongr hw) i).length = (subword lifted owner i).length := by
    rw [subword_length_eq_card, subword_length_eq_card]
    exact Fintype.card_congr ((finCongr hw).subtypeEquiv fun _ => Iff.rfl)
  simp only [physicalT3CutoffVertexFactor, hw, hlength]

end TiltedIsing.Impl.RG.Packet3
