-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPrimitiveFibre
import Mathlib.Tactic

/-! # The normalized signed unary row at one UV image tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Carry one original UV image tuple through the normalized unary vertex.
The equivalence puts its receiving factors into child order while the
UV line product remains in the tuple's original order. -/
theorem physicalT3_unaryQuotientVertex_eq_imagePair
    {T : RGTorusShape} (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (ha : (a.words 0).length = 4)
    (R : Finset (Fin (1 + 1) → JetLeg × Q[T]))
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (α : Fin 2 → JetLeg) (x : Fin 2 → Q[T])
    (p : PhysicalT3ProductionVertex a [] (physicalT3QuotientWindow (torusFirstStepModePeriodLattice T) R))
    {I : Type*} [Fintype I] (iSlot : I ≃ Fin (a.words 0).length)
    (recv : I → (JetLeg × Q[T]) → ℂ) (line : I → ℂ) (B : ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let p' := physicalT3QuotientProductionEquiv Γ a [] R p
    let v := physicalT3CutoffVertexEquiv a [] (physicalT3QuotientWindow Γ R)
      α (fun i => (x i).out) p
    let z := p'.2.2.1.val
    let F (t : Fin (1 + 1 + 2)) := recv (iSlot.symm ((unaryUVChildSlots a ha).symm t))
    let child := (Nat.factorial 4 : ℂ) * B *
      (∏ i, recv i (physicalT3QuotientLeg Γ (v.children 0 (iSlot i)))) * ∏ i, line i
    (Nat.factorial 2 : ℂ)⁻¹ *
      ((physicalT3CutoffVertexFactor ([] : SourceWord) p.1 p.2.1 *
          jetKernelOneStepDatumNormalization a *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z)
            p.2.2.2.1.val p.2.2.2.2.val) * child) =
      ((((Equiv.Perm.sign p.2.1 : ℂ) * a.wickSign) / (Nat.factorial 2 : ℂ)) *
        B * ((F 0 (z 0) * g (z 0) (z 1)) * F 1 (z 1)) *
          (F 2 (α (p.2.1 0), x (p.2.1 0)) * F 3 (α (p.2.1 1), x (p.2.1 1)))) *
          ∏ i, line i := by
  intro Γ p' v z F child
  let f j := recv (iSlot.symm j)
  let K j := f j (physicalT3QuotientLeg Γ (v.children 0 j))
  have hprod : (∏ i, recv i (physicalT3QuotientLeg Γ (v.children 0 (iSlot i)))) =
      ∏ j, K j := by
    rw [← iSlot.prod_comp K]
    apply Finset.prod_congr rfl
    intro i _
    simp only [K, f, Equiv.symm_apply_apply]
  dsimp only [child]
  have hsplit (c f d l : ℂ) : c * (f * (d * l)) = (c * (f * d)) * l := by ring
  rw [hprod, hsplit]
  exact congrArg (· * ∏ i, line i) (physicalT3_unaryQuotientVertex_eq_orderedPair a ha R g α x p f B)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
