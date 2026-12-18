-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelfRootMass
public import TiltedIsing.Impl.RG.RouteBReferenceBranchRootMass
public import TiltedIsing.Impl.RG.RouteBReferenceContactRootMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import Mathlib.Tactic

/-! # Absolute root mass of the untrimmed singleton receiving step -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem summable_prod_sum {P A B : Type*} (R : P → A ⊕ B → ℝ)
    (ha : Summable fun z : P × A => R z.1 (.inl z.2))
    (hb : Summable fun z : P × B => R z.1 (.inr z.2)) :
    Summable fun z : P × (A ⊕ B) => R z.1 z.2 := by
  let E := (Equiv.prodComm P (A ⊕ B)).trans (Equiv.sumProdDistrib A B P)
  let F : (A × P) ⊕ (B × P) → ℝ :=
    Sum.elim (fun z => R z.2 (.inl z.1)) (fun z => R z.2 (.inr z.1))
  have ha' : Summable fun z => F (.inl z) := ha.comp_injective (Equiv.prodComm A P).injective
  have hb' : Summable fun z => F (.inr z) := hb.comp_injective (Equiv.prodComm B P).injective
  exact ((Summable.sum F ha' hb').comp_injective E.injective).congr
    (by rintro ⟨t, d | d⟩ <;> rfl)

private theorem summable_unit_prod {P : Type*} (R : P → ℝ) (h : Summable R) :
    Summable fun z : P × Unit => R z.1 :=
  h.comp_injective (fun _ _ h => Prod.ext h (Subsingleton.elim _ _))

private theorem jetWordOrder_zero_eq_zero {n : ℕ} (α : Fin n → JetLeg)
    (h : jetWordOrder α = 0) : ∀ l, (α l).2 = JetMultiIndex.zero := by
  intro l
  have hle : (α l).2.order ≤ jetWordOrder α :=
    Finset.single_le_sum (fun i _ => Nat.zero_le ((α i).2.order)) (Finset.mem_univ l)
  rw [h, Nat.le_zero] at hle
  apply Subtype.ext
  funext i
  have hi : (α l).2.val i ≤ (α l).2.order :=
    Finset.single_le_sum (fun j _ => Nat.zero_le ((α l).2.val j)) (Finset.mem_univ i)
  exact Nat.le_zero.mp (hi.trans_eq hle)

/-- The disc masses and ordinary reserve control the complete signed
root family before field normalization at every positive even degree. -/
theorem Item5PrimitivePrefix.untrimmedRoots_summable_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.p) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1/2)
    (hOrd : X.sourcePrepared j [] = V.value)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖)
    (hPair : ∀ l m, (X.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (hPrep : ∀ w n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → X.sourcePrepared j w n a x = 0)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (n : ℕ) (a : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt) :
    Summable fun z : Pt × OrderedFieldRoot =>
      ‖orderedFieldRoot (X.paired j) (X.sourcePrepared j)
        [(selectedPatchFourierCoord z.1,e)] z.2 (2*n+2) a x‖ := by
  let U := X.sourcePrepared j
  let R (t : Pt) (r : OrderedFieldRoot) :=
    ‖orderedFieldRoot (X.paired j) U [(selectedPatchFourierCoord t,e)] r (2*n+2) a x‖
  have hCarry : Summable (fun t : Pt => R t (.inl ())) :=
    routeB_translatedCarry_summable_of_discMass hκ.le hρ G.scale_pos U hCov e hDisc n a x
  have hCarry' : Summable (fun z : Pt × Unit => R z.1 (.inl z.2)) :=
    (summable_unit_prod (fun t => R t (.inl ())) hCarry).congr
      (by rintro ⟨t, ⟨⟩⟩; rfl)
  refine summable_prod_sum R hCarry' ?_
  by_cases ha : n + jetWordOrder a = 0
  · have hn : n = 0 := by omega
    subst n
    have hOrder : jetWordOrder a = 0 := by simpa only [zero_add] using ha
    have hShape : (fun l => ((a l).1, JetMultiIndex.zero)) = a :=
      funext (fun l => Prod.ext rfl (jetWordOrder_zero_eq_zero a hOrder l).symm)
    have hContact := X.contractionRoots_contact_summable_of_discMass j e G hρ hReserve V hV hSmall
      hOrd hDisc hPair hPrep hCov (fun l => (a l).1) x
    rw [hShape] at hContact
    exact hContact
  · have hSqrt : Real.sqrt (1/2 : ℝ) ≤ 11/15 := Real.sqrt_le_iff.mpr (by norm_num)
    have hSelf : Real.sqrt (1/2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4/5 := by
      linarith only [hSqrt, hReserve]
    exact summable_prod_sum (fun t d => R t (.inr d))
      (routeB_translatedSelfRoots_summable_of_discMass_of_order G hκ hρ hSelf U hCov e hDisc n a x ha)
      (routeB_translatedBranchRoots_summable_of_discMass_of_order G hκ hρ hReserve
        U hCov e V hOrd hV hSmall hDisc n a x ha)

end TiltedIsing.Impl.RG.Packet3
