-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryOrdered
import Mathlib.Tactic

/-! # Route each matching factor to its original quartic slot -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The occurrence equivalence from canonical Wick coordinates back
to the two ordered physical words, with each word permutation included. -/
@[expose] noncomputable def printedPreparedFreshBinarySlots {d : ℕ}
    (S : PrintedPreparedFreshBinarySector d) (ρ : Fin 2 → Equiv.Perm (Fin 4)) :
    Fin (S.val.pairs + S.val.pairs + S.val.external) ≃ PrintedFreshBinarySlot :=
  (printedPreparedBareBranchSlots S).symm.trans (Equiv.sigmaCongrRight ρ)

/-- In a selected Wick matching, a fast black slot has no separate
factor, a fast white slot owns its covariance factor, and a retained
slot owns its indexed packet factor. This product is on the original
quartic slots, so white offsets can be summed within each vertex. -/
theorem printedPreparedFreshBinary_product_on_slots {d : ℕ}
    (S : PrintedPreparedFreshBinarySector d) (ρ : Fin 2 → Equiv.Perm (Fin 4))
    (π : Equiv.Perm (Fin S.val.external))
    (L : PrintedFreshBinarySlot → PrintedFreshBinarySlot → ℂ)
    (σ : Equiv.Perm (Fin S.val.pairs))
    (V : Fin (2 * (d + 1)) → PrintedFreshBinarySlot → ℂ) :
    let A := S.val
    let E := printedPreparedFreshBinarySlots S ρ
    let b (i : Fin A.pairs) := E (Fin.castAdd A.external (Fin.castAdd A.pairs i))
    let w (i : Fin A.pairs) := E (Fin.castAdd A.external (Fin.natAdd A.pairs i))
    let r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot :=
      (S.retainedEmbedding π).trans (Equiv.sigmaCongrRight ρ).toEmbedding
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let factors : Fin (A.pairs + A.pairs + A.external) → ℂ :=
      Fin.addCases (Fin.addCases (fun _ => 1) (fun i => L (b (σ i)) (w i)))
        (fun i => V (c (π i)) (r (c (π i))))
    (∏ i, L (b (σ i)) (w i)) * (∏ i, V i (r i)) =
      ∏ v : PrintedFreshBinarySlot, factors (E.symm v) := by
  intro A E b w r c factors
  rw [← E.prod_comp (fun v => factors (E.symm v))]
  simp only [Equiv.symm_apply_apply]
  let l (i : Fin A.pairs) := L (b (σ i)) (w i)
  let v (i : Fin A.external) := V (c (π i)) (r (c (π i)))
  change _ = ∏ i : Fin (A.pairs + A.pairs + A.external),
    Fin.append (Fin.append (fun _ => 1) l) v i
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.prod_const_one, one_mul]
  exact congrArg ((∏ i, L (b (σ i)) (w i)) * ·) ((π.trans c).prod_comp (fun i => V i (r i))).symm

/-- When the colour mask agrees, every fast white position is a
white slot in its original word, and every fast black position is a
black slot in its original word. The retained occurrence lookup uses
the same exterior permutation that indexes the probe. -/
theorem printedPreparedFreshBinary_slots_roles {d : ℕ}
    (S : PrintedPreparedFreshBinarySector d) (ρ : Fin 2 → Equiv.Perm (Fin 4))
    (π : Equiv.Perm (Fin S.val.external))
    (hm : S.originalBlack = (fun b => b.2.val % 2 == 0) ∘ Equiv.sigmaCongrRight ρ) :
    let A := S.val
    let E := printedPreparedFreshBinarySlots S ρ
    let b (i : Fin A.pairs) := E (Fin.castAdd A.external (Fin.castAdd A.pairs i))
    let w (i : Fin A.pairs) := E (Fin.castAdd A.external (Fin.natAdd A.pairs i))
    let r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot :=
      (S.retainedEmbedding π).trans (Equiv.sigmaCongrRight ρ).toEmbedding
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    (∀ i, (b i).2.val % 2 = 0) ∧ (∀ i, (w i).2.val % 2 = 1) ∧
      (∀ i, E (Fin.natAdd (A.pairs + A.pairs) i) = r (c (π i))) := by
  intro A E b w r c
  refine ⟨fun i => beq_iff_eq.mp ((congrFun hm _).symm.trans (S.originalBlack_fast.1 i)),
    fun i => ?_, fun i => ?_⟩
  · have h : ((w i).2.val % 2 == 0) = false :=
      (congrFun hm _).symm.trans (S.originalBlack_fast.2 i)
    have hn : (w i).2.val % 2 ≠ 0 := fun he => by simp [he] at h
    omega
  · change E (Fin.natAdd (A.pairs + A.pairs) i) =
      E (Fin.natAdd (A.pairs + A.pairs) (π.symm (c.symm (c (π i)))))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Connect the white factors to original chart labels without
permuting any of the slow packets. The displayed signs are exactly
those of the two complete words and of the selected Wick matching. -/
theorem printedPreparedFreshBinary_wickRow_eq_slotProduct
    (D : InfraredShellData) (j : ℕ) (h : Hist j) (w : Fin 2 → ℂ)
    {d l : ℕ} (q : Probe l (2 * (d + 1))) (S : PrintedPreparedFreshBinarySector d)
    (π : Equiv.Perm (Fin S.val.external)) (σ : Equiv.Perm (Fin S.val.pairs))
    (ρ : Fin 2 → Equiv.Perm (Fin 4)) (u : Fin 2 → Fin 4 → Position)
    (hm : S.originalBlack = (fun b => b.2.val % 2 == 0) ∘ Equiv.sigmaCongrRight ρ)
    (hc : (diracWickContractionGraph S.val.family.blackVertex
      S.val.family.whiteVertex σ).reachableSetoid = ⊤) :
    let A := S.val
    let E := printedPreparedFreshBinarySlots S ρ
    let B (i : Fin A.pairs) := E (Fin.castAdd A.external (Fin.castAdd A.pairs i))
    let W (i : Fin A.pairs) := E (Fin.castAdd A.external (Fin.natAdd A.pairs i))
    let r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot :=
      (S.retainedEmbedding π).trans (Equiv.sigmaCongrRight ρ).toEmbedding
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let v (i : Fin (A.pairs + A.pairs + A.external)) :=
      let a := E i
      (jetQuarticWord a.2, u a.1 a.2)
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let φ := preparedParentCellProbe D q
    let ψ : JetLowFamily (chartCellSamplingRadius D l) A.external := fun i => φ (c i)
    let factors : Fin (A.pairs + A.pairs + A.external) → ℂ :=
      Fin.addCases
        (Fin.addCases (fun _ => 1)
          (fun i => g (v (Fin.castAdd A.external (Fin.castAdd A.pairs (σ i))))
            (v (Fin.castAdd A.external (Fin.natAdd A.pairs i)))))
        (fun i => φ.jetValue (c (π i)) (jetQuarticWord (r (c (π i))).2)
          (u (r (c (π i))).1 (r (c (π i))).2))
    printedPreparedFreshBinaryWickRow D j h w A ψ π σ v =
      ((∏ i, (Equiv.Perm.sign (ρ i) : ℂ)) * (Equiv.Perm.sign σ : ℂ)) *
        ((∏ i, (preparedParentPrintedQuarticKernel D j (w i)).value 4 jetQuarticWord (u i)) *
          ∏ a : PrintedFreshBinarySlot, factors (E.symm a)) := by
  intro A E B W r c v g φ ψ factors
  have h := printedPreparedFreshBinary_wickRow_eq_ordered D j h w d S ψ π σ ρ u
  dsimp only at h
  erw [ite_eq_left hm, ite_eq_left hc] at h
  change printedPreparedFreshBinaryWickRow D j _ w A ψ π σ v =
    ((∏ i, (Equiv.Perm.sign (ρ i) : ℂ)) *
      ∏ i, (preparedParentPrintedQuarticKernel D j (w i)).value 4 jetQuarticWord (u i)) *
      ((Equiv.Perm.sign σ : ℂ) * ∏ i, g (v (Fin.castAdd A.external (Fin.castAdd A.pairs (σ i))))
        (v (Fin.castAdd A.external (Fin.natAdd A.pairs i)))) *
      ∏ i : Fin A.external, φ.jetValue (c (π i)) (v (Fin.natAdd (A.pairs + A.pairs) i)).1
        (v (Fin.natAdd (A.pairs + A.pairs) i)).2 at h
  rw [h]
  let L (a b : PrintedFreshBinarySlot) :=
    g (jetQuarticWord a.2, u a.1 a.2) (jetQuarticWord b.2, u b.1 b.2)
  let V (i : Fin (2 * (d + 1))) (a : PrintedFreshBinarySlot) :=
    φ.jetValue i (jetQuarticWord a.2) (u a.1 a.2)
  have hp := printedPreparedFreshBinary_product_on_slots S ρ π L σ V
  change (∏ i, L (B (σ i)) (W i)) * (∏ i, V i (r i)) = _ at hp
  have hret := (printedPreparedFreshBinary_slots_roles S ρ π hm).2.2
  change ∀ i, E (Fin.natAdd (A.pairs + A.pairs) i) = r (c (π i)) at hret
  have hV : (∏ i : Fin A.external, φ.jetValue (c (π i))
        (v (Fin.natAdd (A.pairs + A.pairs) i)).1 (v (Fin.natAdd (A.pairs + A.pairs) i)).2) =
        ∏ i, V i (r i) := by
    calc
      _ = ∏ i : Fin A.external, V (c (π i)) (r (c (π i))) := by
        apply Finset.prod_congr rfl
        intro i _
        change V (c (π i)) (E (Fin.natAdd (A.pairs + A.pairs) i)) = _
        rw [hret]
      _ = _ := (π.trans c).prod_comp (fun i => V i (r i))
  rw [hV]
  change _ * ((Equiv.Perm.sign σ : ℂ) * ∏ i, L (B (σ i)) (W i)) * _ = _
  rw [← hp]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
