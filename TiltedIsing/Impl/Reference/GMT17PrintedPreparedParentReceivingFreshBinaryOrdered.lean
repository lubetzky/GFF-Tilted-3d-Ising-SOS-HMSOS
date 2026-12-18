-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryLabels
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryCrossed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryLabels
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCanonicalForest
import Mathlib.Tactic

/-! # The actual Wick matching in ordered charge coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Restrict the complete Wick row to a fixed pair of local charge
permutations. Each term contains precisely the original fast pairing
and the original retained factors. The only new sign is the product
of the two complete-word permutations. -/
theorem printedPreparedFreshBinary_wickRow_eq_ordered
    (D : InfraredShellData) (j : ℕ) (h : Hist j) (w : Fin 2 → ℂ)
    (d : ℕ) (S : PrintedPreparedFreshBinarySector d)
    {B : ℝ} (φ : JetLowFamily B S.val.external)
    (π : Equiv.Perm (Fin S.val.external)) (σ : Equiv.Perm (Fin S.val.pairs))
    (ρ : Fin 2 → Equiv.Perm (Fin 4)) (x : Fin 2 → Fin 4 → Position) :
    let A := S.val
    let E : PrintedFreshBinarySlot ≃ Fin (A.pairs + A.pairs + A.external) :=
      printedPreparedBareBranchSlots S
    let T : Equiv.Perm PrintedFreshBinarySlot := Equiv.sigmaCongrRight ρ
    let v (k : Fin (A.pairs + A.pairs + A.external)) :=
      let b := T (E.symm k)
      (jetQuarticWord b.2, x b.1 b.2)
    let g := (chartTwoStartUnitCandidate D).pair h
    let K i := preparedParentPrintedQuarticKernel D j (w i)
    printedPreparedFreshBinaryWickRow D j h w A φ π σ v =
      if S.originalBlack = (fun b => b.2.val % 2 == 0) ∘ T then
        ((∏ i, (Equiv.Perm.sign (ρ i) : ℂ)) *
          ∏ i, (K i).value 4 jetQuarticWord (x i)) *
          (if (diracWickContractionGraph A.family.blackVertex A.family.whiteVertex σ).reachableSetoid = ⊤
          then (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin A.pairs,
            g.value (v (Fin.castAdd A.external (Fin.castAdd A.pairs (σ k))))
              (v (Fin.castAdd A.external (Fin.natAdd A.pairs k)))
          else 0) *
          ∏ i : Fin A.external, φ.jetValue (π i)
            (v (Fin.natAdd (A.pairs + A.pairs) i)).1 (v (Fin.natAdd (A.pairs + A.pairs) i)).2
      else 0 := by
  classical
  intro A E T v g K
  let a (b : PrintedFreshBinarySlot) := jetQuarticWord (ρ b.1 b.2)
  have hm := freshBinary_matchingMask d S a
  change (∀ i, A.mask i (fun k => (v ((A.family.words i).get k)).1)) ↔
    S.originalBlack = (fun b => b.2.val % 2 == 0) ∘ T at hm
  have hlen (i : Fin 2) : 4 = (A.family.words i).length := by
    rw [A.length, congrFun S.property.1 i]
    rfl
  have hv (i : Fin 2) (k : Fin 4) :
      v ((A.family.words i).get (Fin.cast (hlen i) k)) = (jetQuarticWord (ρ i k), x i (ρ i k)) := by
    rw [← freshBinary_wordSlot d S i k]
    change (jetQuarticWord (T (E.symm (E ⟨i,k⟩))).2,
      x (T (E.symm (E ⟨i,k⟩))).1 (T (E.symm (E ⟨i,k⟩))).2) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hk (i : Fin 2) :
      (K i).value (A.family.words i).length (fun k => (v ((A.family.words i).get k)).1)
          (fun k => (v ((A.family.words i).get k)).2) =
        (Equiv.Perm.sign (ρ i) : ℂ) * (K i).value 4 jetQuarticWord (x i) := by
    rw [canonicalForest_value_cast _ (hlen i)]
    refine (congrArg₂ ((K i).value 4)
      (funext fun k => congrArg Prod.fst (hv i k))
      (funext fun k => congrArg Prod.snd (hv i k))).trans ?_
    exact (K i).antisymmetric 4 jetQuarticWord (x i) (ρ i)
  have hp : jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) v =
      if S.originalBlack = (fun b => b.2.val % 2 == 0) ∘ T then
        (∏ i, (Equiv.Perm.sign (ρ i) : ℂ)) * ∏ i, (K i).value 4 jetQuarticWord (x i)
      else 0 := by
    by_cases hgood : S.originalBlack = (fun b => b.2.val % 2 == 0) ∘ T
    · rw [ite_eq_left hgood, ← Finset.prod_mul_distrib]
      unfold jetKernelOneStepInputProduct
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold jetKernelOneStepMaskedInput
      rw [ite_eq_left (hm.mpr hgood i), hk]
    · rw [ite_eq_right hgood]
      have hbad : ¬ ∀ i, A.mask i (fun k => (v ((A.family.words i).get k)).1) :=
        fun h => hgood (hm.mp h)
      push Not at hbad
      obtain ⟨i, hi⟩ := hbad
      unfold jetKernelOneStepInputProduct
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold jetKernelOneStepMaskedInput
      rw [ite_eq_right hi]
  unfold printedPreparedFreshBinaryWickRow jetWickMatchingTerm
  change (jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) v *
    (if (diracWickContractionGraph A.family.blackVertex A.family.whiteVertex σ).reachableSetoid = ⊤
      then gaussianMomentCoefficient (jetKernelOneStepCovariance g.value
        (fun k => v (Fin.castAdd A.external k))) σ else 0)) * _ = _
  rw [hp]
  split <;> simp only [gaussianMomentCoefficient, jetKernelOneStepCovariance, zero_mul]

end TiltedIsing.Impl.Reference.GMT17Printed
