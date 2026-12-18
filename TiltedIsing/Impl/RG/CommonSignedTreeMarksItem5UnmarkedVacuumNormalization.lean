-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumPivotSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedChannelBound
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight

/-! # Cancellation of the jet factors in the one-sided scalar sum -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The complete one-sided scalar row cancels its jet powers against
its normalized child weights. Each moved sine leaf contributes its
own radius to the relative child array. -/
theorem tsum_vacuumLabelRows_cutoffMass_le_of_chargedChildren {D : KernelChart} {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (u : Pt) (F : Item5Cutoff) {b c₁ cΓ M : ℝ} (hb : 0 < b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) 0 c₁ cΓ M)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j
      ((item5AllocationSlots owner i).map (z i).2))
    (U V : Fin (r + 1) → ENNReal) :
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let v (x : P) : Item5UnmarkedVacuumRootedLabel d m := ⟨owner, ⟨h, c⟩, z, x⟩
    let a (x : P) := (item5UnmarkedVacuumRootedLabelEquiv d u).symm (v x)
    let H : Hist j := fun t => X.history t.val
    let p (x : P) := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    let S (x : P) i := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let s := infraredScale D.shell j
    let q := vacuumPairs d
    let L := Item5VacuumRootedLabel.parentOrientations X j d owner z c
    let g i := b ^ (d.degree i + 2) / (d.degree i + 2).factorial *
      s ^ (-engineeringDimension (d.degree i + 2) (item5AllocationSlots owner i).length)
    (∀ x i, Item5VacuumRootedLabel.childRequestWeight (S x i) b s *
      (‖(Item5CenteredState.localState D).childPart H (X.source j)
          (S x i).word (c i) d.family d.mask i (p x).1 (.inr ())‖ₑ +
        (if c i = .regular ∧ d.mask i (S x i).legs then
          ‖(1 + KernelChart.z H)⁻¹ ^ ((S x i).degree / 2)‖ₑ *
            (X.addressRemainder j (S x i)).cutoffMass F (fun _ _ _ => 1) else 0)) ≤ U i) →
    (∀ i, ENNReal.ofReal ((L i).elim 1 (fun _ => M * s)) * U i ≤ V i) →
    (∑' x : P, (X.vacuumLabelRows j (item5VacuumPinnedWord (a x).1) ⟨r, d⟩ (a x).2).cutoffMass
      F (fun _ _ _ => 1)) ≤
      (‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) *
        ∏ i, (ENNReal.ofReal (g i))⁻¹) * ∏ i, V i := by
  intro P v a H p S s q L g hU hV
  let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i k => jetKernelOneStepColorRepresentative (d.color i k))) .external
  let black (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let white (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let G := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
  let K := ENNReal.ofReal (s ^ (jetWordOrder (α ∘ black) + jetWordOrder (α ∘ white)))
  let R i := ENNReal.ofReal ((L i).elim 1 (fun _ => M * s))
  let E i := Item5VacuumRootedLabel.childRequestWeight
    (item5RootedBranchChildRequest d.family d.vacuumPivot owner 0 z ⟨0, rfl⟩ i) b s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hE (x : P) (i : Fin (r + 1)) :
      Item5VacuumRootedLabel.childRequestWeight (S x i) b s = E i := by
    simp only [E, S, Item5VacuumRootedLabel.childRequestWeight, item5RootedBranchChildRequest,
      Item5RemainderSlot.translateSources, List.length_map]
  have hE' (i : Fin (r + 1)) :
      E i = ENNReal.ofReal (g i * s ^ jetWordOrder (α ∘ (d.family.words i).get)) := by
    have hlegs := Item5BranchPlacementLabel.relativeOccurrence_childLegs d.family d.vacuumPivot owner z i
    unfold E Item5VacuumRootedLabel.childRequestWeight
    simp only [item5RootedBranchChildRequest, Item5RemainderSlot.translateSources, List.length_map]
    let gi (n : ℕ) := b ^ n / n.factorial *
      s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
    exact (congrArg (fun l => ENNReal.ofReal (gi (d.family.words i).length * s ^ jetWordOrder l))
      hlegs.symm).trans (congrArg (fun n => ENNReal.ofReal (gi n *
        s ^ jetWordOrder (α ∘ (d.family.words i).get))) (d.length i))
  have hgpos (i : Fin (r + 1)) : 0 < g i := by unfold g; positivity
  have hEpos (i : Fin (r + 1)) : E i ≠ 0 := by rw [hE']; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hEfin (i : Fin (r + 1)) : E i ≠ ⊤ := by rw [hE']; exact ENNReal.ofReal_ne_top
  have hraw := X.tsum_vacuumLabelRows_cutoffMass_le_of_rootedChildren j d owner h c z u F hΓ hM hg hc
    (fun i => (E i)⁻¹ * U i) (fun x i => by
      have hbound := mul_le_mul_right (hU x i) (E i)⁻¹
      rw [hE x i, ← mul_assoc, ENNReal.inv_mul_cancel (hEpos i) (hEfin i), one_mul] at hbound
      exact hbound)
  dsimp only at hraw
  have hexternal : jetWordOrder (α ∘ Fin.natAdd (q + q)) = 0 := by
    let finiteExternal : IsEmpty (Fin n) := ⟨fun i => (Fin.cast d.vacuum i).elim0⟩
    unfold jetWordOrder
    exact Finset.sum_of_isEmpty _
  have hJ : (∑ i, jetWordOrder (α ∘ (d.family.words i).get)) =
      jetWordOrder (α ∘ black) + jetWordOrder (α ∘ white) := by
    rw [item5_ordinaryBranch_jetOrder d.family α, hexternal, add_zero]
    rfl
  have hdeg : (∏ i, E i) = (∏ i, ENNReal.ofReal (g i)) * K := by
    simp_rw [hE', ENNReal.ofReal_mul (hgpos _).le, Finset.prod_mul_distrib]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hs.le _),
      Finset.prod_pow_eq_pow_sum, hJ]
  let row := ∑' x : P, (X.vacuumLabelRows j (item5VacuumPinnedWord (a x).1) ⟨r, d⟩ (a x).2).cutoffMass
    F (fun _ _ _ => 1)
  let Dg := ∏ i, ENNReal.ofReal (g i)
  let C := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal G
  let cost := (∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (black i)) (α (black i))) *
    ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (white i)) (α (white i))
  have hcost : cost = (∏ i, (L i).elim 1 (fun _ => M * s)) *
      s ^ (jetWordOrder (α ∘ black) + jetWordOrder (α ∘ white)) :=
    wickSineAxis_jetFactor_product L (M * s) s (α ∘ black) (α ∘ white)
  have hR (i : Fin (r + 1)) : 0 ≤ (L i).elim 1 (fun _ => M * s) := by
    cases L i <;> simp [mul_nonneg hM hs.le]
  have hG : 0 ≤ G := by unfold G; positivity
  change row ≤ (‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
    ENNReal.ofReal (G * cost)) * ∏ i, (E i)⁻¹ * U i at hraw
  rw [hcost, ENNReal.ofReal_mul hG, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hR i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hR i), Finset.prod_mul_distrib,
    ← mul_assoc ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ] at hraw
  change row ≤ (C * ((∏ i, R i) * K)) * ((∏ i, (E i)⁻¹) * ∏ i, U i) at hraw
  have hinv : (∏ i, E i) * (∏ i, (E i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => ENNReal.mul_inv_cancel (hEpos i) (hEfin i)
  have hcharged : (∏ i, R i) * (∏ i, U i) ≤ ∏ i, V i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => hV i
  have hraw' : (Dg * K) * row ≤ C * ((∏ i, R i) * K) * ∏ i, U i := by
    rw [← hdeg]
    exact (mul_le_mul_right hraw _).trans_eq (by
      rw [show (∏ i, E i) * (C * ((∏ i, R i) * K) * ((∏ i, (E i)⁻¹) * ∏ i, U i)) =
        ((∏ i, E i) * ∏ i, (E i)⁻¹) * (C * ((∏ i, R i) * K) * ∏ i, U i) by ac_rfl,
        hinv, one_mul])
  have hgn : Dg ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hgpos i)).ne'
  have hgt : Dg ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hkn : K ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne'
  have hkt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hh := Item5VacuumRootedLabel.remove_vacuum_jetWeight rfl hgn hgt hkn hkt hraw' hcharged
  have hginv : (∏ i, (ENNReal.ofReal (g i))⁻¹) = Dg⁻¹ := by
    simp_rw [← ENNReal.ofReal_inv_of_pos (hgpos _)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hgpos i).le),
      Finset.prod_inv_distrib, ENNReal.ofReal_inv_of_pos (Finset.prod_pos fun i _ => hgpos i)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (hgpos i).le)]
  change row ≤ (C * ∏ i, (ENNReal.ofReal (g i))⁻¹) * ∏ i, V i
  rw [hginv]
  exact hh

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
