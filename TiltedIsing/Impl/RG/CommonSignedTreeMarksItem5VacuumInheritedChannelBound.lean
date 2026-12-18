-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedNormalized
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import Mathlib.Tactic

/-! # Incoming degree and jet weights in the rooted vacuum sum -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

private theorem remove_vacuum_jetWeight {E G K C R A A' row : ENNReal}
    (hE : E = G * K) (hG₀ : G ≠ 0) (hGtop : G ≠ ⊤) (hK₀ : K ≠ 0) (hKtop : K ≠ ⊤)
    (hraw : E * row ≤ C * (R * K) * A) (hcharge : R * A ≤ A') :
    row ≤ (C * G⁻¹) * A' := by
  calc
    row = (G⁻¹ * K⁻¹) * (E * row) := by
      rw [hE, show G⁻¹ * K⁻¹ * (G * K * row) = (G⁻¹ * G) * (K⁻¹ * K) * row by ac_rfl,
        ENNReal.inv_mul_cancel hG₀ hGtop, ENNReal.inv_mul_cancel hK₀ hKtop, one_mul, one_mul]
    _ ≤ (G⁻¹ * K⁻¹) * (C * (R * K) * A) := mul_le_mul_right hraw _
    _ = (C * G⁻¹) * (R * A) := by
      rw [show G⁻¹ * K⁻¹ * (C * (R * K) * A) = (K⁻¹ * K) * ((C * G⁻¹) * (R * A)) by
        ac_rfl, ENNReal.inv_mul_cancel hK₀ hKtop, one_mul]
    _ ≤ _ := mul_le_mul_right hcharge _

/-- At fixed allocation, history and relative requests, the vacuum jet
powers cancel exactly. Each moved sine child supplies its own radius
factor. The scalar row still uses the original cutoff and its tag. -/
theorem tsum_weightedVacuumRow_inherited_le_of_chargedChildren {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hgShell : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (q : ENNReal) (U T U' T' : Fin (r + 1) → ENNReal) :
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let v (x : P) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let out (x : P) := (item5VacuumRootedLabelEquiv d u).symm (v x)
    let s := infraredScale D.shell j
    let pairs := vacuumPairs d
    let L := parentOrientations X j d owner z c
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .external
    let B (i : Fin pairs) := Fin.castAdd n (Fin.castAdd pairs i)
    let W (i : Fin pairs) := Fin.castAdd n (Fin.natAdd pairs i)
    let g i := b ^ (d.family.words i).length / ((d.family.words i).length).factorial *
      s ^ (-engineeringDimension (d.family.words i).length (item5AllocationSlots owner i).length)
    let radius i := ENNReal.ofReal ((L i).elim 1 (fun _ => M * s))
    let holds (ts : List (Option ℕ)) := ∃ t ∈ ts, t ∈ tags
    (∀ x i, let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      childRequestWeight S b s * childMass X Y j d u (v x) F κ τ i (fun _ => True) ≤ U i) →
    (∀ x i, let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      childRequestWeight S b s * childMass X Y j d u (v x) F κ τ i holds ≤ q * T i) →
    (∀ i, radius i * U i ≤ U' i) →
    (∀ i, radius i * T i ≤ T' i) →
    (∑' x, Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
        (item5VacuumPinnedWord (out x).1) ⟨⟨r, d⟩, (out x).2⟩) ≤
      (‖parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (pairs - r) * (c₁ / s) ^ r) *
        ∏ i, (ENNReal.ofReal (g i))⁻¹) *
        (if tag then q * ∑ p, ∏ i, if i = p then T' i else U' i else ∏ i, U' i) := by
  intro P v out s pairs L α n B W g radius holds hU hT hU' hT'
  let E i := childRequestWeight
    (item5RootedBranchChildRequest d.family d.vacuumPivot owner 0 z ⟨0, rfl⟩ i) b s
  let C := ‖parentNormalizer d owner‖ₑ *
    ENNReal.ofReal ((cΓ * s) ^ (pairs - r) * (c₁ / s) ^ r)
  let row (x : P) := Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
    (item5VacuumPinnedWord (out x).1) ⟨⟨r, d⟩, (out x).2⟩
  let J := jetWordOrder (α ∘ B) + jetWordOrder (α ∘ W)
  let K := ENNReal.ofReal (s ^ J)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg (i) : 0 < g i := by unfold g; positivity
  have hexternal : jetWordOrder (α ∘ Fin.natAdd (pairs + pairs)) = 0 := by
    let finiteExternal : IsEmpty (Fin n) := ⟨fun i => (Fin.cast d.vacuum i).elim0⟩
    unfold jetWordOrder
    exact Finset.sum_of_isEmpty _
  have hJ : (∑ i, jetWordOrder (α ∘ (d.family.words i).get)) = J := by
    rw [item5_ordinaryBranch_jetOrder d.family α, hexternal, add_zero]
    rfl
  have hE (i) : E i = ENNReal.ofReal (g i * s ^ jetWordOrder (α ∘ (d.family.words i).get)) := by
    have hlegs := Item5BranchPlacementLabel.relativeOccurrence_childLegs
      d.family d.vacuumPivot owner z i
    unfold E childRequestWeight
    simp only [item5RootedBranchChildRequest, Item5RemainderSlot.translateSources, List.length_map]
    exact congrArg (fun l => ENNReal.ofReal (g i * s ^ jetWordOrder l)) hlegs.symm
  let Dg := ∏ i, ENNReal.ofReal (g i)
  have hdegree : ∏ i, E i = Dg * K := by
    simp_rw [hE, ENNReal.ofReal_mul (hg _).le, Finset.prod_mul_distrib]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hs.le _),
      Finset.prod_pow_eq_pow_sum, hJ]
  have hgn : Dg ≠ 0 := by
    unfold Dg
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hg i)).ne'
  have hgt : Dg ≠ ⊤ := ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hkn : K ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hs _)).ne'
  have hkt : K ≠ ⊤ := ENNReal.ofReal_ne_top
  let A := if tag then q * ∑ p, ∏ i, if i = p then T i else U i else ∏ i, U i
  let A' := if tag then q * ∑ p, ∏ i, if i = p then T' i else U' i else ∏ i, U' i
  have hcharged : (∏ i, radius i) * A ≤ A' := by
    cases tag
    · simp only [A, A', Bool.false_eq_true, ite_false, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => hU' i
    · simp only [A, A', ite_true]
      rw [mul_left_comm]
      apply mul_le_mul_right
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => by split_ifs <;> first | exact hU' i | exact hT' i
  have hraw := tsum_weightedVacuumRow_inherited_mul_le_of_childBounds
    X Y j d owner h c k z F tags tag u hκ hτ hΓ hM hgShell q U T hU hT
  let G := (cΓ * s) ^ (pairs - r) * (c₁ / s) ^ r
  let R := ∏ i, (L i).elim 1 (fun _ => M * s)
  let cost := (∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))) *
    ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i))
  change (∏ i, E i) * (∑' x, row x) ≤
    (‖parentNormalizer d owner‖ₑ * ENNReal.ofReal (G * cost)) * A at hraw
  have hcost : cost = R * s ^ J := wickSineAxis_jetFactor_product L (M * s) s (α ∘ B) (α ∘ W)
  have hR (i) : 0 ≤ (L i).elim 1 (fun _ => M * s) := by cases L i <;> simp [mul_nonneg hM hs.le]
  have hG : 0 ≤ G := by unfold G; positivity
  rw [hdegree, hcost, ENNReal.ofReal_mul hG, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hR i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hR i), ← mul_assoc ‖parentNormalizer d owner‖ₑ] at hraw
  change Dg * K * (∑' x, row x) ≤ C * ((∏ i, radius i) * K) * A at hraw
  have hh := remove_vacuum_jetWeight rfl hgn hgt hkn hkt hraw hcharged
  have hginv : (∏ i, (ENNReal.ofReal (g i))⁻¹) = Dg⁻¹ := by
    simp_rw [← ENNReal.ofReal_inv_of_pos (hg _)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hg i).le),
      Finset.prod_inv_distrib,
      ENNReal.ofReal_inv_of_pos (Finset.prod_pos fun i _ => hg i)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (hg i).le)]
  change (∑' x, row x) ≤ (C * ∏ i, (ENNReal.ofReal (g i))⁻¹) * A'
  rw [hginv]
  exact hh

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
