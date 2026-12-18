-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPlacement
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialChild

/-! # The covariance placements of the original ordinary shell-zero branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- At shell zero every selected-child contribution to the ordinary
branching birth is zero. The original cutoff mass is dominated by the
pinned complete covariance placements with the sole regular component
on each child and with the endpoint tag on the same cutoff. -/
theorem ordinaryWickMarkMassAtArity_initialBirth_le_covariancePlacement
    {D : KernelChart} (P Q : Item5PrescribedExpansion D)
    (hP : (P.history 0).2 = 0) (hQ : (Q.history 0).2 = 0)
    (F : Item5Cutoff) (r : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
    let H : Hist 0 := fun i => X.history i.val
    let K : Hist 0 := fun i => Y.history i.val
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    X.ordinaryWickMarkMassAtArity Y F 0 r κ b τ keep ≤
      ∑' d : JetKernelOneStepColorDatum (r + 2),
        let q := d.pairs
        let n := d.external
        let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
        ∑ h : ChannelIx d.family,
          ∑ m : Fin h.1.val.toList.length ⊕
              (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)),
            ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
              let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
              let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
              let addr : Item5CenteredAddress d.family [] :=
                ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, .inr m⟩
              ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
                ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
                (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) d.mask
                  (X.paired 0).value (Y.paired 0).value l x (X.addressRemainder 0)
                  (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F w := by
  intro X Y H K s t w
  refine (X.ordinaryWickMarkMassAtArity_le_completeMarkedPlacement Y F 0 r κ b τ keep).trans ?_
  apply ENNReal.tsum_le_tsum
  intro d
  have hsel : Item5CenteredState.selection D 0 ([] : SourceWord) = {.regular} := by
    simp [Item5CenteredState.selection]
  have hpi : Finset.univ.pi (fun _ : Fin (r + 2) => ({.regular} : Finset Item5InputComponent)) =
      {fun _ _ => Item5InputComponent.regular} := by
    ext c
    simp only [Finset.mem_pi, Finset.mem_singleton]
    exact ⟨fun hc => funext fun i => funext fun hi => hc i hi,
      fun he i hi => congrFun (congrFun he i) hi⟩
  apply Finset.sum_le_sum
  intro h _
  simp only [hsel, hpi, Finset.sum_singleton]
  let q := d.pairs
  let n := d.external
  let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let row (m : Item5WickMark h) (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let addr : Item5CenteredAddress d.family [] :=
      ⟨fun k => k.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, m⟩
    ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) d.mask
        (X.paired 0).value (Y.paired 0).value l x (X.addressRemainder 0)
        (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F w
  let I := Fin h.1.val.toList.length ⊕
    (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))
  have hsplit : (∑ m : Item5WickMark h, ∑' z : Z, row m z) =
      (∑ k : Fin (r + 2), ∑' z : Z, row (.inl k) z) + (∑ m : I, ∑' z : Z, row (.inr m) z) :=
    Fintype.sum_sum_type (fun m : Item5WickMark h => ∑' z : Z, row m z)
  refine hsplit.trans_le ?_
  have hzero (k : Fin (r + 2)) (z : Z) : row (.inl k) z = 0 := by
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let addr : Item5CenteredAddress d.family [] :=
      ⟨fun i => i.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, .inl k⟩
    have hz := addr.cutoffMass_ordinaryBirthInitialChild_eq_zero P.toPrimitive Q.toPrimitive
      hP hQ d.mask l x k rfl rfl F τ keep
    let A := addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) d.mask (X.paired 0).value
      (Y.paired 0).value l x (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)
    have hA : A.cutoffMass F w = 0 := hz
    change _ * A.cutoffMass F w = 0
    rw [hA, mul_zero]
  simp only [hzero, tsum_zero, Finset.sum_const_zero, zero_add]
  change (∑ m : I, ∑' z : Z, row (.inr m) z) ≤ ∑ m : I, ∑' z : Z, row (.inr m) z
  exact le_rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
