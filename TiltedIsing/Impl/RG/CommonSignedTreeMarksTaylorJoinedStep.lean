-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorBranchMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorSelfMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCarry

import Mathlib.Tactic

/-! # The one-shell ordinary joined recurrence on the Taylor chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Split the positive mass of a disjoint union of two families. -/
theorem taylor_tsum_sum {A B : Type} (F : A ⊕ B → ENNReal) :
    (∑' a, F a) = (∑' a : A, F (.inl a)) + ∑' b : B, F (.inr b) := by
  have hF : F = Sum.elim (F ∘ Sum.inl) (F ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  conv_lhs => rw [hF, ENNReal.summable.tsum_sum ENNReal.summable]
  rfl

private theorem taylor_tsum_tagged_sum {A B : Type} (T : A ⊕ B → Prop) (F : A ⊕ B → ENNReal) :
    (∑' a : {i // T i}, F a.val) =
      (∑' a : {i : A // T (.inl i)}, F (.inl a.val)) +
        ∑' b : {i : B // T (.inr i)}, F (.inr b.val) := by
  rw [← Equiv.subtypeSum.symm.tsum_eq (fun a : {i // T i} => F a.val), taylor_tsum_sum]
  rfl

/-- Split carry, unary and branching masses on their canonical sum type. -/
theorem taylor_tsum_three {I U B : Type} (F : I ⊕ U ⊕ B → ENNReal) :
    (∑' a, F a) = (∑' a : I, F (.inl a)) +
      ((∑' a : U, F (.inr (.inl a))) + ∑' a : B, F (.inr (.inr a))) :=
  (taylor_tsum_sum F).trans (congrArg ((∑' a : I, F (.inl a)) + ·)
    (taylor_tsum_sum (fun a : U ⊕ B => F (.inr a))))

private theorem taylor_tsum_tagged_three {I U B : Type} (T : I ⊕ U ⊕ B → Prop)
    (F : I ⊕ U ⊕ B → ENNReal) :
    (∑' a : {a // T a}, F a.val) = (∑' a : {a : I // T (.inl a)}, F (.inl a.val)) +
      ((∑' a : {a : U // T (.inr (.inl a))}, F (.inr (.inl a.val))) +
        ∑' a : {a : B // T (.inr (.inr a))}, F (.inr (.inr a.val))) :=
  (taylor_tsum_tagged_sum T F).trans (congrArg ((∑' a : {a : I // T (.inl a)}, F (.inl a.val)) + ·)
    (taylor_tsum_tagged_sum (fun a : U ⊕ B => T (.inr a)) (fun a => F (.inr a))))

/-- The old-unit presentation uses exactly the production Taylor
output, with the same address and initial-tag functions. -/
theorem KernelChart.taylorMarkInput_contract_eq_rootOut
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ) :
    let H : Hist (j + 1) := fun i => h i.val
    let R := (D.rootOut V h j).map (D.rem (j + 1))
    let ζ := 1 + KernelChart.z H
    ζ ≠ 0 → ((D.taylorMarkInput H R).map (JetKernel.normalize ζ)).contract (D.pair H) =
      D.rootOut V h (j + 1) := by
  intro H R ζ hζ
  rw [D.taylorMarkInput_eq H R, ← D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) hζ]
  rfl

/-- The actual Taylor remainder propagates its joined mass and its
initial-tagged restriction with the same unary and branching costs.
The carry cost is charged to the inherited spatial family. -/
theorem KernelChart.taylorRemainder_step_joinedMass_of_joined
    (D : KernelChart) (hD : D.loc = .taylor) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ Cb Cs : ℝ, 0 < Cb ∧ 0 < Cs ∧
        ∀ (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ),
          @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
          ∀ {c₁ cΓ b : ℝ}, 1 ≤ b →
          let H : Hist (j + 1) := fun i => h i.val
          let s := infraredScale D.shell (j + 1)
          let g := D.oldUnitPair H
          JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
          let ζ := 1 + KernelChart.z H
          ‖(h (j + 1)).2‖ ≤ 1 / 96 →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          ∀ x n m : ℝ, 0 ≤ x → 0 ≤ n → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
            let R := (D.rootOut V h j).map (D.rem (j + 1))
            let Q := D.taylorMarkInput H R
            (∑' a, wickJoinedNormAt (R.term a) κ b s) ≤ ENNReal.ofReal n →
            (∑' a : {a : R.Ix // R.initialR a = true}, wickJoinedNormAt (R.term a.val) κ b s) ≤
              ENNReal.ofReal m →
            (∑' a, wickJoinedNormAt (Q.term a) κ b s) ≤ ENNReal.ofReal x →
            let O := (D.rootOut V h (j + 1)).map (D.rem (j + 2))
            let t := infraredScale D.shell (j + 2)
            let τ := Real.sqrt cΓ / b
            let ratio := c₁ / cΓ
            (∑' a, wickJoinedNormAt (O.term a) κ b t) ≤
              ENNReal.ofReal (jetFlowCarryDecay * n + Cs * τ ^ 2 * x + Cb * ratio * x ^ 2) ∧
            (∑' a : {a : O.Ix // O.initialR a = true}, wickJoinedNormAt (O.term a.val) κ b t) ≤
              ENNReal.ofReal ((jetFlowCarryDecay + Cs * τ ^ 2 + Cb * ratio * x) * m) := by
  obtain ⟨cb, hcb, hbranch⟩ := D.taylorPreparedBranch_joinedMass_of_joined hD
  obtain ⟨cs, hcs, hself⟩ := D.taylorPreparedSelf_joinedMass_of_joined hD
  refine ⟨min cb cs, lt_min hcb hcs, fun κ hκ hk => ?_⟩
  obtain ⟨Cb, hCb, hbranch⟩ := hbranch κ hκ (hk.trans (min_le_left _ _))
  obtain ⟨Cs, hCs, hself⟩ := hself κ hκ (hk.trans (min_le_right _ _))
  refine ⟨Cb, Cs, hCb, hCs, ?_⟩
  intro V h j hvalid c₁ cΓ b hb H s g S ζ hz hreserve x n m hx hn hm hsmall R Q hR hM hQ O t τ ratio
  have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by change ‖1 + (h (j + 1)).2 - 1‖ ≤ _; rwa [add_sub_cancel_left]
  have hζ : ζ ≠ 0 := by
    intro hzero
    rw [hzero, zero_sub, norm_neg, norm_one] at hz'
    norm_num at hz'
  have htag : (∑' a : {a : Q.Ix // Q.initialR a = true}, wickJoinedNormAt (Q.term a.val) κ b s) ≤
      ENNReal.ofReal m := (D.taylorMarkInput_taggedJoinedMass_eq H R κ b s).le.trans hM
  have hI (i : R.Ix) : (R.term i).IsIrrelevant := D.rem_isIrrelevant _ _
  have hcarry := D.taylorPreparedCarry_joinedMass_of_small hD H R κ b hκ.le
    (zero_le_one.trans hb) hz hI
  have hcarry₁ := hcarry.1.trans (mul_le_mul_right hR _)
  have hcarry₂ := hcarry.2.trans (mul_le_mul_right hM _)
  have hselfC := hself H Q hvalid hb S hζ hz' hreserve x m hQ htag
  have hbranchC := hbranch H Q hvalid hb S hζ hreserve x m hx hm hsmall hQ htag
  let P := (Q.map (JetKernel.normalize ζ)).contract (D.pair H)
  let F (a : P.Ix) := wickJoinedNormAt (D.rem (j + 2) (P.term a)) κ b t
  let T (a : P.Ix) := P.initialR a = true
  have hE : O = P.map (D.rem (j + 2)) :=
    (congrArg (fun r => r.map (D.rem (j + 2))) (D.taylorMarkInput_contract_eq_rootOut V h j hζ)).symm
  have hRatio : 0 ≤ ratio := div_nonneg S.line_pos.le S.gram_pos.le
  have hq : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
  rw [hE]
  let I := Q.Ix
  let U := JetKernelOneStepCanonicalSelfIndex × I
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)
  change (∑' a : I ⊕ U ⊕ B, F a) ≤ _ ∧ (∑' a : {a : I ⊕ U ⊕ B // T a}, F a.val) ≤ _
  constructor
  · refine (taylor_tsum_three (fun a : I ⊕ U ⊕ B => F a)).le.trans ?_
    refine (add_le_add hcarry₁ (add_le_add hselfC.1 hbranchC.1)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · refine (taylor_tsum_tagged_three (fun a : I ⊕ U ⊕ B => T a) (fun a => F a)).le.trans ?_
    refine (add_le_add hcarry₂ (add_le_add hselfC.2 hbranchC.2)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end TiltedIsing.Impl.RG.Packet3
