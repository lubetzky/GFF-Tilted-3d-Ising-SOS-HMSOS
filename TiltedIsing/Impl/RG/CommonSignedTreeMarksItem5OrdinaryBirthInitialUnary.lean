-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthUnaryPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceWeights

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthRequests
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstWickChild
import Mathlib.Tactic

/-! # The ordinary first-shell unary covariance columns -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem cutoffMass_unaryProduct_scale (A : Fin 1 → Item5AddressFamily)
    (z : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    ((Item5AddressFamily.product A).scale z).cutoffMass F w =
      ‖z‖ₑ * (A 0).cutoffMass F w := by
  let e : ((i : Fin 1) → (A i).Ix) ≃ (A 0).Ix := Equiv.piUnique fun i => (A i).Ix
  let f := fun v => Item5RemainderSlot.trimOccurrenceMass (A 0) F w 1 v
  rw [← one_mul (((Item5AddressFamily.product A).scale z).cutoffMass F w),
    ← tsum_trimOccurrenceMass_eq]
  calc
    _ = ∑' v : (i : Fin 1) → (A i).Ix, ‖z‖ₑ * f (v 0) :=
      tsum_congr (Item5CenteredAddress.unaryProduct_occurrenceMass A z F w 1)
    _ = _ := by
      rw [ENNReal.tsum_mul_left, show (∑' v : (i : Fin 1) → (A i).Ix, f (v 0)) = ∑' v, f v
        from e.tsum_eq f]
      unfold f
      rw [tsum_trimOccurrenceMass_eq, one_mul]

namespace Item5CenteredAddress

/-- A first-shell unary covariance column reads the new initial endpoint
with its original mask. The unary forest has no links and its sole
endpoint supplies the tag. -/
theorem cutoffMass_ordinaryInitialUnary_covariance_eq
    {D : KernelChart} {q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (addr : Item5CenteredAddress a []) (H K : Hist 0) (hz : KernelChart.z K = 0)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let p := addr.childSlot l x 0
    (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).cutoffMass F w =
      ‖addr.wickFactor (D := D) H K Γ Γ' mask g g' l x‖ₑ *
        if mask 0 p.legs then (new p).cutoffMass F w else 0 := by
  intro p
  let B (i : Fin 1) := Item5ChildRequest.addressList old new marked none
    (addr.childRequests (D := D) H K Γ Γ' mask l x i)
  let u : Item5CenteredUnmarkedAddress a [] := ⟨addr.1, addr.2.1, addr.2.2.1, addr.2.2.2.1⟩
  let W := addr.wickFactor (D := D) H K Γ Γ' mask g g' l x
  have hlen := (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1
  have hlinks : item5WickLinks 0 addr.2.1.2.val
      (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x) = [] :=
    List.length_eq_zero_iff.mp (List.length_ofFn.trans hlen)
  have ha : addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked =
      ((Item5AddressFamily.product B).scale W).withWickLinks
        (item5WickLinks 0 addr.2.1.2.val (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x)) := by
    unfold addressChildren
    simp only [ne_eq, not_true_eq_false, false_and, ite_false]
    rfl
  rw [ha, hlinks, show ∀ A : Item5AddressFamily, A.withWickLinks [] = A by
    intro A
    cases A
    rfl, cutoffMass_unaryProduct_scale]
  apply congrArg (‖W‖ₑ * ·)
  calc
    _ = (Item5ChildRequest.addressList new (fun _ => .single 0) (fun _ => .single 0)
          none (u.childRequests (D := D) K Γ' mask l x 0)).cutoffMass F w :=
      addr.cutoffMass_covarianceRequests_eq_unmarked H K Γ Γ' mask l x 0 k hk old new marked none F w
    _ = _ := u.cutoffMass_child_initial_eq K hz Γ' mask l x 0 hc new F w

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
