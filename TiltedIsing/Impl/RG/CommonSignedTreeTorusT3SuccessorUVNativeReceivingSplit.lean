-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeReceivingIdentity

/-! # The native test on retained and omitted receiving addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The zero-jet quadratic test, with the lift phase removed on
returning to quotient coordinates. The same split includes both the
finite sample window and its signed infinite complement. -/
@[expose] noncomputable def physicalT3UVQuadraticReceivingSplit {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData) (ζ : ℂ)
    (α : Fin 2 → Fin 4) (root sep : Pt) (y : Fin 2 → Q[T])
    (W : Finset Pt) : ℂ :=
  let j : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
  let hj : (∑ i, (j i).order) < 2 := by simp [j, JetMultiIndex.order, JetMultiIndex.zero]
  let τ := G.flavorTwist (physicalNativeShellChart A)
  let phase := ∏ i, absoluteSitePhase τ (α i) ((![0, sep] : Fin 2 → Pt) i + root)
  let sample := physicalT3OrdinaryQuadraticReceivingSample G A 1 ζ α j hj root sep y
  phase⁻¹ * (physicalT3OrdinaryQuadraticLocalTest G A 1 ζ α j root sep y +
    (∑ m, ∑ t ∈ W, sample m t) + ∑ m, ∑' t : {t : Pt // t ∉ W}, sample m t.val)

/-- Recover the original receiving coefficient at the exact word. The
lifts may be chosen for each original row, including omitted samples. -/
theorem QuotientProductionCutoff.receivingWeight_eq_uvQuadraticReceivingSplit_of_zeroJets
    {T : RGTorusShape} (P : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData) (ζ : ℂ)
    (hn : P.degree = 2) (u : Fin P.degree → JetLeg × Q[T])
    (hu : ∀ j, (u j).1.2 = JetMultiIndex.zero)
    (y : Fin P.degree → Q[T]) (v : QuotientWord T)
    (root sep : Pt)
    (hroot : (root : Q[T]) = (u (Fin.cast hn.symm 0)).2)
    (hsep : (sep : Q[T]) = (u (Fin.cast hn.symm 1)).2 - (u (Fin.cast hn.symm 0)).2)
    (W : Finset Pt) :
    P.receivingWeight G A 1 ζ u y v =
      if (⟨P.degree, physicalT3PreparedReceivingWord u y⟩ : QuotientWord T) = v then
        physicalT3UVQuadraticReceivingSplit G A ζ
          (fun i => (u (Fin.cast hn.symm i)).1.1) root sep (fun i => y (Fin.cast hn.symm i)) W
      else 0 := by
  by_cases hv : (⟨P.degree, physicalT3PreparedReceivingWord u y⟩ : QuotientWord T) = v
  · rw [ite_eq_left hv, ← hv]
    have hb : (∑ i : Fin 2, (u (Fin.cast hn.symm i)).1.2.order) < 2 := by
      simp [hu, JetMultiIndex.order, JetMultiIndex.zero]
    have he := physicalT3_quadraticReceivingWeight_mul_eq_f54_of_lift P G A 1 ζ u y
      1 1 rfl hn hb root sep hroot hsep W
    simpa only [hu, mul_one, physicalT3UVQuadraticReceivingSplit, Function.comp_apply] using he
  · rw [QuotientProductionCutoff.receivingWeight, ite_eq_right hv, ite_eq_right hv]

/-- A finite mask and its complement sum to the full test at the same
original receiving word. This is valid even when the mask depends on
that word's earlier production and image addresses. -/
theorem QuotientProductionCutoff.sum_uvQuadraticReceivingSplit_filter_add_compl
    {T : RGTorusShape} (P : QuotientProductionCutoff T)
    (Y : Finset (Fin P.degree → Q[T])) (keep : (Fin P.degree → Q[T]) → Prop)
    [DecidablePred keep] (test : (Fin P.degree → Q[T]) → ℂ) :
    (∑ y ∈ Y.filter keep, test y) + (∑ y ∈ Y.filter (fun y => ¬ keep y), test y) =
      ∑ y ∈ Y, test y :=
  Finset.sum_filter_add_sum_filter_not _ _ _

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
