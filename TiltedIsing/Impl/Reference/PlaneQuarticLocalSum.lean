-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimLabel
import TiltedIsing.Impl.Reference.PlaneLabelTermDerivative
import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticSubtraction
import Mathlib.Tactic

/-! # The ordinary quartic local symbol before the Taylor trim -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

private theorem planeLatticeLeaf_at_zero (D : AdaptedInfraredCutoffData) {n : ℕ}
    (ν : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation]
    (dirs : Fin n → List (Fin 2)) (α : Fin n → Fin 4) :
    planeLatticeLeaf (r := 0) (f := fun _ => n) (v := 0) D ν dirs α (fun _ => 0) =
      if ordinaryJetOrder dirs = 0 then ν Set.univ else 0 := by
  let P := packet7C3Parameters D
  have hμ : Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (α x) •
        (0 : ℝ × ℝ))) finZeroElim = (fun _ : Fin n ⊕ Fin 0 => 0) := by
    funext k
    cases k with
    | inl l => simp [referenceWickCenterMomentum_zero]
    | inr l => exact Fin.elim0 l
  unfold planeLatticeLeaf
  rw [hμ]
  have hRead : planeLeafReadout (r := 0) (f := fun _ => n) (src := fun _ => 0) (v := 0)
      P (planeHalf_pos D) ν (fun _ => 0) = ν Set.univ := by
    unfold planeLeafReadout
    have hphase : planeLeafPhase (r := 0) (f := fun _ => n) (src := fun _ => 0)
        (v := 0) P (planeHalf_pos D) (fun _ => 0) = fun _ => 1 := by
      funext x
      simp [planeLeafPhase]
    rw [hphase, VectorMeasure.integral_const, ContinuousLinearMap.mul_apply']
    simp
  by_cases hOrder : ordinaryJetOrder dirs = 0
  · rw [if_pos hOrder, planeLeafSymbolTerm_noDirs _ _ dirs hOrder, hRead]
  · rw [if_neg hOrder]
    have hslot : ∃ k, dirs k ≠ [] := by
      by_contra hn
      push_neg at hn
      exact hOrder ((ordinaryJetOrder_eq_zero_iff dirs).mpr hn)
    obtain ⟨k, hk⟩ := hslot
    have hDeriv : planeDerivFactor P (planeHalf_pos D) 0 (dirs k) = 0 := by
      cases h : dirs k with
      | nil => exact (hk h).elim
      | cons v vs => simp [planeDerivFactor]
    unfold planeLeafSymbolTerm
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hDeriv, zero_mul]

/-- The local quartic part of each untrimmed row is its zero-momentum quartic symbol.
Derivative-labelled quartics contribute zero. -/
theorem planeLabelLoc_quartic_eq_zeroMomentum
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (l : I) [IsFiniteMeasure (U l).variation]
    (α : Fin 4 → Fin 4) (p : Fin 4 → ℝ × ℝ) :
    planeLabelLoc D deg col dirs U 4 l α p =
      planeLabelTerm D deg col dirs U 4 l α (fun _ => 0) := by
  classical
  unfold planeLabelTerm planeLabelLoc
  by_cases hd : deg l = 4
  · simp only [dite_eq_left hd, planeColourLeaf]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs with hMatch
    · rw [planeLatticeLeaf_at_zero]
      simp [planeTrimLocal, hd]
    · rfl
  · simp only [dite_eq_right hd]

/-- At a conserved quartic origin, the signed sum of local quartic rows is
the canonical zero-momentum quartic symbol. -/
theorem planeLabelLoc_quartic_hasSum_of_symbolInv
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (K : JetKernel D.shell.p) (j : ℕ) (sRead : ℝ) (c : ℕ → ℂ)
    (hInv : PlaneLeafSymbolInv D deg col dirs U j c K)
    (α : Fin 4 → Fin 4) (p : Fin 4 → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α (fun _ => 0) i = 0) :
    HasSum (fun l => c 4 * planeLabelLoc D deg col dirs U 4 l α p)
      ((JetKernel.localize D.shell.p sRead (K.localReadout sRead)).symbol 3 α p) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hm : jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) = 0 := by
    simpa [jetWordMomentum, infraredPhysicalMomenta, infraredSignedMomentum] using hcons
  have hRecip : InfraredReciprocalMomentum
      (jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α 0) := by
    simp only [hm, zero_add, jetQuasiMomentum, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
    exact ⟨0, 0, by ext <;> simp⟩
  rw [JetKernel.localize_quartic_symbol_eq_origin,
    K.localize_quartic_symbol_zero_eq sRead α hRecip]
  have hR : 0 < 2 * infraredScale D.shell j :=
    mul_pos zero_lt_two (div_pos D.shell.dStar.property (by positivity))
  have hZero : ∀ k : Fin 4, momentumNorm (D.A ((fun _ : Fin 4 => (0 : ℝ × ℝ)) k)) <
      2 * infraredScale D.shell j := by simpa [momentumNorm] using fun _ : Fin 4 => hR
  refine (hInv 2 α (fun _ => 0) hZero hcons).congr_fun fun l => ?_
  rw [planeLabelLoc_quartic_eq_zeroMomentum]

end TiltedIsing.Impl.Reference.Packet7R1
