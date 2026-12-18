-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryRead
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryCut
import TiltedIsing.Impl.RG.FiniteWindowStagedFreeCons
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple

/-! # Ordinary connected orders on the conserving field sector -/

@[expose] public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

/-- The nonempty conserving field coordinates of the connected ordinary
order. The empty coordinate is handled by the vacuum log. -/
noncomputable def stagedOrdinaryCumulantCoords (w : Window)
    (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) (n : ℕ)
    (X : Fin n → PreparedCoords w) : PreparedCoords w := by
  classical
  exact fun u => if u.Nonempty ∧ (∀ l ∈ u, InPhiBlock l) ∧
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation
        (packet7InitialRadius w.D) w.L (stagedTorus w) x l) = 1) then
    stagedCumulantTestWithCovariance w C u n X else 0

/-- On an ordinary tuple, the outgoing conserving order is a finite sum of
divided signed cuts. Each cut carries the full Haar readout. -/
theorem stagedOrdinaryCumulantCoords_outgoing_le_of_retainedMass
    (w : Window) (z d : ℂ) (j : ℕ) {r : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (H κ : ℝ) :
    let T := packet7InitialRadius w.D / 2 * w.L
    letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let KType := NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β)
    let dirs := fun i => (tt i).dirs
    let ν (K : KType) := K.coefficient (selectedTorusGeometryAtRatio w.D z j w.L) 0 dirs
      (Fin.elim0 : Fin 0 → Σ i : Fin (r+1), Fin 0)
      (fun i => (tt i).coeff • (tt i).kernel) (fun _ => 1) ((r+1 : ℂ)⁻¹)
    stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d
      (stagedOrdinaryCumulantCoords w (stagedShellCov w j z) (r+1) (fun i => (tt i).ordinaryValue))) ≤
      ∑' K, stagedOrdinaryMass w H κ (j+1) (K.directions dirs) ((d^(K.degree/2)) • ν K) := by
  classical
  intro T KType dirs ν
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : Finite KType := finite_retainedSubset _ _
  let : Fintype KType := Fintype.ofFinite _
  let hν (K : KType) : IsFiniteMeasure (ν K).variation :=
    stagedOrdinaryRetainedCut_finite_atPrescribedRatio w z j tt K ((r+1 : ℂ)⁻¹)
  let hν' (K : KType) : IsFiniteMeasure ((d^(K.degree/2)) • ν K).variation := by
    let : IsFiniteMeasure (ν K).variation := hν K
    rw [VectorMeasure.variation_smul]
    infer_instance
  let t (K : KType) := stagedRetainedTerm tt K ((d^(K.degree/2)) • ν K) (hν' K)
  have hEq : (∑ K, (t K).ordinaryValue) = stagedFieldDivision w d
      (stagedOrdinaryCumulantCoords w (stagedShellCov w j z) (r+1)
        (fun i => (tt i).ordinaryValue)) := by
    funext u
    rw [Finset.sum_apply, stagedFieldDivision_apply]
    by_cases hu : u.Nonempty ∧ (∀ l ∈ u, InPhiBlock l) ∧
        ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius w.D) w.L (stagedTorus w) x l) = 1
    · rw [stagedOrdinaryCumulantCoords, ite_eq_left hu]
      simp_rw [show ∀ K, (t K).ordinaryValue u = _ from fun K =>
        stagedRetainedTerm_ordinaryValue_fieldDivision tt K (ν K) (hν K) d (hν' K) u,
        ← Finset.mul_sum]
      apply congrArg (d^(u.card/2) * ·)
      let Valid := {S : ∀ i, Finset (Fin (tt i).f) //
        0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced (fun i => (tt i).β) S}
      let E : Valid ≃ KType :=
        { toFun := nativePositionRetainedSubsetOfSlots (fun i => (tt i).even_f) (fun i => (tt i).β)
          invFun := fun K => ⟨K.slots, K.positive, K.balanced⟩
          left_inv := fun _ => rfl
          right_inv := fun K => by cases K; rfl }
      let F (K : KType) := (basis _).coord u (finiteWindowTransferWord w K.colors
        (K.directions dirs) (Fin.elim0 : Fin 0 → ℤ × ℤ) (ν K))
      refine (Fintype.sum_equiv E (F ∘ E) F (fun _ => rfl)).symm.trans ?_
      exact stagedOrdinaryCumulant_coord_eq_retainedCuts_atPrescribedRatio w z j tt u hu.1 (by simpa only [stagedTorus] using hu.2.2)
    · rw [stagedOrdinaryCumulantCoords, ite_eq_right hu, mul_zero]
      refine Finset.sum_eq_zero fun K _ => ?_
      let U := (d^(K.degree/2)) • ν K
      let : IsFiniteMeasure U.variation := hν' K
      change 1 * (basis _).coord u (finiteWindowTransferWord w K.colors
        (K.directions dirs) Fin.elim0 U) = 0
      rw [one_mul]
      by_cases hn : u.Nonempty
      · by_cases hPhi : ∀ l ∈ u, InPhiBlock l
        · apply finiteWindowTransferWord_coord_eq_zero_of_nonconserving w K.degree_even K.colors
            (K.directions dirs) Fin.elim0 U u
          obtain ⟨x, hx⟩ := not_forall.mp (fun h => hu ⟨hn,hPhi,h⟩)
          exact ⟨x, by simpa only [Fin.prod_univ_zero, stagedTorus] using hx⟩
        · exact finiteWindowTransferWord_coord_eq_zero_of_not_all_phi w K.colors
            (K.directions dirs) Fin.elim0 U u hPhi
      · apply finiteWindowTransferWord_coord_eq_zero_of_card_ne w K.colors (K.directions dirs)
          Fin.elim0 U u
        rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
        exact K.degree_pos.ne
  rw [← hEq, tsum_fintype]
  simpa only [t, stagedRetainedTerm, enorm_one, one_mul] using
    stagedOrdinaryNuExt_sum_ordinaryValue_le w H κ (j+1) Finset.univ t

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
