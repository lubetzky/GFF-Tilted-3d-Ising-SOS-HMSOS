-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryOrder
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryOutgoing
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSlope
import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioInputCost
import all TiltedIsing.Impl.RG.FiniteWindowStagedVacuumCap
import all TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple

/-! # Signed ordinary order bounds for finite presentations -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

private theorem ordinaryAnchoredVariation_lt_top_of_termCost
    (w : Window) {H : ℝ} (hH : 0 < H) (κ : ℝ) (j : ℕ) (t : StagedTerm w)
    (h : ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel < ⊤) :
    stagedAnchoredVariation w κ (stagedScale j) (stagedScale_pos j) (t.coeff • t.kernel) < ⊤ := by
  have h' : stagedOrdinaryMass w H κ j t.dirs (t.coeff • t.kernel) < ⊤ := by
    let : Fact (0 < stagedScale j * stagedTorus w) :=
      ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
    have e1 := stagedOrdinaryMass_eq_ordinaryJetMass w H κ j t.dirs (t.coeff • t.kernel)
    have e2 := ordinaryJetMass_coeff_measure_eq_staged w j κ H hH.le t
    exact lt_of_eq_of_lt (e1.trans e2) h
  by_contra! hTop
  rw [top_le_iff] at hTop
  unfold stagedOrdinaryMass at h'
  have hPos : 0 < ENNReal.ofReal ((H * Real.sqrt (stagedScale j)) ^ t.f *
      (stagedScale j) ^ ordinaryJetOrder t.dirs) * ENNReal.ofReal (((stagedScale j)^2)⁻¹) := by
    have := stagedScale_pos j
    positivity
  rw [hTop, ENNReal.mul_top hPos.ne'] at h'
  exact (lt_irrefl ⊤) h' 

/-- From a finite presentation of the incoming ordinary action, the
outgoing order of positive size `r + 1` has a geometric ordinary price
uniform in the period. -/
theorem stagedOrdinaryCumulantCoords_outgoing_le_of_list
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ A Γ : ℝ, 0 < κ₀ ∧ 1 ≤ A ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z d : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      ‖z‖ ≤ 1/2 → ‖d‖ ≤ 9/8 → 1 ≤ stagedScale j*L → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ H : ℝ, 16 * Real.sqrt Γ ≤ H → ∀ r : ℕ, ∀ l : List (StagedTerm w),
      let M := (l.map fun t => ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel).sum
      M < ⊤ →
      stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d
        (stagedOrdinaryCumulantCoords w (stagedShellCov w j z) (r+1)
          (fun _ => stagedOrdinaryListValue l))) ≤ (4 * ENNReal.ofReal (A^r)) * M^(r+1) := by
  classical
  obtain ⟨κ₀, A, Γ, hκ₀, hA, hΓ, hBound⟩ :=
    stagedOrdinaryRetainedTuple_outgoingMass_le_atPrescribedRatios P
  refine ⟨κ₀, A, Γ, hκ₀, hA, hΓ, ?_⟩
  intro i z d j L hL N w hz hd hR κ hκ hκ₀' H hH r l M hM
  have hH₀ : 0 < H :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hH
  let cost (t : StagedTerm w) := ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel
  let term (t : Fin (r+1) → Fin l.length) :=
    stagedOrdinaryCumulantCoords w (stagedShellCov w j z) (r+1) (fun i => (l[t i]).ordinaryValue)
  have hValue : stagedOrdinaryListValue l = ∑ t : Fin l.length, (l[t]).ordinaryValue :=
    list_map_sum_eq_fin l StagedTerm.ordinaryValue
  have hTerms : stagedOrdinaryCumulantCoords w (stagedShellCov w j z) (r+1)
      (fun _ => stagedOrdinaryListValue l) = ∑ t, term t := by
    funext u
    rw [Finset.sum_apply]
    simp only [term, stagedOrdinaryCumulantCoords]
    split_ifs
    · simp_rw [hValue]
      exact MultilinearMap.map_sum (stagedCumulantTestWithCovariance w (stagedShellCov w j z) u (r+1))
        (fun _ (t : Fin l.length) => (l[t]).ordinaryValue)
    · simp
  let A₀ := 4 * ENNReal.ofReal (A^r)
  have hTerm (t : Fin (r+1) → Fin l.length) :
      stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d (term t)) ≤
        A₀ * ∏ i, cost l[t i] := by
    let tt (i : Fin (r+1)) := l[t i]
    let absorb (a : StagedTerm w) : StagedTerm w :=
      { a with
        coeff := 1
        kernel := a.coeff • a.kernel
        finite_variation := by
          let : IsFiniteMeasure a.kernel.variation := a.finite_variation
          rw [VectorMeasure.variation_smul]
          infer_instance }
    have hEach (i : Fin (r+1)) : cost (tt i) < ⊤ := by
      have hM' : (∑ j : Fin l.length, cost l[j]) = M := (list_map_sum_eq_fin l cost).symm
      exact ((Finset.single_le_sum (f := fun j : Fin l.length => cost l[j])
        (fun j _ => zero_le) (Finset.mem_univ (t i))).trans_eq hM').trans_lt hM
    have hAnch (i : Fin (r+1)) :
        stagedAnchoredVariation w κ (stagedScale j) (stagedScale_pos j) (absorb (tt i)).kernel < ⊤ :=
      ordinaryAnchoredVariation_lt_top_of_termCost w hH₀ κ j (tt i) (hEach i)
    have hCost (i : Fin (r+1)) : stagedOrdinaryMass w H κ j (absorb (tt i)).dirs
        (absorb (tt i)).kernel = cost (tt i) := by
      let : Fact (0 < stagedScale j * stagedTorus w) :=
        ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
      exact (stagedOrdinaryMass_eq_ordinaryJetMass w H κ j (tt i).dirs
        ((tt i).coeff • (tt i).kernel)).trans
          (ordinaryJetMass_coeff_measure_eq_staged w j κ H hH₀.le (tt i))
    refine (stagedOrdinaryCumulantCoords_outgoing_le_of_retainedMass w z d j tt H κ).trans ?_
    have hb := hBound i z d j L hL N hz hd hR κ hκ hκ₀' H hH (fun i => absorb (tt i)) hAnch
    exact hb.trans_eq (congrArg (A₀ * ·) (Finset.prod_congr rfl fun i _ => hCost i))
  rw [hTerms, map_sum]
  let N := stagedOrdinaryNuExt w H κ (j+1)
  have h0 : N 0 ≤ 0 := stagedOrdinaryNuExt_le w H κ (j+1) [] (by simp [stagedOrdinaryListValue])
  refine (Finset.le_sum_of_subadditive N h0 (stagedOrdinaryNuExt_add_le w H κ (j+1)) _ _).trans ?_
  refine (Finset.sum_le_sum fun t _ => hTerm t).trans_eq ?_
  rw [← Finset.mul_sum]
  apply congrArg (A₀ * ·)
  refine (Fintype.prod_sum (fun (_ : Fin (r+1)) (a : Fin l.length) => cost l[a])).symm.trans ?_
  rw [Finset.prod_congr rfl fun _ _ => (list_map_sum_eq_fin l cost).symm, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
