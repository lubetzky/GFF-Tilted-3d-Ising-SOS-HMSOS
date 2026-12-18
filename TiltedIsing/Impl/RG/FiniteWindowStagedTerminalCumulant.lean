-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalHistory
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootHistory
import TiltedIsing.Impl.RG.FiniteWindowStagedRootEngineering
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity

/-! # The signed terminal cumulant on the original field occurrences -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The fully contracted terminal cumulant is bounded by its assigned
histories with every derivative and field factor in the stopped units. -/
theorem stagedTerminalCumulant_enorm_le
    (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0) {r : ℕ} (hr : 0 < r)
    (tt : Fin (r+1) → StagedTerm w) (y : ∀ i, Pos (tt i).f 0) (H : ℝ)
    (hH : 16 * Real.sqrt (max 1 (169 / (4 * Real.pi))) ≤ H) :
    let j := jointStop w
    let R := stagedScale j
    let V :=
      nativeOrdinaryPlacedJetWord (packet7InitialRadius w.D) w.L (stagedTorus w) (stagedFieldUnit w)
        (fun i => (tt i).β) (fun i => (tt i).rdirs) (fun _ _ => none)
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim (packet7InitialRadius w.D) w.L))
    ‖scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (low w j))
      (fun i => V i (y i))))‖ₑ ≤ ENNReal.ofReal ((r-1).factorial *
        (H * Real.sqrt R)^(∑ i, (tt i).f) * R^(∑ i, ordinaryJetOrder (tt i).dirs)) := by
  classical
  intro j R V
  let f (i : Fin (r+1)) := (tt i).f
  let β (i : Fin (r+1)) := (tt i).β
  let κ (i : Fin (r+1)) (_ : Fin (f i)) : Option (Fin 0) := none
  let role := referenceUV_torusPlacedRole β κ
  let G := 169 / (4 * Real.pi)
  have hExpand := stagedEmptyPlacement_scalar_eq_historySum w (low w j) tt y
  dsimp only at hExpand
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · let q := firstTreeRoleCount role .fastBlack
    let t := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hb
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let b (l : Fin q) := slot (Fin.castAdd t (Fin.castAdd q l))
    let e (l : Fin q) := slot (Fin.castAdd t (Fin.natAdd q l))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let d (a : Σ i, Fin (tt i).f) := ((tt a.1).rdirs a.2).length
    let J (a : Σ i, Fin (tt i).f) := stagedJet w ((tt a.1).β a.2)
      ((tt a.1).rdirs a.2) (y a.1 (.inl a.2))
    let C := Matrix.of fun a z => stagedCovPair (low w j) (J (b a)) (J (e z))
    -- The role classification fixes which component of each jet survives.
    have hColB (l : Fin q) : (β (b l).1 (b l).2).2 = true := by
      have h := firstTreeBalancedRoleEnum_black role hb l
      simpa [role, κ, b, slot, σ, q, t, referenceUV_torusPlacedRole] using h
    have hColW (l : Fin q) : (β (e l).1 (e l).2).2 = false := by
      have h := firstTreeBalancedRoleEnum_white role hb l
      have he : (jetKernelOneStepInputEnum f) (e l) =
          σ (Fin.castAdd t (Fin.natAdd q l)) := by simp [e, slot]
      change role (σ (Fin.castAdd t (Fin.natAdd q l))) = .fastWhite at h
      rw [← he] at h
      change referenceUV_torusPlacedRole β κ _ = _ at h
      have hrole : referenceUV_torusPlacedRole β κ
          ((jetKernelOneStepInputEnum f) (e l)) =
          (if (β (e l).1 (e l).2).2 then .fastBlack else .fastWhite) := by
        have hInv : (jetKernelOneStepInputEnum f).symm
            ((jetKernelOneStepInputEnum f) (e l)) = e l := Equiv.symm_apply_apply _ _
        change (if (β ((jetKernelOneStepInputEnum f).symm
          ((jetKernelOneStepInputEnum f) (e l))).1 ((jetKernelOneStepInputEnum f).symm
          ((jetKernelOneStepInputEnum f) (e l))).2 ).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
        rw [hInv]
      rw [hrole] at h
      cases hc : (β (e l).1 (e l).2).2 <;> simp_all
    let C' : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun l m => ∑ a,
      stagedJet w ((β (b l).1 (b l).2).1, true) ((tt (b l).1).rdirs (b l).2)
        (y (b l).1 (.inl (b l).2)) (phiIdx a false) * low w j a *
      stagedJet w ((β (e m).1 (e m).2).1, false) ((tt (e m).1).rdirs (e m).2)
        (y (e m).1 (.inl (e m).2)) (phiIdx a true)
    have hCC : C = C' := by
      ext l m : 1
      simp only [C, C', J, stagedCovPair, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro a _
      have hβ : β (b l).1 (b l).2 = ((β (b l).1 (b l).2).1, true) := Prod.ext rfl (hColB l)
      have hγ : β (e m).1 (e m).2 = ((β (e m).1 (e m).2).1, false) := Prod.ext rfl (hColW m)
      rw [show (tt (b l).1).β (b l).2 = _ from hβ,
        show (tt (e m).1).β (e m).2 = _ from hγ]
      ring
    have hF : scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (low w j))
        (fun i => V i (y i)))) = ∑ h : Hist, nativePositionHistoryDensity A C h.1.val h.2.val := by
      rw [hCC]
      rw [dif_pos hb] at hExpand
      exact hExpand
    have ht : t = 0 := by
      let : IsEmpty {n // role n = .external} := ⟨by
        rintro ⟨n, hn⟩
        change (if (β ((jetKernelOneStepInputEnum f).symm n).1
            ((jetKernelOneStepInputEnum f).symm n).2).2
          then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = .external at hn
        split at hn <;> cases hn⟩
      exact Fintype.card_of_isEmpty
    have hsums (a : (Σ i, Fin (f i)) → ℕ) :
        (∑ l, a (b l)) + ∑ l, a (e l) = ∑ i, ∑ l, a ⟨i,l⟩ := by
      letI : IsEmpty (Fin t) := by rw [ht]; infer_instance
      have hEq := ((σ.trans (jetKernelOneStepInputEnum f).symm).sum_comp a)
      simpa only [Equiv.trans_apply, Fin.sum_univ_add, Finset.sum_of_isEmpty, add_zero,
        b, e, slot, Function.comp_apply] using hEq.trans (Fintype.sum_sigma _)
    have hq : q = (∑ i, f i) / 2 := by
      have h := hsums (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      have h' : q + q = ∑ i, f i := h
      omega
    have hdeg : ((∑ l, d (b l)) + ∑ l, d (e l)) = ∑ i, ordinaryJetOrder (tt i).dirs := by
      simpa only [d, StagedTerm.length_rdirs, ordinaryJetOrder] using hsums d
    have hCapacity (k : Fin (r+1)) :
        Nat.card {l : Fin q ⊕ Fin q // Sum.elim A.blackVertex A.whiteVertex l = k} = f k := by
      simpa only [κ, referenceUV_placedSlots, Option.isSome_none, Finset.filter_false,
        Bool.false_eq_true, Finset.card_empty, Nat.sub_zero, A, σ, role, f, q] using
        referenceUV_torusPlaced_capacity β κ hb k
    have hCount := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
    rw [funext hCapacity] at hCount
    rw [hF]
    let price := ENNReal.ofReal ((G*R)^q * (2*R)^((∑ l, d (b l)) + ∑ l, d (e l)))
    calc
      _ ≤ ∑ h : Hist, ‖nativePositionHistoryDensity A C h.1.val h.2.val‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ _ : Hist, price := Finset.sum_le_sum fun h _ => stagedTerminalHistory_enorm_le w hSize tt A h b e y
      _ ≤ (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) *
          ENNReal.ofReal ((G*R)^((∑ i, f i)/2) * (2*R)^(∑ i, ordinaryJetOrder (tt i).dirs)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
        unfold price
        rw [hdeg, hq]
        exact mul_le_mul' (by exact_mod_cast hCount) le_rfl
      _ ≤ _ := by
        let ord (i : Fin (r+1)) := ordinaryJetOrder (tt i).dirs
        have hOrd (i : Fin (r+1)) : ord i ≤ 2 * f i := by
          have hi := Finset.sum_le_sum (s := Finset.univ) (fun l _ => (tt i).dirs_len l)
          simpa [ord, ordinaryJetOrder, f, Nat.mul_comm] using hi
        have h := stagedFullCumulant_engineering_le (p := 0) hr (Nat.zero_le r)
          f ord (fun i => (tt i).two_le) (fun i => (tt i).even_f) hOrd
          (B := 1) zero_le_one (show 0 ≤ G by unfold G; positivity)
          (le_max_left 1 G) (le_max_right 1 G) (show 0 < R from stagedScale_pos j) hH
        dsimp only at h
        simpa only [ord, f, pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.mul_zero, div_one] using h
  · rw [dif_neg hb] at hExpand
    change ‖scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (low w j))
        (fun i => V i (y i))))‖ₑ ≤ _
    rw [show scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (low w j))
        (fun i => V i (y i)))) = 0 from hExpand, enorm_zero]
    exact bot_le

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
