-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingOnsitePeriodization
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatingChart
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteChart
import Mathlib.Tactic

/-! # Exterior projection of the onsite quadratic input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The ordered shifted-grid encoding of a physical onsite pair agrees
after exterior projection with the periodized planar quadratic jet
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_alternatingOnsiteJetChart_eq_periodized
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (p : Fin 2 → ℝ × ℝ) (v : Fin 2) (m : JetMultiIndex) (c : ℂ) :
    let K := jetLocalQuadratic p v m c
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (χ (a i.succ)).compAddMonoidHom Γ.subtype
    ∀ (hphase : ∀ n a i γ, ‖phase n a i γ‖ = 1) (hK : K.FiniteAt κ ρ s),
    witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs (lastMode_onsiteJetChart Γ τ κ ρ s v m c) =
      K.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hK := by
  intro K χ phase hphase hK
  let Q := (ℤ × ℤ) ⧸ Γ
  let U := lastMode_onsiteJetChart Γ τ κ ρ s v m c
  let P := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs U
  let V := K.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hK
  have hP := witnessGridChartAlternating_decode Γ τ hτ κ ρ s hρ hs U
  have hV := (K.periodizedChart_norm_le Γ phase hphase κ ρ s hκ hρ hs hK).1
  have hsite : K.IsOnsite := JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
  apply lp.ext
  funext i
  obtain ⟨n, a, x⟩ := i
  let G (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q) :=
    ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j)
  have hG : G a x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact norm_ne_zero_iff.mp (by rw [finiteVolumeBBFLegGauge_norm Γ τ hτ]; exact one_ne_zero)
  have hrow : G a x * finiteVolumeJetChartDecode Γ κ ρ s V n a x =
      if x = 0 then K.value (n + 2) a 0 else 0 := by
    change G a x * finiteVolumeJetChartDecode Γ κ ρ s
      (K.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hK) n a x = _
    rw [hV]
    exact lastMode_gaugedPeriodizedRow_eq_of_onsite hsite Γ τ (n + 1) a x
  have hp : G a x * finiteVolumeJetChartDecode Γ κ ρ s P n a x =
      if x = 0 then K.value (n + 2) a 0 else 0 := by
    change G a x * finiteVolumeJetChartDecode Γ κ ρ s
      (witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs U) n a x = _
    rw [hP]
    let F := finiteVolumeJetChartDecode Γ κ ρ s U n
    let Y (σ : Equiv.Perm (Fin (n + 2))) := finiteVolumeBBFReanchorPermutation σ x
    change G a x * (((n + 2).factorial : ℂ)⁻¹ * ∑ σ,
      (Equiv.Perm.sign σ : ℂ) * (G a x)⁻¹ * (G (a ∘ σ) (Y σ) * F (a ∘ σ) (Y σ))) = _
    rw [mul_left_comm, Finset.mul_sum]
    have hterm (σ : Equiv.Perm (Fin (n + 2))) :
        G a x * ((Equiv.Perm.sign σ : ℂ) * (G a x)⁻¹ *
          (G (a ∘ σ) (Y σ) * F (a ∘ σ) (Y σ))) =
        (Equiv.Perm.sign σ : ℂ) * (G (a ∘ σ) (Y σ) * F (a ∘ σ) (Y σ)) := by
      field_simp [hG]
    simp_rw [hterm]
    have hY (σ : Equiv.Perm (Fin (n + 2))) : Y σ = 0 ↔ x = 0 := by
      have hz : finiteVolumeBBFReanchorPermutation σ (0 : Fin (n + 1) → Q) = 0 := by
        funext i
        have h₀ : Fin.cons (α := fun _ => Q) 0 (0 : Fin (n + 1) → Q) = 0 := by
          funext j
          cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
        simp [finiteVolumeBBFReanchorPermutation, h₀]
      constructor
      · intro h
        exact (finiteVolumeBBFReanchorPermutation (X := Q) σ).injective (h.trans hz.symm)
      · intro h
        exact (congrArg (finiteVolumeBBFReanchorPermutation (X := Q) σ) h).trans hz
    by_cases hx : x = 0
    · rw [ite_eq_left hx]
      cases n with
      | succ n =>
        have hF (σ : Equiv.Perm (Fin (n + 1 + 2))) : F (a ∘ σ) (Y σ) = 0 := by
          dsimp only [F, U]
          rw [onsiteJetChart_decode_apply Γ τ κ ρ s hρ hs]
          exact ite_eq_right (fun h => Nat.succ_ne_zero n (congrArg Sigma.fst h))
        simp [hF, K, jetLocalQuadratic, JetKernel.onsite]
      | zero =>
        let b := jetQuadraticWord v m
        have hF (σ : Equiv.Perm (Fin 2)) :
            G (a ∘ σ) (Y σ) * F (a ∘ σ) (Y σ) =
              (if a ∘ σ = b then 2 * c else 0) := by
          have hy := (hY σ).mpr hx
          dsimp only [F, U]
          rw [onsiteJetChart_decode_apply Γ τ κ ρ s hρ hs, hy]
          by_cases hab : a ∘ σ = b
          · rw [ite_eq_left hab, ite_eq_left (show (⟨0, a ∘ σ, (0 : Fin 1 → Q)⟩ :
                FiniteVolumeJetIndex Γ) = onsiteJetIndex Γ v m from
                congrArg (fun z => (⟨0, z, 0⟩ : FiniteVolumeJetIndex Γ)) hab), hab]
            rw [show G b 0 = finiteVolumeBBFLegGauge Γ τ (jetWhiteLabel v) 0 by
              simp [G, b, jetQuadraticWord]]
            have hg : finiteVolumeBBFLegGauge Γ τ (jetWhiteLabel v) 0 ≠ 0 := by
              exact norm_ne_zero_iff.mp (by rw [finiteVolumeBBFLegGauge_norm Γ τ hτ]; exact one_ne_zero)
            field_simp
          · have hne : (⟨0, a ∘ σ, (0 : Fin 1 → Q)⟩ : FiniteVolumeJetIndex Γ) ≠
                onsiteJetIndex Γ v m := by
              intro h
              change (⟨0, a ∘ σ, 0⟩ : FiniteVolumeJetIndex Γ) = ⟨0, b, 0⟩ at h
              exact hab (congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq)
            rw [ite_eq_right hab, ite_eq_right hne, mul_zero]
        simp_rw [hF]
        have hdet : jetWordDelta b a = ∑ σ : Equiv.Perm (Fin 2),
            (Equiv.Perm.sign σ : ℂ) * (if a ∘ σ = b then 1 else 0) := by
          rw [jetWordDelta, Matrix.det_apply']
          apply Finset.sum_congr rfl
          intro σ _
          congr 1
          rw [Fin.prod_univ_two]
          by_cases hh : a ∘ σ = b
          · have h₀ : a (σ 0) = b 0 := congrFun hh 0
            have h₁ : a (σ 1) = b 1 := congrFun hh 1
            rw [ite_eq_left h₀, ite_eq_left h₁, ite_eq_left hh, mul_one]
          · have hne : a (σ 0) ≠ b 0 ∨ a (σ 1) ≠ b 1 := by
              by_contra! h
              apply hh
              funext i
              fin_cases i
              · exact h.1
              · exact h.2
            rcases hne with h | h <;> simp [hh, h]
        change (2 : ℂ)⁻¹ * (∑ σ : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign σ : ℂ) * (if a ∘ σ = b then 2 * c else 0)) = c * jetWordDelta b a
        rw [hdet, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro σ _
        split_ifs <;> ring
    · rw [ite_eq_right hx]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro σ _
      have hy : Y σ ≠ 0 := fun h => hx ((hY σ).mp h)
      dsimp only [F, U]
      rw [onsiteJetChart_decode_apply Γ τ κ ρ s hρ hs, ite_eq_right (fun h => by
        have hn : n = 0 := congrArg Sigma.fst h
        subst n
        exact hy (congrArg Prod.snd (Sigma.mk.inj_iff.mp h).2.eq)), mul_zero, mul_zero]
  have hdecode := mul_left_cancel₀ hG (hp.trans hrow.symm)
  change P ⟨n, a, x⟩ = V ⟨n, a, x⟩
  change P ⟨n, a, x⟩ / _ = V ⟨n, a, x⟩ / _ at hdecode
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr
    (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs ⟨n, a, x⟩).ne')).mp hdecode

end TiltedIsing.Impl.Transfer
