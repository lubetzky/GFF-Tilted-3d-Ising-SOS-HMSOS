-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryValenceSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargeConservation
import Mathlib.Tactic

/-! # Charge balance before the inherited unary exterior sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem packedUnaryCharge_balanced_iff {m n : ℕ}
    (β : Fin (m + m) → Fin 4) (α : Fin n → Fin 4)
    (hb : ∀ i : Fin m, (β (Fin.castAdd m i)).val % 2 = 0)
    (hw : ∀ i : Fin m, (β (Fin.natAdd m i)).val % 2 = 1) :
    InfraredBalancedLabels (Fin.append β α) ↔ InfraredBalancedLabels α := by
  rw [← sum_chargeSign_eq_zero_iff, ← sum_chargeSign_eq_zero_iff]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have hβ : (∑ i, chargeSign (β i)) = 0 := by
    rw [Fin.sum_univ_add]
    have hblack (i : Fin m) : chargeSign (β (Fin.castAdd m i)) = 1 := by
      unfold chargeSign
      simp [hb i]
    have hwhite (i : Fin m) : chargeSign (β (Fin.natAdd m i)) = -1 := by
      unfold chargeSign
      have h0 : (β (Fin.natAdd m i)).val % 2 ≠ 0 := by rw [hw i]; decide
      rw [ite_eq_right h0, ite_eq_left (hw i)]
      rfl
    simp only [hblack, hwhite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hβ, zero_add]

/-- An unbalanced retained packet already forces the complete incoming
charge word to be unbalanced, since the two directed fast blocks have
equal length. Each full signed coefficient of that word vanishes
before the contraction is summed over fast charges or chart sites. -/
theorem printedPreparedUnaryPointFibre_eq_zero_of_unbalanced {j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1) (τ : ShellTree j)
    (hc : PrintedPreparedSampledChildFullCoefficient D a j s w z (.inr τ))
    (m d : ℕ) (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1)))
    (hq : ¬ InfraredBalancedLabels q.color) :
    printedPreparedUnaryPointFibre D a s w z h τ m d q = 0 := by
  classical
  let N := 2 * (d + 1)
  let k := m + d
  let M := 2 * (k + 1)
  let e : Fin (m + m + N) ≃ Fin M := finCongr (by dsimp only [N, k, M]; omega)
  let α (β : Fin (m + m) → Fin 4) : Fin M → Fin 4 := Fin.append β q.color ∘ e.symm
  let black (i : Fin m) := e (Fin.castAdd N (Fin.castAdd m i))
  let white (i : Fin m) := e (Fin.castAdd N (Fin.natAdd m i))
  let retained (i : Fin N) := e (Fin.natAdd (m + m) i)
  let K := printedPreparedSampledChildKernel D a j s w z (.inr τ)
  unfold printedPreparedUnaryPointFibre
  apply Finset.sum_eq_zero
  intro β _
  split_ifs with hb
  · have he (i : Fin (m + m + N)) : α β (e i) = Fin.append β q.color i :=
      congrArg (Fin.append β q.color) (e.symm_apply_apply i)
    have hblack (i : Fin m) : (α β (black i)).val % 2 = 0 := by
      change (α β (e (Fin.castAdd N (Fin.castAdd m i)))).val % 2 = 0
      rw [he, Fin.append_left β q.color]
      exact hb.1 i
    have hwhite (i : Fin m) : (α β (white i)).val % 2 = 1 := by
      change (α β (e (Fin.castAdd N (Fin.natAdd m i)))).val % 2 = 1
      rw [he, Fin.append_left β q.color]
      exact hb.2 i
    have hα : ¬ InfraredBalancedLabels (α β) := by
      intro hB
      apply hq
      apply (packedUnaryCharge_balanced_iff β q.color hb.1 hb.2).mp
      apply (sum_chargeSign_eq_zero_iff _).mp
      have hsum := (sum_chargeSign_eq_zero_iff _).mpr hB
      calc
        _ = ∑ i : Fin (m + m + N), chargeSign (α β (e i)) := by
          exact Finset.sum_congr rfl (fun i _ => congrArg chargeSign (he i).symm)
        _ = ∑ i : Fin M, chargeSign (α β i) := e.sum_comp (fun i => chargeSign (α β i))
        _ = 0 := hsum
    have hv (x : Fin M → Position) :
        K.value M (fun i => (α β i, JetMultiIndex.zero)) x = 0 :=
      K.support _ _ (fun hc => hα hc.2.2) _
    have H := printedPreparedSampledUnary_fixedCharge_tsum_of_fullCoefficient
      D a s hZ hD w z h hz τ hc (α β) black white retained hblack hwhite hjl q
    change (∑' x : Fin M → Position,
      printedPreparedUnarySampledPositionTest D h (α β) black white retained q x *
        K.value M (fun i => (α β i, JetMultiIndex.zero)) x) = _ at H
    simp only [hv, mul_zero, tsum_zero] at H
    exact H.symm
  · rfl

/-- The original printed fast unary placement series vanishes on every
unbalanced packet at or below the integrated positive shell. -/
theorem printedPreparedInheritedUnary_fast_eq_zero_of_unbalanced {j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1) (τ : ShellTree j)
    (hc : PrintedPreparedSampledChildFullCoefficient D a j (s ∘ Fin.castSucc)
      (s (Fin.last (j + 1))).1 (s (Fin.last (j + 1))).2 (.inr τ))
    (d : ℕ) (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1)))
    (hq : ¬ InfraredBalancedLabels q.color) :
    (∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions j,
      torusPairing (preparedParentChargeProbe q γ)
        ((preparedInheritedUnaryFastWords a s τ p).symbol d γ)) = 0 := by
  rw [← printedPreparedUnaryPointFibre_eq_fastWords_onProbe D a s hZ hD hz τ d hjl q]
  apply Finset.sum_eq_zero
  intro m _
  rw [printedPreparedUnaryPointFibre_eq_zero_of_unbalanced D a (s ∘ Fin.castSucc)
    (fun i => hZ i.castSucc) (fun i => hD i.castSucc) _ _ _ hz τ hc m d hjl q hq, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
