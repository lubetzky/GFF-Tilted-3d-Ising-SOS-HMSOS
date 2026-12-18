-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PreparedUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve

import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCovarianceSeed
import Mathlib.Tactic

/-! # The ordinary sibling activities at a positive marked birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The wide trim pays the irrelevant children. The three prescribed
local addresses cost a single additional multiple of the history
activity, using the signed displacement budget for sine branches. -/
theorem KernelChart.item4_preparedMass_of_trim (D : KernelChart) (κ b M : ℝ)
    (hb : 1 ≤ b) (hM : 1 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) (ε m : ℝ),
      0 ≤ ε → ε ≤ 1 → 0 ≤ m →
      ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
      let s := infraredScale D.shell (j + 1)
      (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal m →
      (∑' i, wickJoinedNormAt ((D.item4UnaryInput H R).term i) κ b s) ≤ ENNReal.ofReal (m + L * ε) ∧
      (D.loc = .taylor →
        (∑' i, wickJoinedNormAt ((D.taylorMarkInput H R).term i) κ b s) ≤ ENNReal.ofReal (m + L * ε)) ∧
      (∀ radius : ℝ, 0 ≤ radius → radius ≤ M * s →
        (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ d : sineAddressComponents a,
          D.sineInputActivity H R a d κ b s radius) ≤ ENNReal.ofReal (m + L * ε)) := by
  obtain ⟨B, hB, hLocal⟩ := D.item4_unaryLocalEnvelope κ b hb
  let S := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  let L := max (3 * B) S
  have hL : 0 < L := (mul_pos (by norm_num) hB).trans_le (le_max_left _ _)
  refine ⟨L, hL, ?_⟩
  intro j H R ε m hε he₁ hm hh hz s hR
  let U := D.item4UnaryInput H R
  let F (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) := wickJoinedNormAt (U.term i) κ b s
  have h0 := hLocal j H ε hε he₁ hh hz (.inl ())
  have h1 := hLocal j H ε hε he₁ hh hz (.inr (.inl ()))
  have h2 := hLocal j H ε hε he₁ hh hz (.inr (.inr (.inl ())))
  have hFull : (∑' i, F i) ≤ ENNReal.ofReal (m + L * ε) := by
    simp only [ENNReal.summable.tsum_sum ENNReal.summable, tsum_fintype (f := fun i : Unit => _),
      Fintype.sum_unique]
    have hBound : F (.inl ()) + (F (.inr (.inl ())) +
        (F (.inr (.inr (.inl ()))) + ∑' i : R.Ix, F (.inr (.inr (.inr i))))) ≤
          ENNReal.ofReal (B * ε) + (ENNReal.ofReal (B * ε) +
            (ENNReal.ofReal (B * ε) + ENNReal.ofReal m)) :=
      add_le_add h0 (add_le_add h1 (add_le_add h2 hR))
    refine hBound.trans ?_
    have hBε : 0 ≤ B * ε := mul_nonneg hB.le hε
    rw [← ENNReal.ofReal_add hBε hm,
      ← ENNReal.ofReal_add hBε (add_nonneg hBε hm),
      ← ENNReal.ofReal_add hBε (add_nonneg hBε (add_nonneg hBε hm))]
    exact ENNReal.ofReal_le_ofReal (by
      have h := mul_le_mul_of_nonneg_right (le_max_left (3 * B) S) hε
      linarith)
  refine ⟨hFull, ?_, ?_⟩
  · intro hD
    have hEq : U = D.taylorMarkInput H R := by
      simp only [U, KernelChart.item4UnaryInput, KernelChart.taylorMarkInput, hD,
        show Loc.taylor ≠ Loc.sine from fun h => Loc.noConfusion h, ite_false]
    change (∑' i : U.Ix, wickJoinedNormAt (U.term i) κ b s) ≤ _ at hFull
    rw [hEq] at hFull
    exact hFull
  · intro radius hr hrad
    have hfin (i : R.Ix) : wickJoinedNormAt (R.term i) κ b s < ⊤ :=
      (ENNReal.le_tsum i).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
    have hMass w : ‖(H (Fin.last (j + 1))).1.1 w‖ ≤ ε :=
      (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hh)
    have hSlope w d : ‖(H (Fin.last (j + 1))).1.2.1 w d‖ ≤ ε :=
      (norm_le_pi_norm _ d).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le _).trans ((norm_snd_le _).trans hh)))
    have hQ : ‖(H (Fin.last (j + 1))).1.2.2‖ ≤ ε :=
      (norm_snd_le _).trans ((norm_snd_le _).trans hh)
    have hLocal := sineLocalCost_le D b hb (H (Fin.last (j + 1))).1 (KernelChart.z H) ε
      he₁ hMass hSlope hQ hz
    have hEst : M * D.oldUnitWeightedLocalCost b (H (Fin.last (j + 1))).1 (KernelChart.z H) ≤ L * ε :=
      (mul_le_mul_of_nonneg_left hLocal (zero_le_one.trans hM)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
    refine (D.sineInputActivity_sum_le_of_joined H R κ b radius M
      (zero_lt_one.trans_le hb) hr hM hrad hfin).trans ?_
    exact (add_le_add hR (ENNReal.ofReal_le_ofReal hEst)).trans_eq
      (ENNReal.ofReal_add hm (mul_nonneg hL.le hε)).symm

end TiltedIsing.Impl.RG.Packet3
