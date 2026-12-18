-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionCountedSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import Mathlib.Tactic

/-! # Signed assembly on the relative source and field carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51

/-- Sum the actual ordered field on a fixed relative word carrier.
The complete correction is the sum of its carried, unary, and
branching roots. A nonnegative mass on that product carrier controls
the joint field and source offsets after signed assembly. -/
theorem orderedField_relativeMass_le_of_summableRoots
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) {n m : ℕ} (pin : Fin n) (typ : Fin m → Fin 3)
    (κ : ℝ) {s : ℝ} (hs : 0 < s) :
    let Z := CorrectionRetainedWord pin m
    let word (z : Z) := List.ofFn (fun j => (selectedPatchFourierCoord (z.2 j), typ j))
    let mass (u : Z × OrderedFieldRoot) :=
      correctionRetainedWordWeight κ s u.1 *
        ‖orderedFieldRoot g U (word u.1) u.2 n
          (Prod.fst ∘ u.1.1.val) (Prod.snd ∘ u.1.1.val)‖
    Summable mass →
    Summable (correctionRelativeSourceMass (orderedField g U) pin typ κ s) ∧
      (∑' z, correctionRelativeSourceMass (orderedField g U) pin typ κ s z) ≤ ∑' u, mass u := by
  intro Z word mass hMass
  let R (z : Z) (i : OrderedFieldRoot) :=
    orderedFieldRoot g U (word z) i n (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
  let W (z : Z) := correctionRetainedWordWeight κ s z
  let row := correctionRelativeSourceMass (orderedField g U) pin typ κ s
  have hW (z) : 0 < W z := by unfold W correctionRetainedWordWeight; positivity
  have hM := (summable_prod_of_nonneg
    (fun v : Z × OrderedFieldRoot => mul_nonneg (hW v.1).le (norm_nonneg (R v.1 v.2)))).mp hMass
  have hrow (z) : row z ≤ ∑' i, mass (z,i) := by
    have hR : Summable fun i => ‖R z i‖ := (summable_mul_left_iff (hW z).ne').mp (hM.1 z)
    have he := orderedField_eq_tsum_roots_of_summable g U (word z) n
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) hR
    change W z * ‖orderedField g U (word z) n (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖ ≤
      ∑' i, W z * ‖R z i‖
    rw [he, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hR) (hW z).le
  have hS : Summable row := hM.2.of_nonneg_of_le
    (fun z => mul_nonneg (hW z).le (norm_nonneg _)) hrow
  exact ⟨hS, (hS.tsum_le_tsum hrow hM.2).trans_eq hMass.tsum_prod.symm⟩

/-- With one incoming polynomial there is one source allocation.
Its ordered subsequence is the full word, and its source factorial
cancels without imposing distinct source coordinates. -/
theorem correctionAllocate_one (U : SourceWord → Raw) (e : SourceWord) (R : (Fin 1 → Raw) → ℂ) :
    allocate e U R = R (fun _ => U e) := by
  have hsub (i : Fin 1) : subword e (fun _ => (0 : Fin 1)) i = e := by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [subword, hi, List.ofFn_eq_map, List.filterMap_map]
    change (List.finRange e.length).filterMap
      (fun i => if True then some (e.get i) else none) = e
    simp only [ite_true, List.filterMap_eq_map']
    exact (List.ofFn_eq_map (f := e.get)).symm.trans (List.ofFn_get e)
  unfold allocate
  rw [Fintype.sum_unique]
  simp only [show (default : Fin e.length → Fin 1) = fun _ => 0 from Subsingleton.elim _ _, hsub,
    Fin.prod_univ_one, ← mul_assoc]
  have hF : (e.length.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero e.length
  rw [inv_mul_cancel₀ hF, one_mul]

end TiltedIsing.Impl.RG.Packet3

