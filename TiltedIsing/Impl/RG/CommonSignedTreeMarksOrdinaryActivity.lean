-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksOrderedSupport

/-! # Anchored activity of the unmarked input -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical ENNReal NNReal BigOperators

/-- The zero-jet Fermi lift of the unmarked endpoint has the same
physical anchored budget, spending two choices per original field.
The same anchor controls all field degrees. -/
theorem orderedOrdinaryMass_le_anchoredNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → ℂ) (a c : Pos) (p : Fin 2 → ℝ × ℝ)
    (root : FieldOccurrence) :
    (∑' (n : ℕ) (l : Fin n → Fin 4) (x : Fin n → Packet3.Pt),
      let S := Finset.univ.image (initialEndpoint_originalTuple l (fun i => -x i))
      if root ∈ S then
        ENNReal.ofReal (‖initialEndpoint_orderedSupport w (initialEndpoint_originalTuple l (fun i => -x i)) *
          infraredFermiPhase p l x‖ *
          ((c.val / 2)^n / (n.factorial : ℝ)) * Real.exp (a.val * anchoredTreeLength S))
      else 0) ≤ anchoredKernelNorm w a c := by
  let B (S : Finset FieldOccurrence) :=
    if root ∈ S then ENNReal.ofReal (‖w S‖ * Real.exp (a.val * anchoredTreeLength S)) else 0
  calc
    _ ≤ ∑' (n : ℕ) (S : Finset FieldOccurrence),
        if S.card = n then ENNReal.ofReal (c.val ^ n) * B S else 0 := by
      refine ENNReal.tsum_le_tsum fun n => le_trans ?_ (orderedSupport_tsum_le n c B)
      refine ENNReal.tsum_le_tsum fun l => ENNReal.tsum_le_tsum fun x => ?_
      let v := initialEndpoint_originalTuple l (fun i => -x i)
      let S := Finset.univ.image v
      simp only [norm_mul, infraredFermiPhase_norm, mul_one]
      change (if root ∈ S then ENNReal.ofReal (‖initialEndpoint_orderedSupport w v‖ *
        ((c.val / 2)^n / (n.factorial : ℝ)) * Real.exp (a.val * anchoredTreeLength S)) else 0) ≤
        (if Function.Injective v then ENNReal.ofReal ((c.val / 2)^n / (n.factorial : ℝ)) *
          B S else 0)
      by_cases h : Function.Injective v
      · have hn : ‖initialEndpoint_orderedSupport w v‖ = ‖w S‖ := by
          obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign v h
          have hsign : ‖initialEndpoint_orderingSign v‖ = 1 := by
            rw [hσ]
            rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
          simp only [initialEndpoint_orderedSupport, norm_mul, hsign, one_mul, S]
          congr 2
          ext x
          simp only [Finset.mem_image]
        rw [if_pos h, hn]
        by_cases hr : root ∈ S
        · simp only [B, hr, if_true]
          rw [← ENNReal.ofReal_mul (by positivity [c.property])]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        · simp [B, hr]
      · rw [initialEndpoint_orderedSupport_repeated w v h]
        simp [h]
    _ ≤ anchoredKernelNorm w a c := by
      rw [ENNReal.tsum_comm]
      unfold anchoredKernelNorm
      refine le_trans ?_ (le_iSup _ root)
      refine ENNReal.tsum_le_tsum fun S => ?_
      rw [tsum_eq_single S.card (fun n hn => by simp [Ne.symm hn])]
      by_cases hr : root ∈ S
      · simp only [eq_self, B, hr, if_true]
        rw [← ENNReal.ofReal_mul (by positivity [c.property])]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      · simp [B, hr]

end TiltedIsing.Impl.RG.P188
