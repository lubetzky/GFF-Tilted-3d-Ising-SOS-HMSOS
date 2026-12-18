-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCycleReindex
public import TiltedIsing.Impl.RG.ReferenceLatticeCycles
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! # Ordered carrier cycle traces -/

public section

open Classical
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem cycleOffsets_getElem (a : ℤ × ℤ) (t : List (ℤ × ℤ)) (i : ℕ)
    (hi : i < t.length) :
    (referenceDensityCycleOffsets a t)[i]'(by simpa using hi) = a + (t.take i).sum := by
  induction t generalizing a i with
  | nil => simp at hi
  | cons b t ih =>
    cases i with
    | zero => simp [referenceDensityCycleOffsets]
    | succ i =>
      simpa [referenceDensityCycleOffsets, List.take_succ_cons, add_assoc] using
        ih (a + b) i (by simpa using hi)

/-- The exact trace for a cyclic ordering equals the loop sum with
successive negative transfer offsets. The closing condition is the
vanishing of the sum of the transfer list. -/
theorem referenceLatticeCycleOrderWeight_eq_orderedTrace
    {A : Type*} [Fintype A] [DecidableEq A]
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (t : List A) (ht : t.Nodup) (hall : ∀ i : A, i ∈ t) (a : A)
    (p : A → ℤ × ℤ) (hclose : (t.map p).sum = 0) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N))
    let G := fun i => (referenceLatticeDatum χ B hB N).volume * (referenceLatticeDatum χ B hB N).multiplier
      (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).1 (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).2
    (∑ b : A → Fin d, ∏ i, referenceLatticeCarrierDensityMatrix (referenceLatticeDatum χ B hB N) ω (p i)
        (b i) (b (t.formPerm i)) * G (b i)) =
      (((referenceLatticeDatum χ B hB N).volume)⁻¹) ^ Fintype.card A *
      ∑' k : ℤ × ℤ, ((referenceDensityCycleOffsets 0 (t.map fun i => -p i)).map
        (fun v => referenceLatticeRawPropagatorMultiplier χ B N ω (k + v))).prod := by
  intro d G
  let e := List.Nodup.getEquivOfForallMemList t ht hall
  let u := t.map (fun i => -p i)
  let o (i : A) := (u.take (e.symm i).val).sum
  have hσ : ∀ i j, t.formPerm.SameCycle i j := fun i j =>
    ht.isCycleOn_formPerm.2 (hall i) (hall j)
  have hu : u.sum = 0 := by
    rw [show u = (t.map p).map Neg.neg by simp [u, Function.comp_def],
      ← List.sum_neg, hclose, neg_zero]
  have ho (i : A) : o i - o (t.formPerm i) = p i := by
    obtain ⟨j, rfl⟩ := e.surjective i
    let j' : Fin t.length := ⟨(j.val + 1) % t.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have hnext : t.formPerm (e j) = e j' := by
      change t.formPerm t[j.val] = t[j'.val]
      exact List.formPerm_apply_getElem t ht j.val j.isLt
    rw [hnext]
    simp only [o, Equiv.symm_apply_apply]
    have hjU : j.val < u.length := by simpa [u] using j.isLt
    have hstep : (u.take (j.val + 1)).sum = (u.take j.val).sum - p (e j) := by
      rw [List.take_succ_eq_append_getElem hjU, List.sum_append, List.sum_singleton]
      simp [u, e, sub_eq_add_neg]
    by_cases hj : j.val + 1 < t.length
    · change (u.take j.val).sum - (u.take ((j.val + 1) % t.length)).sum = _
      rw [Nat.mod_eq_of_lt hj, hstep]
      abel
    · have hj' : j.val + 1 = t.length := by omega
      have hu' : j.val + 1 = u.length := by simpa [u] using hj'
      change (u.take j.val).sum - (u.take ((j.val + 1) % t.length)).sum = _
      rw [hj', Nat.mod_self, List.take_zero, List.sum_nil, sub_zero]
      rw [hu', List.take_length, hu] at hstep
      exact (sub_eq_zero.mp hstep.symm)
  rw [referenceLatticeCarrierCycleOrderWeight_eq_retained (referenceLatticeDatum χ B hB N) ω t.formPerm p]
  change (referenceLatticeVolume B : ℂ)⁻¹ ^ Fintype.card A *
    (∑ b : A → ReferenceLatticeRetainedMode χ B hB N,
      if ∀ i, (b i).val - (b (t.formPerm i)).val = p i then
        ∏ i, referenceLatticePropagatorMultiplier χ B hB N ω (b i) else 0) = _
  rw [referenceLatticeCycleTrace_eq_singleLoop_of_offsets χ B hB N ω t.formPerm hσ p o ho a]
  congr 1
  apply tsum_congr
  intro k
  let v := (referenceDensityCycleOffsets 0 u).map
    (fun b => referenceLatticeRawPropagatorMultiplier χ B N ω (k + b))
  change (∏ i, _) = v.prod
  let e' : Fin v.length ≃ Fin t.length := finCongr (by simp [v, u])
  let E : Fin v.length ≃ A := e'.trans e
  rw [← List.ofFn_getElem (xs := v), List.prod_ofFn]
  apply Fintype.prod_equiv E.symm
  intro i
  obtain ⟨j, rfl⟩ := E.surjective i
  rw [Equiv.symm_apply_apply]
  have hj : j.val < u.length := by simpa [v] using j.isLt
  dsimp only [v]
  rw [List.getElem_map]
  have he : (e.symm (E j)).val = j.val := by
    change (e.symm (e (e' j))).val = j.val
    rw [Equiv.symm_apply_apply]
    rfl
  rw [cycleOffsets_getElem 0 u j.val hj, zero_add]
  simp only [o, he]

end TiltedIsing.Impl.RG
