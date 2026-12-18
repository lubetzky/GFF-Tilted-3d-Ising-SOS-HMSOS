-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSupportChart
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFlavorCounting
import Mathlib.Tactic

/-! # Absolute ordered receiving queries of one original plane window row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge
open scoped ENNReal

/-- A fixed exterior window row with its original signed coefficient
has at most two flavour choices per leg and at most one factorial of
ordered queries. A nonzero query at a fixed raw pin forces that pin
into the original support. The estimate can be applied separately to
every primitive tuple, tree and compatible contraction. -/
theorem uvPlaneOuterWindowRow_pinnedQueryMass_le
    [LinearOrder FieldOccurrence] {n d : ℕ} (j : Fin n)
    (sites : ℕ ≃ HexCoord) (U : Finset (Fin (2*d))) (pin : Pt)
    (p : Fin 2 → ℝ × ℝ) (amplitude : ℂ) (weight : Finset FieldOccurrence → ℝ≥0∞) :
    let support := U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d)
    let row (α : Fin n → Fin 4) (x : Fin n → Pt) :=
      let v := initialEndpoint_originalTuple α (fun i => -x i)
      if x j = pin ∧ Finset.univ.image v = support then
        (initialEndpoint_orderingSign v * infraredFermiPhase p α x) *
          (amplitude * initialEndpoint_orderingSign
            (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U))
      else 0
    (∑' α, ∑' x, weight support * ‖row α x‖ₑ) ≤
      (2 : ℝ≥0∞)^n * (n.factorial : ℝ≥0∞) *
        (if support.card = n ∧ ∃ a : Fin 4, (a,-pin) ∈ support then
          weight support * ‖amplitude‖ₑ else 0) := by
  intro support row
  let A := weight support * ‖amplitude‖ₑ
  let B (S : Finset FieldOccurrence) :=
    if S = support ∧ (∃ a : Fin 4, (a,-pin) ∈ S) then A else 0
  let mass (v : Fin n → FieldOccurrence) := if Function.Injective v then B (Finset.univ.image v) else 0
  have hrow (α : Fin n → Fin 4) (x : Fin n → Pt) :
      weight support * ‖row α x‖ₑ ≤ mass (initialEndpoint_originalTuple α (fun i => -x i)) := by
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    change weight support *
      ‖(if x j = pin ∧ Finset.univ.image v = support then
        (initialEndpoint_orderingSign v * infraredFermiPhase p α x) *
          (amplitude * initialEndpoint_orderingSign
            (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U)) else 0)‖ₑ ≤ mass v
    by_cases h : x j = pin ∧ Finset.univ.image v = support
    · have hp : ∃ a : Fin 4, (a,-pin) ∈ Finset.univ.image v :=
        ⟨(v j).1, Finset.mem_image.mpr ⟨j,Finset.mem_univ _, Prod.ext rfl (congrArg Neg.neg h.1)⟩⟩
      have hB : B (Finset.univ.image v) = A := ite_eq_left ⟨h.2,hp⟩
      rw [ite_eq_left h]
      simp only [enorm_mul, mass, hB]
      have hphase : ‖infraredFermiPhase p α x‖ₑ = 1 := by
        rw [← ofReal_norm, infraredFermiPhase_norm, ENNReal.ofReal_one]
      rw [hphase, mul_one]
      have hnorm {m : ℕ} (w : Fin m → FieldOccurrence) :
          ‖initialEndpoint_orderingSign w‖ₑ ≤ 1 := by
        have h := initialEndpoint_orderedSupport_norm (fun _ : Finset FieldOccurrence => (1 : ℂ)) w
        simp only [initialEndpoint_orderedSupport, mul_one, norm_one] at h
        rw [← ofReal_norm, h]
        split <;> simp
      by_cases hv : Function.Injective v
      · rw [ite_eq_left hv]
        calc
          _ = (‖initialEndpoint_orderingSign v‖ₑ *
              ‖initialEndpoint_orderingSign (initialEndpoint_windowTuple
                (uvPlaneSupportSites sites) d U)‖ₑ) * A := by dsimp only [A]; ac_rfl
          _ ≤ _ := (mul_le_mul' (mul_le_mul' (hnorm _) (hnorm _)) le_rfl).trans_eq (by simp)
      · have hz : initialEndpoint_orderingSign v = 0 := by
          simpa only [initialEndpoint_orderedSupport, mul_one] using
            initialEndpoint_orderedSupport_repeated (fun _ : Finset FieldOccurrence => (1 : ℂ)) v hv
        simp only [hz, enorm_zero, zero_mul, mul_zero, zero_le]
    · simp only [ite_eq_right h, enorm_zero, mul_zero, zero_le]
  calc
    _ ≤ ∑' α : Fin n → Fin 4, ∑' x : Fin n → Pt,
        mass (initialEndpoint_originalTuple α (fun i => -x i)) :=
      ENNReal.tsum_le_tsum fun α => ENNReal.tsum_le_tsum (hrow α)
    _ = ∑' α : Fin n → Fin 4, ∑' x : Fin n → Pt, mass (initialEndpoint_originalTuple α x) := by
      apply tsum_congr
      intro α
      exact (Equiv.neg (Fin n → Pt)).tsum_eq (fun x => mass (initialEndpoint_originalTuple α x))
    _ ≤ (2 : ℝ≥0∞)^n * ∑' v, mass v := initialEndpoint_flavor_tsum_le n mass
    _ = _ := by
      have hmass : (∑' v, mass v) =
          (n.factorial : ℝ≥0∞) * ∑' S : Finset FieldOccurrence, if S.card = n then B S else 0 := by
        convert initialEndpoint_injectiveTuple_tsum (X := FieldOccurrence) n B using 1
        apply tsum_congr
        intro v
        by_cases hv : Function.Injective v
        · simp only [mass, hv, ite_true]
          congr 1
          ext z
          simp
        · simp only [mass, hv, ite_false]
      rw [hmass, ← mul_assoc]
      congr 1
      rw [tsum_eq_single support]
      · by_cases hcard : support.card = n <;>
          by_cases hp : ∃ a : Fin 4, (a,-pin) ∈ support <;> simp [B, A, hcard, hp]
      · intro S hS
        simp [B, hS]

end TiltedIsing.Impl.RG.Packet3
