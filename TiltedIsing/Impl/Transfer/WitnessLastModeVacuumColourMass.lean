-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumLiftedMass
import Mathlib.Tactic

/-! # Recovering the bulk input norms from vacuum degree and colour sums -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- All complete colour words partition the product of pinned bulk
input masses. A balance restriction can therefore be dropped in an
absolute estimate without a colour multiplicity (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_sum_vacuumColourMass
    {p : Fin 2 → ℝ × ℝ} {v : ℕ} (bulk : Fin v → JetKernel p)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hbulk : ∀ i, (bulk i).FiniteAt κ ρ s)
    (degree : Fin v → ℕ) :
    let M (i : Fin v) (col : Fin (degree i + 2) → Bool) :=
      (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
        ((bulk i).maskedDegreeNorm κ s (degree i) (jetKernelOneStepWordColorMask col)).toReal
    (∑ col : (i : Fin v) → Fin (degree i + 2) → Bool, ∏ i, M i (col i)) =
      ∏ i, (bulk i).oneStepInputDegreeMass κ ρ s (degree i + 2) := by
  intro M
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp only [M, ← Finset.mul_sum, (hbulk i).sum_wordColorMask_toReal hρ hs,
    JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul,
    Nat.cast_add, Nat.cast_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The finite degree range of the actual grid is dominated by the
complete dimensionless kernel norms, vertex by vertex. -/
theorem witnessLastMode_sum_vacuumDegreeMass_le
    {p : Fin 2 → ℝ × ℝ} {v d : ℕ} (bulk : Fin v → JetKernel p)
    (κ ρ s : ℝ) (hbulk : ∀ i, (bulk i).FiniteAt κ ρ s) :
    (∑ f : Fin v → Fin d, ∏ i, (bulk i).oneStepInputDegreeMass κ ρ s ((f i).val + 2)) ≤
      ∏ i, ((bulk i).normAt κ ρ s).toReal := by
  let A (i : Fin v) (j : Fin d) := (bulk i).oneStepInputDegreeMass κ ρ s (j.val + 2)
  change (∑ f : (i : Fin v) → Fin d, ∏ i, A i (f i)) ≤ _
  rw [← Fintype.prod_sum A]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ =>
    (bulk i).oneStepInputDegreeMass_nonneg κ ρ s _) (fun i _ => ?_)
  let e : Fin d ↪ ℕ := ⟨fun j => j.val + 2, fun j k h => Fin.ext (Nat.add_right_cancel h)⟩
  let M := (bulk i).oneStepInputDegreeMass κ ρ s
  change (∑ j : Fin d, M (e j)) ≤ _
  rw [← Finset.sum_map Finset.univ e M,
    ← (hbulk i).tsum_oneStepInputDegreeMass]
  exact (hbulk i).oneStepInputDegreeMass_summable.sum_le_tsum _
    (fun n _ => (bulk i).oneStepInputDegreeMass_nonneg κ ρ s n)

end TiltedIsing.Impl.Transfer
