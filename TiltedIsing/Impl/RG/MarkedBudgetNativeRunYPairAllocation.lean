-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedBulkTail
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumForest
import Mathlib.Tactic

/-! # The two-source allocator used by the rooted Y comparison -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The two labelled source occurrences have four owner assignments: both
labels can stay on either child, or they can be split in either order. The
two split placements retain their separate `1/2!` factors. -/
theorem allocate_pair_four_terms (e f : CoefficientRgEdge) (U : SourceWord → Raw)
    (row : (Fin 2 → Raw) → ℂ) :
    allocate [e, f] U row =
      row ![U [e, f], U []] +
        (1 / 2 : ℂ) * row ![U [e], U [f]] +
        (1 / 2 : ℂ) * row ![U [f], U [e]] +
        row ![U [], U [e, f]] := by
  classical
  let F (owner : Fin 2 → Fin 2) : ℂ :=
    (∏ i, (((subword [e, f] owner i).length.factorial : ℕ) : ℂ)) *
      row (fun i => U (subword [e, f] owner i))
  change (([e, f].length.factorial : ℂ)⁻¹ * ∑ owner : Fin 2 → Fin 2, F owner) = _
  have h00₀ : subword (t := 2) [e, f] ![0, 0] (0 : Fin 2) = [e, f] := by
    simp [subword, List.ofFn_succ]
  have h00₁ : subword (t := 2) [e, f] ![0, 0] (1 : Fin 2) = [] := by
    simp [subword, List.ofFn_succ]
  have h01₀ : subword (t := 2) [e, f] ![0, 1] (0 : Fin 2) = [e] := by
    simp [subword, List.ofFn_succ]
  have h01₁ : subword (t := 2) [e, f] ![0, 1] (1 : Fin 2) = [f] := by
    simp [subword, List.ofFn_succ]
  have h10₀ : subword (t := 2) [e, f] ![1, 0] (0 : Fin 2) = [f] := by
    simp [subword, List.ofFn_succ]
  have h10₁ : subword (t := 2) [e, f] ![1, 0] (1 : Fin 2) = [e] := by
    simp [subword, List.ofFn_succ]
  have h11₀ : subword (t := 2) [e, f] ![1, 1] (0 : Fin 2) = [] := by
    simp [subword, List.ofFn_succ]
  have h11₁ : subword (t := 2) [e, f] ![1, 1] (1 : Fin 2) = [e, f] := by
    simp [subword, List.ofFn_succ]
  have hsum : (∑ owner : Fin 2 → Fin 2, F owner) =
      F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp F, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, finTwoArrowEquiv]
    ring
  have hrow00 : (fun i => U (subword [e, f] ![0, 0] i)) = ![U [e, f], U []] := by
    funext i
    fin_cases i <;> simp [h00₀, h00₁]
  have hrow01 : (fun i => U (subword [e, f] ![0, 1] i)) = ![U [e], U [f]] := by
    funext i
    fin_cases i <;> simp [h01₀, h01₁]
  have hrow10 : (fun i => U (subword [e, f] ![1, 0] i)) = ![U [f], U [e]] := by
    funext i
    fin_cases i <;> simp [h10₀, h10₁]
  have hrow11 : (fun i => U (subword [e, f] ![1, 1] i)) = ![U [], U [e, f]] := by
    funext i
    fin_cases i <;> simp [h11₀, h11₁]
  have h00 : F ![0, 0] = 2 * row ![U [e, f], U []] := by
    simp [F, h00₀, h00₁, hrow00, Nat.factorial_two]
  have h01 : F ![0, 1] = row ![U [e], U [f]] := by
    simp [F, h01₀, h01₁, hrow01]
  have h10 : F ![1, 0] = row ![U [f], U [e]] := by
    simp [F, h10₀, h10₁, hrow10]
  have h11 : F ![1, 1] = 2 * row ![U [], U [e, f]] := by
    simp [F, h11₀, h11₁, hrow11, Nat.factorial_two]
  rw [hsum, h00, h01, h10, h11]
  norm_num [Nat.factorial_two]
  ring

/-- Each rooted pair contribution keeps the two same-child allocations and
the two ordered singleton placements. The latter retain their separate
`1/2!` weights before the rooted contraction is summed. -/
theorem connectedScalarRoot_pair_four_terms {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (d : SourceRGVacuumColorDatum 2) (e f : CoefficientRgEdge) :
    connectedScalarRoot g U [e, f] ⟨1, d⟩ =
      ((2).factorial : ℂ)⁻¹ *
        (sourceRGVacuumContraction g 2 d ![U [e, f], U []] +
          (1 / 2 : ℂ) * sourceRGVacuumContraction g 2 d ![U [e], U [f]] +
          (1 / 2 : ℂ) * sourceRGVacuumContraction g 2 d ![U [f], U [e]] +
          sourceRGVacuumContraction g 2 d ![U [], U [e, f]]) := by
  classical
  simp only [connectedScalarRoot, List.cons_ne_nil, false_and, ite_false]
  rw [allocate_pair_four_terms e f U
    (fun K => sourceRGVacuumContraction g 2 d K)]

/-- The arity-one rooted pair is the signed BBF forest sum of its four
labelled allocations. In particular, the two singleton allocations remain
separate terms with their own half factors. -/
theorem connectedScalarRoot_pair_four_forests {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (d : SourceRGVacuumColorDatum 2) (e f : CoefficientRgEdge) :
    connectedScalarRoot g U [e, f] ⟨1, d⟩ =
      ((2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family *
        (∑' z, sourceRGVacuumForestRow g d ![U [e, f], U []] z +
          (1 / 2 : ℂ) * ∑' z, sourceRGVacuumForestRow g d ![U [e], U [f]] z +
          (1 / 2 : ℂ) * ∑' z, sourceRGVacuumForestRow g d ![U [f], U [e]] z +
          ∑' z, sourceRGVacuumForestRow g d ![U [], U [e, f]] z) := by
  rw [connectedScalarRoot_pair_four_terms]
  rw [sourceRGVacuumContraction_eq_forest, sourceRGVacuumContraction_eq_forest,
    sourceRGVacuumContraction_eq_forest, sourceRGVacuumContraction_eq_forest]
  ring

/-- For every nonempty labelled source word, the rooted connected row is
the owner sum of its signed BBF forest rows. The owner map partitions the
labels into child subwords, and each child's factorial remains explicit. -/
theorem connectedScalarRoot_owner_forest_expansion {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) {k : ℕ}
    (d : SourceRGVacuumColorDatum (k + 1)) (e : SourceWord) (hne : e ≠ []) :
    connectedScalarRoot g U e ⟨k, d⟩ =
      ((k + 1).factorial : ℂ)⁻¹ * ((e.length.factorial : ℕ) : ℂ)⁻¹ *
        ∑ owner : Fin e.length → Fin (k + 1),
          (∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)) *
            (jetKernelOneStepDatumNormalization d.family *
              ∑' z, sourceRGVacuumForestRow g d
                (fun i => U (subword e owner i)) z) := by
  classical
  have hpin (j : Fin (k + 1)) : ¬ (e = [] ∧ j = 0) := by
    intro h
    exact hne h.1
  simp [connectedScalarRoot, allocate, hpin]
  simp_rw [sourceRGVacuumContraction_eq_forest (g := g) (d := d)]
  ring

end TiltedIsing.Impl.RG.Packet3

end
