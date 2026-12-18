-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchorRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTranslationNorm

/-! # Line summability for the grouped finite-size defect

The selected lifted displacement is the nearest torus displacement.
Its decaying line factor has rooted row mass bounded by the inverse
rescaled cell area, with one fixed multiplicity for generator labels.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

variable {N : ℕ}

private theorem sum_jetGridPoint_comp (f : Fin N × Fin N → ℝ) :
    (∑ i : Fin (2*taylorJetDim N), f ((taylorJetEquiv N).symm (genSite i)).1.1) =
      (2 * Fintype.card ℤˣ * Fintype.card TaylorJetOrder : ℝ) * ∑ j, f j := by
  classical
  let g (i : Fin (taylorJetDim N)) := f ((taylorJetEquiv N).symm i).1.1
  let e := taylorJetColorIndex N
  have ht (i : Fin (taylorJetDim N) ⊕ Fin (taylorJetDim N)) :
      genSite (e i) = i.elim id id := by
    cases i with
    | inl i => exact Fin.ext (by simp [e, taylorJetColorIndex, genSite, i.isLt])
    | inr i =>
      have hi : ¬taylorJetDim N + i.val < taylorJetDim N := by omega
      exact Fin.ext (by simp [e, taylorJetColorIndex, genSite, hi, Nat.add_comm])
  have h := Fintype.sum_equiv e (fun i => g (i.elim id id))
    (fun i => g (genSite i)) (fun i => congrArg g (ht i).symm)
  change (∑ i, g (genSite i)) = _
  rw [← h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq]
  have hg : (∑ i, g i) =
      ∑ s : TaylorJetSite N, f s.1.1 := by
    exact Fintype.sum_equiv (taylorJetEquiv N).symm g _ fun i => rfl
  rw [hg]
  simp only [TaylorJetSite, ProbeSite, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

/-- At scale one, the line envelope from the grouped signed defect
has a row bound uniform over the torus size and sampling grid.
The only mesh factor is the area of a sample cell. -/
theorem sum_taylorGroupedDefectLine_le {b H : ℝ} (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {N : ℕ}, 0 < N → ℓ / N ≤ H →
      ∀ x : ℝ × ℝ,
      (ℓ / N)^2 * (∑ i : Fin (2*taylorJetDim N),
        Real.exp (-b * Real.sqrt ‖nearestTaylorDisplacement ℓ
          (samplePoint ℓ N ((taylorJetEquiv N).symm (genSite i)).1.1 - x)‖)) ≤ D := by
  obtain ⟨C, hC, hmass⟩ := sum_taylorAnchorKernel_le hb hH
  let A : ℝ := 2 * Fintype.card ℤˣ * Fintype.card TaylorJetOrder
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*C, mul_pos hA hC, fun {ℓ} hℓ {N} hN hm x => ?_⟩
  simp_rw [norm_nearestTaylorDisplacement hℓ]
  rw [sum_jetGridPoint_comp (fun j => Real.exp
    (-b * Real.sqrt (quotientRadius ℓ (samplePoint ℓ N j - x))))]
  change (ℓ / N)^2 * (A * _) ≤ _
  rw [mul_left_comm, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hmass hℓ hN hm x) hA.le

end TiltedIsing.Impl.Reference.GMT20Parameters
