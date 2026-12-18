-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSampledMass
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # Sampling the actual prepared child on a checkerboard translate -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

/-- A pinned sampled point word keeps both the original physical
translation and the ordered anchor-relative sampling sites. The
physical base start selects one checkerboard coset. -/
@[expose] noncomputable def printedPreparedPinnedPointRow {n : ℕ}
    (D : InfraredShellData) (j : ℕ) (start : Position) (leg : Fin (n + 1) → Leg)
    (α : Fin (n + 1) → Fin 4) (c : ℂ) (p : Position × (Fin n → Position)) : ℂ :=
  c * ∏ i,
    let x := Fin.cons (α := fun _ => Position) 0 p.2 i
    preparedParentSampledFastField D j (α i)
      (printedFieldTranslate (start + chartCellDisplacement p.1) (planeFieldAt (leg i)))
      ![x.1, x.2]

private theorem sampledTranslatedPoint_eq (D : InfraredShellData) (j : ℕ)
    (α : Fin 4) (v : Leg) (start t x : Position) :
    preparedParentSampledFastField D j α
      (printedFieldTranslate (start + chartCellDisplacement t) (planeFieldAt v)) ![x.1, x.2] =
      (fermiPhase v.2 (start + chartCellDisplacement t) * chartMajoranaInverseEntry v.2 α) *
        shellInverseFourierInterpolation (jetCircularSamplingCutoff (chartCellSamplingRadius D j))
          (chartChargeCoordinate α (v.1 + start) + rgIntegerDisplacement t -
            rgIntegerDisplacement x) := by
  rw [printedFieldTranslate_at]
  unfold preparedParentSampledFastField planeFieldAt
  simp only [Finsupp.smul_single', smul_eq_mul, mul_one, Finsupp.sum_single_index, zero_mul]
  unfold preparedParentCellSample preparedParentChargeCellSite
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  rcases v with ⟨⟨a, b⟩, γ⟩
  rcases start with ⟨u, v⟩
  rcases t with ⟨t₁, t₂⟩
  rcases x with ⟨x₁, x₂⟩
  apply Prod.ext <;>
    simp [chartChargeCoordinate, chartCellDisplacement, chartCellMomentum, rgIntegerDisplacement] <;> ring

/-- The original point coefficients and all pinned sampling sites are
jointly absolutely summable. Fractional cell positions and the phases
of both physical starts are included before taking the norm. -/
theorem printedPreparedPinnedPointRow_summable_of_pointMass
    {P : Type*} {n : ℕ} (D : InfraredShellData) (j : ℕ) (start : Position)
    (leg : P → Fin (n + 1) → Leg) (α : Fin (n + 1) → Fin 4)
    (c : P → ℂ) (hc : Summable fun p => ‖c p‖) :
    Summable fun v : P × (Position × (Fin n → Position)) =>
      ‖printedPreparedPinnedPointRow D j start (leg v.1) α (c v.1) v.2‖ := by
  let M := 1 + ∑ γ : Fin 4, ∑ δ : Fin 4, ‖chartMajoranaInverseEntry γ δ‖
  have hbound (γ δ : Fin 4) : ‖chartMajoranaInverseEntry γ δ‖ ≤ M :=
    ((Finset.single_le_sum (f := fun d => ‖chartMajoranaInverseEntry γ d‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ δ)).trans
      (Finset.single_le_sum (f := fun g => ∑ d, ‖chartMajoranaInverseEntry g d‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ γ))).trans
      (le_add_of_nonneg_left zero_le_one)
  let y (p : P) (i : Fin (n + 1)) := chartChargeCoordinate (α i) ((leg p i).1 + start)
  let F (v : P × (Position × (Fin n → Position))) :=
    ‖c v.1‖ₑ * ∏ i, ‖shellInverseFourierInterpolation
      (jetCircularSamplingCutoff (chartCellSamplingRadius D j))
      (y v.1 i + rgIntegerDisplacement v.2.1 -
        rgIntegerDisplacement (Fin.cons (α := fun _ => Position) 0 v.2.2 i))‖ₑ
  have hF : (∑' v, F v) < ⊤ :=
    printedPreparedSampledPoints_pinnedMass_of_pointMass D j n y c hc
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  apply ne_of_lt
  calc
    _ ≤ ∑' v, ENNReal.ofReal M ^ (n + 1) * F v := by
      apply ENNReal.tsum_le_tsum
      intro v
      let b (i : Fin (n + 1)) := ‖chartMajoranaInverseEntry (leg v.1 i).2 (α i)‖
      let S (i : Fin (n + 1)) := shellInverseFourierInterpolation
        (jetCircularSamplingCutoff (chartCellSamplingRadius D j))
        (y v.1 i + rgIntegerDisplacement v.2.1 -
          rgIntegerDisplacement (Fin.cons (α := fun _ => Position) 0 v.2.2 i))
      have hphase (γ : Fin 4) (x : Position) : ‖fermiPhase γ x‖ = 1 := by
        rw [fermiPhase, positionCharacter, Complex.norm_exp]
        simp
      have hterm :
          ‖printedPreparedPinnedPointRow D j start (leg v.1) α (c v.1) v.2‖ =
            ‖c v.1‖ * (∏ i, b i) * ∏ i, ‖S i‖ := by
        unfold printedPreparedPinnedPointRow
        simp only [sampledTranslatedPoint_eq, norm_mul, norm_prod, hphase, mul_one,
          ← mul_assoc, b, S, y, Finset.prod_mul_distrib, Finset.prod_const_one]
      have hprod : (∏ i, ENNReal.ofReal (b i)) ≤ ENNReal.ofReal M ^ (n + 1) := by
        calc
          _ ≤ ∏ _i : Fin (n + 1), ENNReal.ofReal M :=
            Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal (hbound _ _)
          _ = _ := by simp
      rw [← ofReal_norm, hterm, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun i _ => norm_nonneg _)), ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg _)]
      simp only [ofReal_norm]
      change ‖c v.1‖ₑ * (∏ i, ‖chartMajoranaInverseEntry (leg v.1 i).2 (α i)‖ₑ) * ∏ i, ‖S i‖ₑ ≤
        ENNReal.ofReal M ^ (n + 1) * (‖c v.1‖ₑ * ∏ i, ‖S i‖ₑ)
      simpa only [mul_assoc, mul_left_comm, b, ofReal_norm] using
        (mul_le_mul_left (mul_le_mul_right hprod (‖c v.1‖ₑ)) (∏ i, ‖S i‖ₑ))
    _ < ⊤ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hF

end TiltedIsing.Impl.Reference.GMT17Printed
