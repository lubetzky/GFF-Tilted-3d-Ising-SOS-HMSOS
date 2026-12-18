-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortTupleSelected
import Mathlib.Tactic

/-! # Short selected-line changes on the original native contraction slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The grouped absolute selected-line marks on a short lift keep a positive
mass on every selected displacement fibre, including on the marked line.
The prefactor counts the original selected slots. -/
theorem physicalT3_uvShortSelectedChanges_le_of_fibreMass
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    {q k : ℕ} (h : ContractionHistory q k)
    (b w : Fin q → X[T]) (o : X[T] → HexCoord) (ho : ∀ z, (o z : X[T]) = z)
    (C : Matrix (Fin q) (Fin q) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    let mass (t : HexCoord) := firstIntegrationSpatialWeight a t *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖
    let x (l : Fin k) := o (b (jetKernelOneStepHistoryBlackEmbedding h l))
    let z (l : Fin k) := o (w (jetKernelOneStepHistoryWhiteEmbedding h l))
    let full (l : Fin k) := C (jetKernelOneStepHistoryBlackEmbedding h l)
      (jetKernelOneStepHistoryWhiteEmbedding h l)
    let principal (l : Fin k) := physicalVacuumNativeSiteImage S O j (x l) (z l) 0
    let L : Matrix (Fin q) (Fin q) ℂ := fun i l => vacuumShortQuotientLine T mass (b i) (w l)
    Summable mass →
    (∀ l, HasSum (physicalVacuumNativeSiteImage S O j (x l) (z l)) (full l)) →
    (∀ l, let t := torusFirstStepModeCoordinates (x l) - torusFirstStepModeCoordinates (z l)
      momentumNorm (t.1,t.2) ≤ vacuumTreeSystole T / 4) →
    ∀ W : Finset (Fin k),
      (∑ l ∈ W, ‖outerFirstChangedFactor full principal l‖) ≤
        Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          ((k : ℝ) * ‖contractionCovarianceProduct L h‖) := by
  intro mass x z full principal L hmass hperiod hshort W
  let decay := Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4))
  let M (l : Fin k) := vacuumShortQuotientLine T mass
    (b (jetKernelOneStepHistoryBlackEmbedding h l)) (w (jetKernelOneStepHistoryWhiteEmbedding h l))
  have hM (l : Fin k) : ‖full l‖ ≤ M l ∧ ‖principal l‖ ≤ M l ∧
      ‖full l - principal l‖ ≤ decay * M l := by
    have hline := physicalVacuumNativeSite_shortLine_le_of_fibreMass S O j (x l) (z l)
      (full l) ha (hshort l) hmass (hperiod l)
    rwa [show M l = _ from vacuumShortQuotientLine_eq_of_positions T mass _ _
      (x l) (z l) (ho _) (ho _)]
  have hnonneg (l : Fin k) : 0 ≤ M l := (norm_nonneg _).trans (hM l).1
  have hmark (l : Fin k) : ‖outerFirstChangedFactor full principal l‖ ≤ decay * ∏ i, M i := by
    have hrest : (∏ i ∈ Finset.univ.erase l, ‖if i < l then principal i else full i‖) ≤
        ∏ i ∈ Finset.univ.erase l, M i := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      split_ifs
      · exact (hM i).2.1
      · exact (hM i).1
    calc
      _ ≤ (decay * M l) * ∏ i ∈ Finset.univ.erase l, M i :=
        (vacuumShortSelectedLine_norm_le_of_imageMass l full principal (hM l).2.2).trans
          (mul_le_mul_of_nonneg_left hrest (mul_nonneg (Real.exp_nonneg _) (hnonneg l)))
      _ = _ := by rw [mul_assoc, Finset.mul_prod_erase Finset.univ M (Finset.mem_univ l)]
  have hprod : ‖contractionCovarianceProduct L h‖ = ∏ l, M l := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
    exact Finset.prod_congr rfl fun l _ => by
      change ‖(M l : ℂ)‖ = M l
      rw [Complex.norm_real, Real.norm_of_nonneg (hnonneg l)]
  calc
    _ ≤ ∑ l ∈ W, decay * ∏ i, M i := Finset.sum_le_sum fun l _ => hmark l
    _ = (W.card : ℝ) * (decay * ∏ i, M i) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (decay * ∏ i, M i) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun l _ => hnonneg l))
      exact_mod_cast W.card_le_univ.trans_eq (Fintype.card_fin k)
    _ = _ := by rw [hprod]; ring

end TiltedIsing.Impl.RG.Packet3
