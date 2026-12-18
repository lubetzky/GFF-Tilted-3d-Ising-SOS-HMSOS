-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSlotResidualMass
import Mathlib.Tactic

/-! # From the fixed physical pin to the all-output residual chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- The residual mass of a compatible assignment on the common physical
fibre equals its mass in the all-output chart at slot zero. A permutation
transports the lifted coordinates to the slots, then a common period
shift pins slot zero (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_physicalResidualMass_eq_slotChart
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    {q d k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + (k + 1)))
    (S : Finset (ForestPair (Fin (m + 1))))
    (h : ContractionHistory q S.toList.length)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (l : Fin (k + 1) → FirstTreePatchLabel n)
    (v : Fin (k + 1) → Fin (2 * d)) (σ : Equiv.Perm (Fin (k + 1))) (pin : Fin (k + 1))
    (hcol : ∀ i, (out (v (σ i))).2 = !(l i).2) :
    let Γ := rgPeriodLattice T.basis
    let Q := HexCoord ⧸ Γ
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let entry (Z : Fin (m + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ v, K (cols j).1 v (cols j).2 * lastMode_movingFastPairImage T F z y
        (b (cols j).1 v + (Z (cols j).1).val)
        (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let det (M : Matrix (Fin q) (Fin q) ℂ) := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex M s h).det
    let colour (i : Fin (k + 1)) := !(l i).2
    let error (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      (contractionCovarianceProduct (entry p.1.1) h * (det C - det (entry p.1.1))) *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (colour i)
          (Fin.cons (α := fun _ => HexCoord) (infraredTorusImageEquiv Γ (p.1.2, 0)) p.2 i)
          (p.1.1 (l i).1.1) 0
    let I (j : Fin (k + 1)) := (Fin (m + 1) → Γ) × {δ : Fin (k + 1) → Γ // δ j = 0}
    let x (i : Fin (k + 1)) := infraredTorusImageEquiv Γ ((out (v i)).1, 0)
    let physical (p : I pin) :=
      ‖(contractionCovarianceProduct (entry p.1) h *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (out (v (σ i))).2
          (x (σ i)) (p.1 (l i).1.1) (p.2.val (σ i))) * (det C - det (entry p.1))‖
    let slot (p : I 0) :=
      ‖error ((p.1, (out (v (σ 0))).1), fun i => x (σ i.succ) + (p.2.val i.succ).val)‖
    (Summable physical ↔ Summable slot) ∧ (∑' p, physical p) = ∑' p, slot p := by
  intro Γ Q C entry det colour error I x physical slot
  let E : I pin ≃ I (σ.symm pin) :=
    (Equiv.refl _).prodCongr (lastMode_movingPermuteOutputPin (Γ := Γ) σ pin)
  let mass (j : Fin (k + 1)) (p : I j) :=
    ‖(contractionCovarianceProduct (entry p.1) h *
      ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (out (v (σ i))).2
        (x (σ i)) (p.1 (l i).1.1) (p.2.val i)) * (det C - det (entry p.1))‖
  have hphys : physical = mass (σ.symm pin) ∘ E := rfl
  have hslot : mass 0 = slot := by
    funext p
    have hx (i : Fin (k + 1)) :
        Fin.cons (α := fun _ => HexCoord) (x (σ 0))
          (fun i => x (σ i.succ) + (p.2.val i.succ).val) i = x (σ i) + (p.2.val i).val := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero, p.2.property, ZeroMemClass.coe_zero, add_zero]
      · exact Fin.cons_succ _ _ _
    have hrow (i : Fin (k + 1)) :
        lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (colour i)
          (Fin.cons (α := fun _ => HexCoord) (x (σ 0))
            (fun i => x (σ i.succ) + (p.2.val i.succ).val) i) (p.1 (l i).1.1) 0 =
        lastModeUltravioletLiftedExternalEntry K D y cB cW b w (l i) (out (v (σ i))).2
          (x (σ i)) (p.1 (l i).1.1) (p.2.val i) := by
      rw [hx, hcol]
      unfold lastModeUltravioletLiftedExternalEntry
      simp only [colour, ZeroMemClass.coe_zero, add_zero]
    dsimp only [mass, slot, error]
    change ‖(_ * ∏ i, _) * _‖ = ‖(_ * _) * ∏ i, _‖
    rw [Finset.prod_congr rfl (fun i _ => hrow i)]
    rw [mul_right_comm]
  have hm : (Summable (mass (σ.symm pin)) ↔ Summable (mass 0)) ∧
      (∑' p, mass (σ.symm pin) p) = ∑' p, mass 0 p :=
    lastMode_movingBBF_residualMass_changePin patch K F z D y cB cW b w rows cols a S h out l
      (v ∘ σ) (x ∘ σ) (σ.symm pin) 0
  rw [hphys, ← hslot]
  exact ⟨E.summable_iff.trans hm.1, (E.tsum_eq _).trans hm.2⟩

end TiltedIsing.Impl.Transfer
