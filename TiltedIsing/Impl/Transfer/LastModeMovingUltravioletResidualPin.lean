-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPin
import Mathlib.Tactic

/-! # Moving a physical pin back to the first slot in a residual majorant -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- For a fixed assignment, changing the pinned exterior slot preserves
the residual line mass. It translates the input and output lifts together
by one period and keeps every zero-image covariance entry and exterior
line fixed (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). This allows the signed sum with a
fixed physical pin to use the all-output mass with a fixed slot pin. -/
theorem lastMode_movingBBF_residualMass_changePin
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    {q d k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + k))
    (S : Finset (ForestPair (Fin (m + 1))))
    (h : ContractionHistory q S.toList.length)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (l : Fin k → FirstTreePatchLabel n)
    (label : Fin k → Fin (2 * d)) (x : Fin k → HexCoord) (pin pin' : Fin k) :
    let Γ := rgPeriodLattice T.basis
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let entry (Z : Fin (m + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ v, K (cols j).1 v (cols j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols j).1 v + (Z (cols j).1).val)
          (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let ext (Z : Fin (m + 1) → Γ) (v : Fin k → Γ) := ∏ i,
      lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w
        (l i) (out (label i)).2 (x i) (Z (l i).1.1) (v i)
    let I (j : Fin k) := (Fin (m + 1) → Γ) × {δ : Fin k → Γ // δ j = 0}
    let planarDet (Z : Fin (m + 1) → Γ) :=
      ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex (entry Z) s h).det
    let mass (Z : Fin (m + 1) → Γ) (δ : Fin k → Γ) :=
      ‖(contractionCovarianceProduct (entry Z) h * ext Z δ) *
        ((∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det)
          - planarDet Z)‖
    (Summable (fun p : I pin => mass p.1 p.2.val) ↔
      Summable (fun p : I pin' => mass p.1 p.2.val)) ∧
    (∑' p : I pin, mass p.1 p.2.val) = ∑' p : I pin', mass p.1 p.2.val := by
  intro Γ C entry ext I planarDet mass
  let E : I pin ≃ I pin' :=
    (lastMode_reanchorUltravioletLifts (H := Γ) (0 : Fin (m + 1)) pin 0).symm.trans
      (lastMode_reanchorUltravioletLifts (H := Γ) (0 : Fin (m + 1)) pin' 0)
  have hshift (p : I pin) :
      (E p).1 = (fun i => p.1 i - p.2.val pin') ∧
      (E p).2.val = (fun i => p.2.val i - p.2.val pin') := by
    constructor <;> funext i
    · change p.1 i + (0 - p.1 0) - (p.2.val pin' + (0 - p.1 0)) = _
      abel
    · change p.2.val i + (0 - p.1 0) - (p.2.val pin' + (0 - p.1 0)) = _
      abel
  have hentry (Z : Fin (m + 1) → Γ) (c : Γ) :
      entry (fun i => Z i - c) = entry Z := by
    ext i j
    apply Finset.sum_congr rfl
    intro v _
    apply congrArg (K (cols j).1 v (cols j).2 * ·)
    simp only [AddSubgroup.coe_sub]
    have h := lastMode_movingFastPairImage_eq_principal_at_lifts T F z y
      (b (cols j).1 v + (Z (cols j).1).val)
      (w (rows i).1 (rows i).2 + (Z (rows i).1).val) (-c) (-c)
    simpa only [sub_self, map_zero, AddSubgroup.coe_neg, sub_eq_add_neg, add_assoc] using h.symm
  have hext (Z : Fin (m + 1) → Γ) (δ : Fin k → Γ) (c : Γ) :
      ext (fun i => Z i - c) (fun i => δ i - c) = ext Z δ := by
    apply Finset.prod_congr rfl
    intro i _
    rw [lastMode_ultravioletLiftedExternalEntry_sub_period,
      lastMode_ultravioletLiftedExternalEntry_sub_period K D y cB cW b w _ _ _ (Z (l i).1.1),
      sub_sub_sub_cancel_right]
  have hmass (p : I pin) : mass (E p).1 (E p).2.val = mass p.1 p.2.val := by
    obtain ⟨hZ, hδ⟩ := hshift p
    dsimp only [mass, planarDet]
    rw [hZ, hδ, hentry, hext]
  let f (p : I pin') := mass p.1 p.2.val
  have heq : f ∘ E = fun p : I pin => mass p.1 p.2.val := funext hmass
  refine ⟨?_, ?_⟩
  · rw [← heq]
    exact E.summable_iff
  · rw [← heq]
    exact E.tsum_eq f

end TiltedIsing.Impl.Transfer
