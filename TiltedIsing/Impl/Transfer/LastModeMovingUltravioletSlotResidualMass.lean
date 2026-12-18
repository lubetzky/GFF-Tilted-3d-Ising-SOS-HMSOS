-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSlotChart
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Summing the actual moving residual over output supports and assignments -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- The weighted residual mass of one moving BBF history on the slot-zero
fibres, summed over all physical supports and their compatible assignments,
is controlled by the all-output chart mass (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The original assignments are determined by the support and its permutation. -/
theorem lastMode_movingBBF_slotResidualMass_le_fullChart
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
    (hout : Function.Injective out) (l : Fin (k + 1) → FirstTreePatchLabel n)
    (weight : (HexCoord ⧸ rgPeriodLattice T.basis) ×
      (Fin k → (HexCoord ⧸ rgPeriodLattice T.basis)) → ℝ) (hw : ∀ p, 0 ≤ weight p) :
    let Γ := rgPeriodLattice T.basis
    let Q := HexCoord ⧸ Γ
    let support := {U : Finset (Fin (2 * d)) // U.card = k + 1}
    ∀ (v : support → Fin (k + 1) → Fin (2 * d)),
      (∀ U, Function.Injective (v U)) → (∀ U, Finset.univ.image (v U) = U.val) →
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
    let I := (Fin (m + 1) → Γ) × {δ : Fin (k + 1) → Γ // δ 0 = 0}
    let P := {z : support × Equiv.Perm (Fin (k + 1)) // ∀ i, (out (v z.1 (z.2 i))).2 = colour i}
    let position (z : P) := ((out (v z.val.1 (z.val.2 0))).1, fun i => (out (v z.val.1 (z.val.2 i.succ))).1)
    let term (z : P) (p : I) :=
      weight (position z) * ‖error ((p.1, (position z).1), fun i =>
        infraredTorusImageEquiv Γ ((position z).2 i, 0) + (p.2.val i.succ).val)‖
    let full (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      weight (p.1.2, fun i => ↑(p.2 i)) * ‖error p‖
    Summable full →
    (∀ z, Summable (term z)) ∧ (∑ z, ∑' p, term z p) ≤ ∑' p, full p := by
  intro Γ Q support v hv hU C entry det colour error I P position term full hs
  obtain ⟨hall, hbound⟩ := lastMode_movingSlotChart_weightedMass_le Γ out hout colour weight hw error hs
  let A := {v : Fin (k + 1) → Fin (2 * d) // ∀ i, (out (v i)).2 = colour i}
  let f (z : P) : A := ⟨v z.val.1 ∘ z.val.2, z.property⟩
  have hf : Function.Injective f := by
    intro z z' he
    have hvEq : v z.val.1 ∘ z.val.2 = v z'.val.1 ∘ z'.val.2 := congrArg Subtype.val he
    have himage (U : support) (σ : Equiv.Perm (Fin (k + 1))) :
        Finset.univ.image (v U ∘ σ) = U.val := by
      rw [← hU U]
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨σ i, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨σ.symm i, by simpa only [σ.apply_symm_apply] using hi⟩
    have hfirst : z.val.1 = z'.val.1 := by
      apply Subtype.ext
      rw [← himage z.val.1 z.val.2, hvEq, himage]
    apply Subtype.ext
    refine Prod.ext hfirst ?_
    ext i
    exact congrArg Fin.val (hv _ (by simpa only [Function.comp_apply, hfirst] using congrFun hvEq i))
  let g (p : P × I) : A × I := (f p.1, p.2)
  have hg : Function.Injective g := by
    intro x y hh
    have hsnd : x.2 = y.2 := congrArg (fun p : A × I => p.2) hh
    exact Prod.ext (hf (congrArg Prod.fst hh)) hsnd
  have hsum : Summable (fun p : P × I => term p.1 p.2) := hall.comp_injective hg
  have hnon (p : P × I) : 0 ≤ term p.1 p.2 := mul_nonneg (hw _) (norm_nonneg _)
  have hfib := ((summable_prod_of_nonneg hnon).mp hsum).1
  refine ⟨hfib, ?_⟩
  have hfinite : (∑' z : P, ∑' p, term z p) = ∑ z, ∑' p, term z p :=
    tsum_fintype (fun z : P => ∑' p, term z p)
  rw [← hfinite, ← hsum.tsum_prod' hfib]
  exact (tsum_comp_le_tsum_of_inj hall (fun _ => mul_nonneg (hw _) (norm_nonneg _)) hg).trans hbound

end TiltedIsing.Impl.Transfer
