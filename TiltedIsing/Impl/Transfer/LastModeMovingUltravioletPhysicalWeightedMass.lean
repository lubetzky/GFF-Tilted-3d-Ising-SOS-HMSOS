-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalResidualMass
import Mathlib.Tactic

/-! # The weighted residual majorant on the physical output fibres -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

private theorem weightedMass_sum_over_good
    {U P : Type*} [Fintype U] [Fintype P] {I : U → Type*}
    (good : U × P → Prop) [DecidablePred good] (W : U → ℝ)
    (f : (u : U) → P → I u → ℝ)
    (hs : ∀ u p, Summable (f u p))
    (hz : ∀ u p, ¬good (u, p) → ∀ i, f u p i = 0) :
    (∀ u, Summable (fun i : I u => ∑ p, f u p i)) ∧
      (∑ u, W u * ∑' i : I u, ∑ p, f u p i) =
        ∑ p : {p : U × P // good p}, W p.val.1 * ∑' i : I p.val.1, f p.val.1 p.val.2 i := by
  have sums (u : U) :
      HasSum (fun i : I u => ∑ p, f u p i) (∑ p, ∑' i, f u p i) :=
    hasSum_sum (fun p _ => (hs u p).hasSum)
  refine ⟨fun u => (sums u).summable, ?_⟩
  calc
    _ = ∑ u, ∑ p, W u * ∑' i, f u p i := by
      apply Finset.sum_congr rfl
      intro u _
      rw [(sums u).tsum_eq, Finset.mul_sum]
    _ = ∑ p : U × P, W p.1 * ∑' i, f p.1 p.2 i :=
      (Fintype.sum_prod_type (fun p : U × P => W p.1 * ∑' i, f p.1 p.2 i)).symm
    _ = _ := by
      let term (p : U × P) := W p.1 * ∑' i, f p.1 p.2 i
      change (∑ p, term p) = ∑ p : {p // good p}, term p.val
      have huniv : (Finset.univ : Finset {p // good p}) = Finset.univ.subtype good := by
        ext p
        simp
      rw [huniv, Finset.sum_subtype_eq_sum_filter]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      have hbad : ¬good p := fun hgood => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
      simp only [term, hz p.1 p.2 hbad, tsum_zero, mul_zero]

private theorem weightedMass_le_of_reindex
    {U P I J : Type*} [Fintype U] [Fintype P]
    (good : U × P → Prop) [DecidablePred good] (W : U → ℝ)
    (raw : U → P → I → ℝ) (slot : {z // good z} → J → ℝ) (B : ℝ)
    (hOne : ∀ u, 1 ≤ W u) (hnonneg : ∀ z p, 0 ≤ slot z p)
    (hs : ∀ z : {z // good z}, Summable (fun p => W z.val.1 * slot z p))
    (hbound : (∑ z : {z // good z}, ∑' p, W z.val.1 * slot z p) ≤ B)
    (heq : ∀ z : {z // good z},
      (Summable (raw z.val.1 z.val.2) ↔ Summable (slot z)) ∧
        (∑' p, raw z.val.1 z.val.2 p) = ∑' p, slot z p)
    (hzero : ∀ u p, ¬good (u, p) → ∀ i, raw u p i = 0) :
    (∀ u, Summable (fun i => ∑ p, raw u p i)) ∧
      (∑ u, W u * ∑' i, ∑ p, raw u p i) ≤ B := by
  have hslot (z : {z // good z}) : Summable (slot z) :=
    (hs z).of_nonneg_of_le (hnonneg z) (fun p =>
      le_mul_of_one_le_left (hnonneg z p) (hOne z.val.1))
  have hraw (u : U) (p : P) : Summable (raw u p) := by
    by_cases hgood : good (u, p)
    · let z : {z // good z} := ⟨(u, p), hgood⟩
      exact (heq z).1.mpr (hslot z)
    · rw [show raw u p = fun _ => 0 from funext (hzero u p hgood)]
      exact summable_zero
  obtain ⟨hSummable, hsum⟩ := weightedMass_sum_over_good good W raw hraw hzero
  refine ⟨hSummable, ?_⟩
  rw [hsum]
  refine le_trans ?_ hbound
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro z _
  rw [(heq z).2, (hslot z).tsum_mul_left]

/-- Control the weighted residual mass of the actual history on all
fixed-physical-pin fibres by one all-output chart. For each nonempty
support, every nonzero assignment pays the chart weight once
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def LastModePhysicalResidualMassBound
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
    (weight : (HexCoord ⧸ rgPeriodLattice T.basis) ×
      (Fin k → (HexCoord ⧸ rgPeriodLattice T.basis)) → ℝ) : Prop :=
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
    ∀ (pin : Fin (k + 1)) (W : support → ℝ),
    let position (U : support) (σ : Equiv.Perm (Fin (k + 1))) :=
      ((out (v U (σ 0))).1, fun i => (out (v U (σ i.succ))).1)
    (∀ U σ, W U = weight (position U σ)) →
    (∀ U, 1 ≤ W U) →
    let I (j : Fin (k + 1)) := (Fin (m + 1) → Γ) × {δ : Fin (k + 1) → Γ // δ j = 0}
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let raw (U : support) (σ : Equiv.Perm (Fin (k + 1))) (p : I pin) :=
      ‖(contractionCovarianceProduct (entry p.1) h *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (out (v U (σ i))).2
          (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * (det C - det (entry p.1))‖
    let full (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      weight (p.1.2, fun i => ↑(p.2 i)) * ‖error p‖
    Summable full →
    (∀ U : support, Summable (fun p : I pin => ∑ σ, raw U σ p)) ∧
    (∑ U : support, W U * ∑' p : I pin, ∑ σ, raw U σ p) ≤ ∑' p, full p

theorem lastMode_movingBBF_physicalResidualMass_le_fullChart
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
    LastModePhysicalResidualMassBound patch K F z D y cB cW b w rows cols a S h
      out l weight := by
  unfold LastModePhysicalResidualMassBound
  intro Γ Q support v hv hU C entry det colour error pin W position hW hOne I x raw full hs
  let good (z : support × Equiv.Perm (Fin (k + 1))) := ∀ i, (out (v z.1 (z.2 i))).2 = colour i
  let P := {z : support × Equiv.Perm (Fin (k + 1)) // good z}
  let slot (z : P) (p : I 0) :=
    ‖error ((p.1, (position z.val.1 z.val.2).1), fun i =>
      x (v z.val.1 (z.val.2 i.succ)) + (p.2.val i.succ).val)‖
  have hslotBound : (∀ tag : P, Summable (fun p : I 0 =>
        weight (position tag.val.1 tag.val.2) * slot tag p)) ∧
      (∑ tag : P, ∑' p : I 0, weight (position tag.val.1 tag.val.2) * slot tag p) ≤ ∑' p, full p := by
    dsimp only [P, good, slot, position, x, full, I, Q, Γ, support, colour, error, det, C, entry]
    with_reducible exact (lastMode_movingBBF_slotResidualMass_le_fullChart patch K F z D y cB cW b w
      rows cols a S h out hout l weight hw v hv hU hs)
  have hss (z : P) : Summable (fun p => W z.val.1 * slot z p) := by
    rw [hW z.val.1 z.val.2]
    exact hslotBound.1 z
  have heq (tag : P) : (Summable (raw tag.val.1 tag.val.2) ↔ Summable (slot tag)) ∧
      (∑' p, raw tag.val.1 tag.val.2 p) = ∑' p, slot tag p :=
    by
      dsimp only [raw, slot, position, x, full, I, Q, Γ, support, colour, error, det, C, entry]
      with_reducible exact (lastMode_movingBBF_physicalResidualMass_eq_slotChart patch K F z D y cB cW b w
        rows cols a S h out l (v tag.val.1) tag.val.2 pin tag.property)
  have hzero (U : support) (σ : Equiv.Perm (Fin (k + 1))) (hbad : ¬ good (U, σ)) (p : I pin) :
      raw U σ p = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    let term (j : Fin (k + 1)) := lastModeUltravioletLiftedExternalEntry (T := T)
      K D y cB cW b w (l j) (out (v U (σ j))).2 (x (v U (σ j))) (p.1 (l j).1.1) (p.2.val (σ j))
    have hz : term i = 0 :=
      lastMode_ultravioletLiftedExternalEntry_eq_zero_of_wrongColour K D y cB cW b w (l i)
        (out (v U (σ i))).2 (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i)) hi
    change ‖(_ * ∏ j, term j) * _‖ = _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero, zero_mul, norm_zero]
  have hbound : (∑ tag : P, ∑' p : I 0, W tag.val.1 * slot tag p) ≤ ∑' p, full p := by
    refine le_trans ?_ hslotBound.2
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro tag _
    rw [hW tag.val.1 tag.val.2]
  exact weightedMass_le_of_reindex good W raw slot (∑' p, full p) hOne
    (fun _ _ => norm_nonneg _) hss hbound heq hzero

end TiltedIsing.Impl.Transfer
