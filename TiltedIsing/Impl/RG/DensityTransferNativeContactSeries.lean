-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeContact
public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # Grouped Taylor contacts of the conserving moving shell -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The moving contact read sums the local atoms of the carry and
contracted Wick rows. The labelwise summability requirements are the
ones of the native contact series before applying the Fourier test. -/
theorem nativePositionShellTaylorContactReads_summable_and_sum
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (w : Window)
    (g : ℂ) (j : ℕ)
    [Fact (0 < (packet7InitialRadius w.D / 2) * w.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius w.D / 2) * w.L))]
    (U : NativePositionWords labels) (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let D := w.D
    let L := w.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let geom := nativePositionTrimGeometryT T R hR
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let d := (nativeDivisor D g j)⁻¹
    let carry (i : I 1) := d^(labels.degree 1 i/2) • U 1 i
    let ampC i := nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      geom (labels.colors 1 i) 1 (carry i)
    let raw (r : ℕ) (p : NativePositionShellTuple I 1 r)
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) :=
      K.coefficient (nativePositionShellGeometryT D g j L) 0 (fun k => labels.directions _ (p k))
        nativePositionTupleSource (fun k => U _ (p k))
        (fun k => if nativePositionTupleSector 1 k = 0 then 1 else d) 1
    let Wick (r : ℕ) (p : NativePositionShellTuple I 1 r) :=
      {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k)) // 0 < K.pairs}
    let trim (r) (p : NativePositionShellTuple I 1 r) (K : Wick r p) :=
      K.val.trim (fun k => labels.directions _ (p k)) (nativePositionSourceDegree_le 1)
    let ampW r p K := nativePositionContactAmplitude (trim r p K) geom K.val.colors 1 (raw r p K.val)
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let cC i :=
      (nativePositionCarryTrim labels i).contactReadT c L T R hR a (labels.colors 1 i) read (carry i)
    let wC r p :=
      ∑ K, (trim r p K).contactReadT c L T R hR a K.val.colors read (raw r p K.val)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    (∀ l, Summable fun i => ampC i l) →
    (∀ l r, Summable fun p => ∑' K, ampW r p K l) →
    (∀ l, Summable fun r => ∑' p, ∑' K, ampW r p K l) →
    Summable cC ∧ (∀ r, Summable (wC r)) ∧ (Summable fun r => ∑' p, wC r p) ∧
    (∑ l : NativePositionLocalLabel 1, read (finiteWindowTransferWord w
      (nativePositionLocalWordLabels.colors 1 l) (nativePositionLocalWordLabels.directions 1 l)
      (fun _ => n) (rows 1 (.contact l)))) =
      (∑' i, cC i) + ∑' r, ∑' p, wC r p := by
  classical
  intro D L c T R hR geom a read d carry ampC raw Wick trim ampW rows cC wC hConserve hC hW hOrders
  let α (l : NativePositionLocalLabel 1) := nativePositionShellTaylorContacts labels
    (nativePositionShellGeometryT D g j L) geom (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 l
  let scale (l : NativePositionLocalLabel 1) := (T : ℂ)^2 *
    nativeOrdinaryLabelledRetainedRead c L T a read l (fun _ => []) (fun _ => 0)
  have hAtom (l : NativePositionLocalLabel 1) (γ : ℂ) :
      read (finiteWindowTransferWord w l (fun _ => []) (fun _ : Fin 1 => n)
        (VectorMeasure.dirac 0 γ)) = scale l * γ := by
    have h := finiteWindowTransferWord_coord_dirac_zero w l (fun _ => []) (fun _ : Fin 1 => n) γ u hConserve
    exact h.trans (mul_assoc _ _ _).symm
  have hRows (l : NativePositionLocalLabel 1) : rows 1 (.contact l) = VectorMeasure.dirac 0 (α l) := by
    change VectorMeasure.dirac 0 (α l - 0) = _
    rw [sub_zero]
    rfl
  have hRow {f : ℕ} {dirs : Fin f → List (Fin 2)} (s : NativePositionTrim f 1 dirs)
      (β : Fin f → Bool × Bool) (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) :
      (∑ l, scale l * nativePositionContactAmplitude s geom β 1 V l) =
        s.contactReadT c L T R hR a β read V := by
    have h := nativeTransferWord_contact_coord w s R hR β (fun _ => n) V u hConserve
    exact (Finset.sum_congr rfl (fun l _ => (hAtom l _).symm)).trans h
  have hα (l : NativePositionLocalLabel 1) :
      α l = (∑' i, ampC i l) + ∑' r, ∑' p, ∑' K, ampW r p K l := rfl
  have hcC (i : I 1) : cC i = ∑ l, scale l * ampC i l := (hRow _ _ _).symm
  have hwC (r : ℕ) (p : NativePositionShellTuple I 1 r) :
      wC r p = ∑ l, scale l * ∑' K, ampW r p K l := by
    simp_rw [tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun K _ => (hRow _ _ _).symm
  have hwTotal (r : ℕ) : (∑' p, wC r p) = ∑ l, scale l * ∑' p, ∑' K, ampW r p K l := by
    simp_rw [hwC]
    rw [Summable.tsum_finsetSum (fun l _ => (hW l r).mul_left (scale l))]
    exact Finset.sum_congr rfl fun _ _ => tsum_mul_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (summable_sum fun l _ => (hC l).mul_left (scale l)).congr fun i => (hcC i).symm
  · intro r
    exact (summable_sum fun l _ => (hW l r).mul_left (scale l)).congr fun p => (hwC r p).symm
  · simp_rw [hwTotal]
    exact summable_sum fun l _ => (hOrders l).mul_left (scale l)
  · dsimp only [cC, wC]
    simp_rw [hRows]
    change (∑ l : NativePositionLocalLabel 1,
      read (finiteWindowTransferWord w l (fun _ => []) (fun _ : Fin 1 => n)
        (VectorMeasure.dirac 0 (α l)))) = _
    rw [Finset.sum_congr rfl (fun l _ => hAtom l (α l))]
    simp only [hα, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum (fun l _ => (hC l).mul_left (scale l))]
      exact tsum_congr (fun i => hRow _ _ _)
    · rw [Finset.sum_congr rfl fun l _ => (tsum_mul_left (a := scale l)).symm,
        ← Summable.tsum_finsetSum (fun l _ => (hOrders l).mul_left (scale l))]
      refine tsum_congr fun r => ?_
      rw [Finset.sum_congr rfl fun l _ => (tsum_mul_left (a := scale l)).symm,
        ← Summable.tsum_finsetSum (fun l _ => (hW l r).mul_left (scale l))]
      refine tsum_congr fun p => ?_
      simp_rw [tsum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun K _ => hRow _ _ _)

/-- The moving contact read sums the local atoms of the carry and
contracted Wick rows. The labelwise summability requirements are the
ones of the native contact series before applying the Fourier test. -/
theorem nativePositionShellTaylorContacts_transferCoord_of_summable
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (w : Window)
    (g : ℂ) (j : ℕ)
    [Fact (0 < (packet7InitialRadius w.D / 2) * w.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius w.D / 2) * w.L))]
    (U : NativePositionWords labels) (n : ℤ × ℤ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let D := w.D
    let L := w.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let geom := nativePositionTrimGeometryT T R hR
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let d := (nativeDivisor D g j)⁻¹
    let carry (i : I 1) := d^(labels.degree 1 i/2) • U 1 i
    let ampC i := nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      geom (labels.colors 1 i) 1 (carry i)
    let raw (r : ℕ) (p : NativePositionShellTuple I 1 r)
        (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) :=
      K.coefficient (nativePositionShellGeometryT D g j L) 0 (fun k => labels.directions _ (p k))
        nativePositionTupleSource (fun k => U _ (p k))
        (fun k => if nativePositionTupleSector 1 k = 0 then 1 else d) 1
    let Wick (r : ℕ) (p : NativePositionShellTuple I 1 r) :=
      {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k)) // 0 < K.pairs}
    let trim (r) (p : NativePositionShellTuple I 1 r) (K : Wick r p) :=
      K.val.trim (fun k => labels.directions _ (p k)) (nativePositionSourceDegree_le 1)
    let ampW r p K := nativePositionContactAmplitude (trim r p K) geom K.val.colors 1 (raw r p K.val)
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ _l : Fin 1, finiteWindowTransferCharacter T z n) →
    (∀ l, Summable fun i => ampC i l) →
    (∀ l r, Summable fun p => ∑' K, ampW r p K l) →
    (∀ l, Summable fun r => ∑' p, ∑' K, ampW r p K l) →
    (∑ l : NativePositionLocalLabel 1, read (finiteWindowTransferWord w
      (nativePositionLocalWordLabels.colors 1 l) (nativePositionLocalWordLabels.directions 1 l)
      (fun _ => n) (rows 1 (.contact l)))) =
      (∑' i, (nativePositionCarryTrim labels i).contactReadT c L T R hR a (labels.colors 1 i) read (carry i)) +
      ∑' r, ∑' p, ∑ K, (trim r p K).contactReadT c L T R hR a K.val.colors read (raw r p K.val) := by
  intro D L c T R hR geom a read d carry ampC raw Wick trim ampW rows hConserve hC hW hOrders
  exact (nativePositionShellTaylorContactReads_summable_and_sum labels w g j U n u
    hConserve hC hW hOrders).2.2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
