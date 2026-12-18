-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactSlopeReadout
public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # The local contact rows restore the torus Taylor contacts

The contact rows of the common shell are coincident atoms whose amplitudes
collect, for every ordered local label, the signed Taylor contacts of all
carried and contracted rows. Read on a translation-neutral coordinate, the
finite sum over local labels commutes with the sums over carried labels,
tuple orders and tuples, and each row then contributes its own finite
contact `contactReadT`, divided once by the outgoing field divisor. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The read of a coincident local atom is linear in its amplitude. -/
theorem nativePositionLocalAtom_coord (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (m : Fin 2) (l : NativePositionLocalLabel m) (b : ℂ) :
    let read := (basis _).coord u
    read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalWordLabels.colors m l)
      (nativePositionLocalWordLabels.directions m l)
      (VectorMeasure.dirac
        (0 : (Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) b)) =
      (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors m l)
        (fun i => (nativePositionLocalWordLabels.directions m l i).map ![(1,0),(0,1)]) 0 * b := by
  intro read
  rw [nativePositionContactAtom_coord c L T a u hNeutral, mul_assoc]

/-- The ordered contact atoms of the Taylor contacts of the common shell
restore, on a translation-neutral coordinate, the finite torus contacts of
every carried and every contracted row. The sums over carried labels, tuple
orders and tuples are assumed summable label by label. -/
theorem nativePositionShellTaylorContacts_atomRead_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry)
    (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (markedInputDivisor ordinaryOutputDivisor : ℂ) (U : NativePositionWords labels) (m : Fin 2)
    [∀ i, IsFiniteMeasure (U m i).variation] :
    let read := (basis _).coord u
    let trimGeometry := nativePositionTrimGeometryT T r hr
    let d (n : Fin 2) := if n = 0 then (1 : ℂ) else markedInputDivisor⁻¹
    let ζ := if m = 0 then ordinaryOutputDivisor else 1
    let raw (r' : ℕ) (p : NativePositionShellTuple I m r')
        (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
          (fun i => labels.colors _ (p i))) :=
      K.coefficient geometry 0 (fun i => labels.directions _ (p i)) nativePositionTupleSource
        (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i))
        (if m = 0 then ((r'+1 : ℕ) : ℂ)⁻¹ else 1)
    let ampC (i : I m) (l : NativePositionLocalLabel m) :=
      nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        trimGeometry (labels.colors m i) ζ (d m ^ (labels.degree m i/2) • U m i) l
    let ampW (r' : ℕ) (p : NativePositionShellTuple I m r')
        (K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
          (fun i => labels.colors _ (p i)) // 0 < K.pairs})
        (l : NativePositionLocalLabel m) :=
      nativePositionContactAmplitude (K.val.trim (fun i => labels.directions _ (p i))
        (nativePositionSourceDegree_le m)) trimGeometry K.val.colors ζ (raw r' p K.val) l
    (∀ r' p K, IsFiniteMeasure (raw r' p K).variation) →
    (∀ l, Summable fun i => ampC i l) →
    (∀ l, Summable fun r' => ∑' p, ∑' K, ampW r' p K l) →
    (∀ l r', Summable fun p => ∑' K, ampW r' p K l) →
    (∑ l : NativePositionLocalLabel m, read (nativeSuccessorPairedJetWord c L T a
        (nativePositionLocalWordLabels.colors m l) (nativePositionLocalWordLabels.directions m l)
        (VectorMeasure.dirac
          (0 : (Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ)
          (nativePositionShellTaylorContacts labels geometry trimGeometry
            markedInputDivisor ordinaryOutputDivisor U m l)))) =
      (∑' i : I m, ζ⁻¹ ^ (labels.degree m i/2) *
        (nativePositionCarryTrim labels i).contactReadT c L T r hr a (labels.colors m i) read
          (d m ^ (labels.degree m i/2) • U m i)) +
      ∑' r' : ℕ, ∑' p : NativePositionShellTuple I m r',
        ∑ K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
            (fun i => labels.colors _ (p i)) // 0 < K.pairs},
          ζ⁻¹ ^ (K.val.degree/2) *
            (K.val.trim (fun i => labels.directions _ (p i))
              (nativePositionSourceDegree_le m)).contactReadT c L T r hr a K.val.colors read
                (raw r' p K.val) := by
  classical
  intro read trimGeometry d ζ raw ampC ampW hRaw hSC hSR hSP
  let ρ (l : NativePositionLocalLabel m) : ℂ := (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead
    c L T a read (nativePositionLocalWordLabels.colors m l)
    (fun i => (nativePositionLocalWordLabels.directions m l i).map ![(1,0),(0,1)]) 0
  have hρ (l : NativePositionLocalLabel m) (b : ℂ) :
      read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalWordLabels.colors m l)
        (nativePositionLocalWordLabels.directions m l)
        (VectorMeasure.dirac
          (0 : (Fin (nativePositionLocalWordLabels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) b)) =
        ρ l * b :=
    nativePositionLocalAtom_coord c L T a u hNeutral m l b
  have hTC (l : NativePositionLocalLabel m) :
      nativePositionShellTaylorContacts labels geometry trimGeometry markedInputDivisor
        ordinaryOutputDivisor U m l = (∑' i, ampC i l) + ∑' r', ∑' p, ∑' K, ampW r' p K l := rfl
  -- each row's atoms restore its own contact
  have hRow {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m.val dirs)
      (β : Fin f → Bool × Bool) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure V.variation] :
      ∑ l, ρ l * nativePositionContactAmplitude trim trimGeometry β ζ V l =
        ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V := by
    rw [← nativePositionContactAtomRead_eq_contactReadT trim c L T r hr a u hNeutral β ζ V,
      nativePositionContactAtomRead_eq trim c L T a _ u hNeutral β ζ V]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact mul_assoc _ _ _
  simp only [hρ, hTC, mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun l _ => (hSC l).mul_left (ρ l))]
    refine tsum_congr fun i => ?_
    exact hRow _ _ _
  · rw [Finset.sum_congr rfl fun l _ => (tsum_mul_left (a := ρ l)).symm,
      ← Summable.tsum_finsetSum (fun l _ => (hSR l).mul_left (ρ l))]
    refine tsum_congr fun r' => ?_
    rw [Finset.sum_congr rfl fun l _ => (tsum_mul_left (a := ρ l)).symm,
      ← Summable.tsum_finsetSum (fun l _ => (hSP l r').mul_left (ρ l))]
    refine tsum_congr fun p => ?_
    simp_rw [tsum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    have := hRaw r' p K.val
    exact hRow _ _ _

end TiltedIsing.Impl.Reference.Packet7R1
