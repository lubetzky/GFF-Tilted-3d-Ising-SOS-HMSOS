-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthMarginal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceLocalTranslation
import TiltedIsing.Impl.RG.DensityInitialContractions

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- Insert the same diagonal unit on all translates of one edge
orientation at a positive birth shell. -/
@[expose] noncomputable def withTranslatedDiagonalBirth {D : KernelChart}
    (B : Item5PrimitivePrefix D) (k : ℕ) (r : Fin 3) (i : Fin 2) : Item5PrimitivePrefix D :=
  { B with
    initial := 0
    source := fun j e u v => if j = k ∧ e.2 = r ∧ u = i ∧ v = i then 1 else 0 }

private theorem translatedBirth_ordinaryPrefix {D : KernelChart}
    (B : Item5PrimitivePrefix D) (k : ℕ) (r : Fin 3) (i : Fin 2) (j : ℕ) :
    (B.withTranslatedDiagonalBirth k r i).ordinaryPrefix j = B.ordinaryPrefix j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ordinaryPrefix, ordinaryPrefix, ih]
    rfl

/-- On any one edge, the translated schedule gives the same prepared
singleton as the individual unit at that edge. -/
theorem withTranslatedDiagonalBirth_sourcePrepared_singleton {D : KernelChart}
    (B : Item5PrimitivePrefix D) {k : ℕ} (hk : 0 < k)
    (e : CoefficientRgEdge) (i : Fin 2) (j : ℕ) :
    (B.withTranslatedDiagonalBirth k e.2 i).sourcePrepared j [e] =
      (B.withUnitSource k e i i).sourcePrepared j [e] := by
  let X := B.withTranslatedDiagonalBirth k e.2 i
  let Y := B.withUnitSource k e i i
  have hOrd (j : ℕ) : X.sourcePrepared j [] = Y.sourcePrepared j [] := by
    rw [B.withUnitSource_sourcePrepared_nil]
    simp only [sourcePrepared, KernelChart.sourceInput, state, X, translatedBirth_ordinaryPrefix]
    rfl
  have hSource (j : ℕ) : X.source j e = Y.source j e := by
    funext u v
    by_cases hj : j = k <;> simp [X, Y, withTranslatedDiagonalBirth, withUnitSource, hj]
  have hPre (j : ℕ) (h : X.sourcePrefix j (e, []) = Y.sourcePrefix j (e, [])) :
      X.sourcePrepared j [e] = Y.sourcePrepared j [e] := by
    simp only [sourcePrepared, KernelChart.sourceInput, h, hSource]
    rfl
  suffices h : X.sourcePrefix j (e, []) = Y.sourcePrefix j (e, []) from hPre j h
  induction j with
  | zero =>
    change X.initial (e, []) = Y.initial (e, [])
    simp [X, Y, withTranslatedDiagonalBirth, withUnitSource, hk.ne']
    rfl
  | succ j ih =>
    change D.sourceR (j+1) e (orderedField (B.paired j) (X.sourcePrepared j) [e]) =
      D.sourceR (j+1) e (orderedField (B.paired j) (Y.sourcePrepared j) [e])
    simp only [orderedField_singleton_eq_carry_add_marked, hPre j ih, hOrd j]

/-- A diagonal translated birth commutes with joint translation of all
source edges and field positions in the prescribed prefix. -/
theorem withTranslatedDiagonalBirth_sourcePrepared_covariant {D : KernelChart}
    (B : Item5PrimitivePrefix D) (k : ℕ) (r : Fin 3) (i : Fin 2) (j : ℕ) :
    PhysicalT2SourceCovariant D.p ((B.withTranslatedDiagonalBirth k r i).sourcePrepared j) := by
  let X := B.withTranslatedDiagonalBirth k r i
  have hLocal (j : ℕ) (t : Pt) (e : CoefficientRgEdge) (u v : Fin 2) :
      X.source j (physicalT2ShiftEdge t e) u v =
        X.source j e u v * renormalizedLatticeCharacter (D.p u - D.p v) t := by
    change (if j = k ∧ e.2 = r ∧ u = i ∧ v = i then (1 : ℂ) else 0) = _
    by_cases h : j = k ∧ e.2 = r ∧ u = i ∧ v = i
    · obtain ⟨rfl, hr, rfl, rfl⟩ := h
      simp [X, withTranslatedDiagonalBirth, hr, renormalizedLatticeCharacter, sourceMomentumDot]
    · simp [X, withTranslatedDiagonalBirth, h]
  have hStep (j : ℕ) (t : Pt) (e : CoefficientRgEdge) (es : SourceWord)
      (hR : SourceRGRawTranslates D.p t
        (X.sourcePrefix j (physicalT2ShiftEdge t e, es.map (physicalT2ShiftEdge t)))
        (X.sourcePrefix j (e, es))) :
      SourceRGRawTranslates D.p t (X.sourcePrepared j
        ((e :: es).map (physicalT2ShiftEdge t))) (X.sourcePrepared j (e :: es)) := by
    intro n a x
    exact D.sourceInput_positive_translate_of_remainder (X.state j) (X.state j) rfl
      (X.sourcePrefix j) (X.sourcePrefix j) (X.source j) (X.source j)
      (e, es) (physicalT2ShiftEdge t e, es.map (physicalT2ShiftEdge t)) t
      (physicalT2_anchor_shift t e) List.map_eq_nil_iff (hLocal j t e) n a x (hR n a x)
  change PhysicalT2SourceCovariant D.p (X.sourcePrepared j)
  induction j with
  | zero =>
    intro t e
    cases e with
    | nil =>
      intro n a x
      exact (D.input (X.state 0).1 (X.state 0).2).translate n a x t
    | cons e es =>
      exact hStep 0 t e es (by intro n a x; simp [sourcePrefix, X, withTranslatedDiagonalBirth])
  | succ j ih =>
    intro t e
    cases e with
    | nil =>
      intro n a x
      exact (D.input (X.state (j+1)).1 (X.state (j+1)).2).translate n a x t
    | cons e es =>
      have hW := ih.orderedField (X.paired j) t (e :: es)
      apply hStep (j+1) t e es
      cases es with
      | nil => exact physicalT2_sourceR_translate D (j+1) (e := e) hW
      | cons f fs => exact hW

/-- The translated schedule has the canonical zero-transfer marginal
at a positive birth. -/
theorem withTranslatedDiagonalBirth_hasSum_zeroTransfer {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    {k : ℕ} (hk : 0 < k) (r : Fin 3) (i : Fin 2) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    HasSum (fun t : Pt => (B.withTranslatedDiagonalBirth k r i).sourcePrepared
        k [(selectedPatchFourierCoord t, r)] n a x)
      ((jetLocalQuadratic D.p i JetMultiIndex.zero 1).value n a x) := by
  refine (B.withUnitSource_birth_hasSum_zeroTransfer hz k r i n a x).congr_fun fun t => ?_
  rw [B.withTranslatedDiagonalBirth_sourcePrepared_singleton hk
    (selectedPatchFourierCoord t, r) i k]

/-- The signed read of the translated prefix gives the same Item 5
matrix entry at its source edge. -/
theorem withTranslatedDiagonalBirth_bilinearIncrement {D : KernelChart}
    (B : Item5PrimitivePrefix D) {k : ℕ} (hk : 0 < k) (j : ℕ)
    (e : CoefficientRgEdge) (i u v : Fin 2) :
    (B.withTranslatedDiagonalBirth k e.2 i).bilinearIncrement j e u v =
      B.unitMatrix j k e (u,v) (i,i) := by
  let X := B.withTranslatedDiagonalBirth k e.2 i
  let Y := B.withUnitSource k e i i
  have hNil : X.sourcePrepared j [] = Y.sourcePrepared j [] := by
    rw [B.withUnitSource_sourcePrepared_nil]
    simp only [sourcePrepared, KernelChart.sourceInput, state, X, translatedBirth_ordinaryPrefix]
    rfl
  have hRead : X.bilinearRead j e u v = Y.bilinearRead j e u v := by
    unfold bilinearRead
    change sourceBilinearSymbol _ (bilinear e (orderedField (B.paired j) (X.sourcePrepared j) [e]) _) 0 =
      sourceBilinearSymbol _ (bilinear e (orderedField (B.paired j) (Y.sourcePrepared j) [e]) _) 0
    have hSingleton : X.sourcePrepared j [e] = Y.sourcePrepared j [e] :=
      B.withTranslatedDiagonalBirth_sourcePrepared_singleton hk e i j
    simp only [orderedField_singleton_eq_carry_add_marked, hNil, hSingleton]
  have hCarry : X.sourceCarry j e u v = if j = k ∧ u = i ∧ v = i then 1 else 0 := by
    cases j with
    | zero =>
      have hk' : 0 ≠ k := Ne.symm hk.ne'
      simp [sourceCarry, X, withTranslatedDiagonalBirth, sourceBilinearSymbol, bilinear, hk']
    | succ j => simp [sourceCarry, X, withTranslatedDiagonalBirth]
  rw [bilinearIncrement, unitMatrix_apply, hRead, hCarry]
  rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
