-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPlacedInversion
public import TiltedIsing.Impl.Reference.PositionShellContacts
import TiltedIsing.Impl.Reference.PlaneSubsetWords
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticMassContact
import Mathlib.Tactic

/-! # Inversion of the untrimmed signed coefficient of a retained subset -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The inversion phase of a field occurrence combines its derivative
parity with the black-field sign. -/
@[expose] def nativePositionInversionSign (β : Bool × Bool) (d : List (Fin 2)) : ℂ :=
  (-1 : ℂ) ^ (d.length + if β.2 then 1 else 0)

/-- The contracted occurrence signs cancel from the input phase, leaving
exactly the phase of the ordered retained fields. -/
theorem NativePositionRetainedSubset.coefficient_map_inversion_atRatio_of_input
    {r : ℕ} {f : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (inputScale : Fin (r + 1) → ℂ) (orderFactor : ℂ) :
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let μ := K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs
      (src := fun _ => 0) Fin.elim0 U inputScale orderFactor
    (∀ i, (U i).map Neg.neg =
      (∏ l, nativePositionInversionSign (β i l) (dirs i l)) • U i) →
    (∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAtRatio D z j K.occurrences K.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2))
        ((referenceUV_coefficientProduct U).variation.prod volume)) →
    μ.map Neg.neg = (∏ l, nativePositionInversionSign (K.colors l) (K.directions dirs l)) • μ := by
  classical
  intro χ ψ μ hU hInt
  let c (i : Fin (r+1)) := ∏ l, nativePositionInversionSign (β i l) (dirs i l)
  let a (i : Fin K.pairs) := (-1 : ℂ) ^ ((dirs (K.pick (.inl i)).1 (K.pick (.inl i)).2).length + 1)
  let b (k : Fin K.pairs) :=
    (-1 : ℂ) ^ (dirs (K.pick (.inr (.inl k))).1 (K.pick (.inr (.inl k))).2).length
  let s := (∏ i, a i) * ∏ k, b k
  let out := ∏ l, nativePositionInversionSign (K.colors l) (K.directions dirs l)
  have hs : s ≠ 0 := by
    unfold s a b
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (by norm_num))
  have hc : (∏ i, c i) = s * out := by
    dsimp only [c]
    rw [← Fintype.prod_sigma', ← Equiv.prod_comp K.pick
      (fun p => nativePositionInversionSign (β p.1 p.2) (dirs p.1 p.2))]
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [nativePositionInversionSign, K.colour_black, K.colour_white, ite_true]
    change (∏ i, a i) * ((∏ k, b k) * out) = s * out
    exact (mul_assoc _ _ _).symm
  let row := fun (H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex) =>
    nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z) K.occurrences K.pick H
      root χ ψ dirs (src := fun _ => 0) (m := 0) Fin.elim0 (.inl ⟨0, K.degree_pos⟩) U
      (orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2))
  have hrow (H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex) :
      (row H).map Neg.neg = out • row H := by
    have h : s • (row H).map Neg.neg = (∏ i, c i) • row H :=
      nativePositionPlacedHistoryRow_map_inversion_atRatio D z j hz K.occurrences K.pick H root
        χ ψ dirs Fin.elim0 (.inl ⟨0, K.degree_pos⟩) U _ c hU (hInt H)
    rw [hc, ← smul_smul s out] at h
    have h' := congrArg (fun ν : VectorMeasure ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) ℂ =>
      s⁻¹ • ν) h
    simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hs, one_smul, one_mul] using h'
  change (VectorMeasure.mapGm Neg.neg) (∑ H, row H) = out • ∑ H, row H
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun H _ => hrow H)

private theorem signedMass_eq_zero_of_map_neg {f : ℕ}
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hInv : μ.map Neg.neg = -μ) : μ Set.univ = 0 := by
  have h := congrArg (fun ν : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ =>
    ν Set.univ) hInv
  change (μ.map Neg.neg) Set.univ = (-μ) Set.univ at h
  rw [VectorMeasure.map_apply _ measurable_neg MeasurableSet.univ, Set.preimage_univ,
    neg_apply] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- The inversion phase of an undifferentiated diagonal pair is odd.
Evaluating on the whole position space therefore kills its signed mass. -/
theorem NativePositionRetainedSubset.barePair_univ_zero_of_inversion
    {r : ℕ} {f : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (μ : VectorMeasure ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hDeg : K.degree = 2) (χ : Bool)
    (hColor : ∀ i : Fin 2, K.colors (Fin.cast hDeg.symm i) = nativePositionLocalPairColors χ i)
    (hDeriv : ∀ i : Fin K.degree, K.directions dirs i = [])
    (hInv : μ.map Neg.neg =
        (∏ l, nativePositionInversionSign (K.colors l) (K.directions dirs l)) • μ) :
    μ Set.univ = 0 := by
  have hPhase : (∏ l, nativePositionInversionSign (K.colors l) (K.directions dirs l)) = -1 := by
    rw [← Equiv.prod_comp (finCongr hDeg.symm)
      (fun l => nativePositionInversionSign (K.colors l) (K.directions dirs l))]
    change (∏ i : Fin 2, nativePositionInversionSign (K.colors (Fin.cast hDeg.symm i))
      (K.directions dirs (Fin.cast hDeg.symm i))) = _
    simp [hColor, hDeriv, Fin.prod_univ_two, nativePositionInversionSign, nativePositionLocalPairColors]
  rw [hPhase, neg_one_smul] at hInv
  exact signedMass_eq_zero_of_map_neg μ hInv

/-- For an undifferentiated two-field row, inversion oddness kills the
plane Taylor mass contact at any outgoing divisor. Rows with existing
derivatives contribute zero to the same bare label. -/
theorem nativePositionQuadraticMassContact_plane_eq_zero_of_inversion
    {dirs : Fin 2 → List (Fin 2)} (tr : NativePositionTrim 2 0 dirs)
    (β γ : Fin 2 → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hInv : ordinaryJetOrder dirs = 0 → μ.map Neg.neg = -μ) :
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP β ζ μ
      (.inl (γ, none)) = 0 := by
  rw [quadraticMassContact_eq]
  split_ifs with hd
  · have hμ := signedMass_eq_zero_of_map_neg μ (hInv hd)
    have hContact : nativePositionQuadraticContact nativePositionTrimGeometryP μ = 0 := by
      change (μ.map (referenceUV_reanchor (.inl 0))) Set.univ = 0
      rw [VectorMeasure.map_apply _ (referenceUV_reanchor_measurable _) MeasurableSet.univ,
        Set.preimage_univ]
      exact hμ
    simp [hContact]
  · rfl

end TiltedIsing.Impl.Reference.Packet7R1
