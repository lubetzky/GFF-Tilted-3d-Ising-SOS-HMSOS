-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedPositiveRead
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseBridge
import TiltedIsing.Impl.Reference.PositionSubsetPairing
import TiltedIsing.Impl.Reference.PlaneVectorFubini

/-! # The root-frame coefficient readout for a mixed tuple -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Grassmann

/-- The directed tuple with the direction in slot zero is read by the
positive balanced root-frame coefficients, with one logarithmic factorial. -/
theorem stagedMixedTuple_coord_eq_retainedCoefficients_zero
    (w : Window) (g : ℝ) (j : ℕ) {r : ℕ}
    (t₀ : StagedTerm w) (ts : Fin r → StagedTerm w)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let tt : Fin (r+1) → StagedTerm w := Fin.cons t₀ ts
    letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
      ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let G := stagedRootFrameGeometry (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L)
    let ν (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β)) :=
      K.coefficient G 0 (fun i => (tt i).dirs) (src := fun _ => 0) Fin.elim0
        (fun i => (tt i).kernel) (fun _ => 1) ((r+1 : ℂ)⁻¹ * ∏ i, (tt i).coeff)
    ∀ hfin : ∀ K, IsFiniteMeasure (ν K).variation,
      stagedMixedTuple w g j 0 t₀.value (fun i => (ts i).ordinaryValue) u =
        ∑' K, (stagedRetainedTerm tt K (ν K) (hfin K)).value u := by
  classical
  intro tt G ν hfin
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let f (i : Fin (r+1)) := (tt i).f
  let β (i : Fin (r+1)) := (tt i).β
  let dirs (i : Fin (r+1)) := (tt i).dirs
  let U (i : Fin (r+1)) := (tt i).kernel
  let : ∀ i, IsFiniteMeasure (U i).variation := fun i => (tt i).finite_variation
  let Valid := {S : ∀ i, Finset (Fin (f i)) //
    0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
  let Ktype := NativePositionRetainedSubset f β
  let E : Valid ≃ Ktype :=
    { toFun := nativePositionRetainedSubsetOfSlots (fun i => (tt i).even_f) β
      invFun := fun K => ⟨K.slots, K.positive, K.balanced⟩
      left_inv := fun _ => rfl
      right_inv := fun K => by cases K; rfl }
  let : Finite Ktype := finite_retainedSubset f β
  letI : Fintype Ktype := Fintype.ofFinite _
  let a := stagedFieldUnit w
  let c := packet7InitialRadius w.D
  let T := stagedTorus w
  let scale : ℂ := ((r+1).factorial : ℂ)⁻¹
  let coeff : ℂ := ∏ i, (tt i).coeff
  let read := (basis (irDim c w.L)).coord u
  let F (K : Ktype) (x : Pos K.degree 0) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a read
      K.colors (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
  let χ (K : Ktype) (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (K : Ktype) (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let Hist (K : Ktype) := JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex
  let row (K : Ktype) (H : Hist K) :=
    nativePositionPlacedHistoryRow G K.occurrences K.pick H 0 (χ K) (ψ K) dirs
      Fin.elim0 (.inl ⟨0, K.degree_pos⟩) U 1
  have hBounds (K : Ktype) : Measurable (F K) ∧ ∃ B : ℝ, ∀ y, ‖F K y‖ ≤ B := by
    obtain ⟨hm, B, hb⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a read
      K.colors (fun l => (K.directions dirs l).map ![(1,0),(0,1)])
    exact ⟨hm.comp (Measurable.of_eval fun _ => measurable_pi_apply _), B, fun y => hb (y ∘ Sum.inl)⟩
  have hRows (K : Ktype) (H : Hist K) : IsFiniteMeasure (row K H).variation := by
    obtain ⟨hm, B, hb⟩ := hBounds K
    exact (stagedRootFramePlacedHistory_pair_eq_iteratedIntegral w g j
      K.occurrences K.pick H 0 (χ K) (ψ K) dirs Fin.elim0 (.inl ⟨0, K.degree_pos⟩) U 1
        (F K) hm B hb).1
  have hScale : ((r+1 : ℂ)⁻¹ * coeff) * (r.factorial : ℂ)⁻¹ = coeff * scale := by
    dsimp only [scale]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
    ring
  have hCoeff (K : Ktype) :
      (stagedRetainedTerm tt K (ν K) (hfin K)).value u = coeff *
        (scale * ∑ H : Hist K, ∫ᵛ x, F K x ∂[ContinuousLinearMap.mul ℝ ℂ; row K H]) := by
    obtain ⟨hm, B, hb⟩ := hBounds K
    have h := K.coefficient_pair_eq_historySum_of_finiteRows G 0 dirs Fin.elim0 U
      (fun _ => 1) ((r+1 : ℂ)⁻¹ * coeff) (F K) hm B hb (hRows K)
    change 1 * (∫ᵛ x, F K x ∂[ContinuousLinearMap.mul ℝ ℂ; ν K]) = _
    rw [one_mul]
    simpa only [ν, one_pow, Finset.prod_const_one, mul_one, hScale, mul_assoc, row, Hist, χ, ψ] using h
  have hWeighted (K : Ktype) (H : Hist K) :
      (∫ᵛ x, nativeOrdinaryLabelledRetainedRead c w.L T a (scale • read)
        K.colors (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (x ∘ Sum.inl)
          ∂[ContinuousLinearMap.mul ℝ ℂ; row K H]) =
      scale * ∫ᵛ x, F K x ∂[ContinuousLinearMap.mul ℝ ℂ; row K H] := by
    let : IsFiniteMeasure (row K H).variation := hRows K H
    obtain ⟨hm, B, hb⟩ := hBounds K
    have hi : (row K H).Integrable (F K) :=
      Integrable.of_bound hm.aestronglyMeasurable B (.of_forall hb)
    exact vectorIntegral_const_mul (row K H) scale (F K) hm hi
  have hRead := stagedCumulantTest_mixed_cons_eq_positiveHistories w g j t₀ ts u hu
  dsimp only at hRead
  unfold stagedMixedTuple
  rw [Fin.insertNth_zero']
  rw [tsum_fintype, hRead]
  simp_rw [hCoeff]
  rw [← Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv E _ _ fun S => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => hWeighted (E S) H

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
