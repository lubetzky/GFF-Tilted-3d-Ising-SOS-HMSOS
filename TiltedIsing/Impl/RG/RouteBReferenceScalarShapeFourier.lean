-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLocalizedReadout
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Fourier tests of the selected signed scalar shapes -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open GMT20Parameters

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The scalar displacement test is the conserving plane test with the
first source assigned the physical momentum in cycles and the second
assigned its negative. -/
theorem routeB_scalarRetainedTest_eq_forwardPhase
    (D : AdaptedInfraredCutoffData) (q : Pl) (x : Pos 0 2) :
    let p : Pl := (2 * Real.pi)⁻¹ • q
    planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
      (Sum.elim Fin.elim0 ![p, -p]) x =
      packet8ForwardPhase q (displacement D x) := by
  intro p
  let P := packet7C3Parameters D
  let s := packet7InitialRadius D / 2
  let e := planeLatticeEquiv P (planeHalf_pos D)
  have he (y : ℝ × ℝ) : e y = physical D y := by
    apply referencePairCoordinates.injective
    rw [pair_planeLatticeEquiv]
    change P.chartInvTranspose (s⁻¹ • y) = P.chartInvTranspose (s⁻¹ • y)
    rfl
  unfold planeRetainedTest
  rw [Fintype.prod_sum_type, Fintype.prod_empty, one_mul, Fin.prod_univ_two, ← Complex.exp_add]
  simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [planeLinePairing_apply, planeLinePairing_apply]
  change Complex.exp (((-2 * Real.pi * inner ℝ p (e (x (.inr 0))) : ℝ) : ℂ) * Complex.I +
    ((-2 * Real.pi * inner ℝ (-p) (e (x (.inr 1))) : ℝ) : ℂ) * Complex.I) = _
  rw [he, he, inner_neg_left]
  unfold packet8ForwardPhase displacement
  rw [map_sub, inner_sub_right]
  have hp (z : Pl) : -2 * Real.pi * inner ℝ p z = -(inner ℝ q z) := by
    rw [real_inner_smul_left]
    change -2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ q z) = _
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, neg_mul, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [hp, show -2 * Real.pi * -inner ℝ p (physical D (x (.inr 1))) =
    -(-2 * Real.pi * inner ℝ p (physical D (x (.inr 1)))) by ring, hp]
  congr 1
  push_cast
  ring

private theorem routeB_scalarShape_vertices (d : SelectedP180ScalarShape) :
    (∀ k, (selectedPlaneOccurrenceFamily d).blackVertex k = (d.pick (.inl k)).1) ∧
    (∀ k, (selectedPlaneOccurrenceFamily d).whiteVertex k = (d.pick (.inr (.inl k))).1) := by
  let A := selectedPlaneOccurrenceFamily d
  change (∀ k, A.blackVertex k = _) ∧ (∀ k, A.whiteVertex k = _)
  have hOuter (l : Fin (d.q + d.q)) :
      (finSumFinEquiv (m := d.q + d.q) (n := 0)).symm l = Sum.inl l :=
    finSumFinEquiv_symm_apply_castAdd (n := 0) l
  have hb (k : Fin d.q) : A.blackVertex k = (d.pick (.inl k)).1 := by
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.blackVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum,
      hOuter]
  have hw (k : Fin d.q) : A.whiteVertex k = (d.pick (.inr (.inl k))).1 := by
    have hk : k.addNat d.q = Fin.natAdd d.q k := by
      ext
      simp only [Fin.val_addNat, Fin.val_natAdd]
      omega
    have hsplit : finSumFinEquiv.symm (k.addNat d.q) = (Sum.inr k : Fin d.q ⊕ Fin d.q) := by
      rw [hk]
      exact finSumFinEquiv_symm_apply_natAdd k
    simp [A, selectedPlaneOccurrenceFamily, GaussianOccurrenceFamily.whiteVertex,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputEnum]
    simp only [hOuter, Sum.map_inl, hsplit, Equiv.sumAssoc_apply_inl_inr]
  exact ⟨hb, hw⟩

/-- The tested signed row of a scalar shape is the sum of the routed
plane matching values at the same neutral source momenta. -/
theorem routeB_scalarShapeFourier_of_historyIntegrability
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (d : SelectedP180ScalarShape) (U : SelectedPlaneWords) (col : Colour)
    [∀ i, IsFiniteMeasure (selectedPlaneVertexInput d U col i).variation] (q : Pl) :
    let A := selectedPlaneOccurrenceFamily d
    let χ := selectedPlaneBlackColour d
    let ψ := selectedPlaneWhiteColour d
    let dirs i k := selectedPlaneDirections (d.legs i k)
    let V := selectedPlaneVertexInput d U col
    let factor := selectedPlaneOccurrenceFactor d
    let p : Pl := (2 * Real.pi)⁻¹ • q
    let κ : Fin 0 ⊕ Fin 2 → Pl := Sum.elim Fin.elim0 ![p,-p]
    (∀ H : SelectedP180WickOccurrence d,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j A d.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    (∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[Bmul; selectedPlaneOccurrenceRow d D g j U col (.inr 1)]) =
      factor * (A.wickSign * ∑ σ, planeRoutedReadoutTerm D g j A d.pick 0 χ ψ dirs
        d.sourceSlots V κ σ) := by
  intro A χ ψ dirs V factor p κ hInt
  obtain ⟨hb, hw⟩ := routeB_scalarShape_vertices d
  have hκ : ∑ k, κ k = 0 := by
    simp [κ, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hPhase (x : Pos 0 2) :=
    routeB_scalarRetainedTest_eq_forwardPhase D q x
  simp only [← hPhase]
  exact planeHistoryRowSum_fourier_readout_of_integrable D g j hz A d.pick 0
    (fun k => (hb k).symm) (fun k => (hw k).symm) χ ψ dirs d.sourceSlots
    (.inr 1) V factor (fun H => by simpa only [one_mul] using hInt H) κ hκ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
