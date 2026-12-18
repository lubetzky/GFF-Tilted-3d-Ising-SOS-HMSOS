-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLabelRelative
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCentredFibre
import Mathlib.Tactic

/-! # The signed regular chart coefficients on the actual projected bulk fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- After summing the thin/fat labels the regular signed chart coefficient
is the actual projected bulk fibre. The projection is taken after the
common translation to the first exterior site, with the Taylor factorial,
exterior sign, and boundary character retained (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarLabel_sum_mul_offset_eq_projectedFibre
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (cert : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → RGPlanarPattern)
    (hT : T ∈ A.tori)
    (hsmall : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (a₁ : ι) (r : ℝ) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (sites : ℕ ≃ HexCoord) (value : (Fin (m + 1) → Bool) → Finset (Fin (2 * d)) → ℂ)
    (h : ∀ b, LastModeMovingPlanarLabelCoefficient cert L M (fun j => (p j, b j))
      cut y D a₁ r out sites (value b))
    (hout : Function.Injective out) (hw : D.weights = cut.cutoff.weights)
    (hdet : ∀ b : Fin (m + 1) → Bool, ∀ j, firstTreeCanonicalInputCoefficient cert D.weights (fun _ => 1) (p j, b j) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (p j, b j)).2.2 D.weights).det ≠ 0)
    (U : Finset (Fin (2 * d))) (n : ℕ) (hU : U.card = n + 2) :
    let Γ := rgPeriodLattice T.basis
    let pin : Fin U.card := ⟨0, by omega⟩
    let en : Fin U.card ≃ U :=
      (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
    let gT (j : Fin U.card) := (en j).val
    let colour (j : Fin U.card) := (out (gT j)).2
    let pos (j : Fin U.card) := (out (gT j)).1
    let root := pos pin
    let tail (j : Fin (n + 1)) := pos (finCongr hU.symm j.succ)
    let col := colour ∘ finCongr hU.symm
    let E := lastModeUltravioletRelativeOutputLifts Γ root tail
    let row : TorusFirstStepImageRow Γ n := (col, fun j => tail j - root)
    let offset := ∏ j, torusFirstStepImageTwist T y n col j (E ⟨0, rfl⟩ j)
    let phase := ∏ j, torusFirstStepImageVertexPhase y (infraredTorusImageEquiv Γ (pos j, 0), colour j)
    let sign := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (gT j) 1))
    let rootRep := infraredTorusImageEquiv Γ (root, 0)
    let P v := torusFirstTrees_projectPlanarPattern T (firstBulkTranslatePattern (-rootRep) (p v))
      (lastMode_bulkTranslatePattern_quotient_inj (-rootRep) (p v) (hi v))
    let projected : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      ⟨m, fun v => .inl (P v)⟩
    let f := lastMode_movingBulkRowTerm cert L M D a₁ r sites T y n row
    (Summable fun x => ‖f x‖) →
    offset * (∑ b, value b U) =
      (phase⁻¹ * sign * ((m + 1).factorial : ℂ)) *
        ∑' x : (Fin (n + 1) → Γ) ×
            {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
              ∃ h, torusFirstStepCanonicalTupleProject T i h = projected},
          f (x.1, x.2.val) := by
  intro Γ pin en gT colour pos root tail col E row offset phase sign rootRep P projected f hsum
  rw [lastMode_movingPhysicalBulkFibre_eq_sum_labelled_of_summable cert L M sites D a₁ r
    T hT y n row p (-rootRep) hsmall hi hsum,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact LastModeMovingPlanarLabelCoefficient.mul_offset_eq_bulkRow cert L M (fun j => (p j, b j))
    cut y D a₁ r out sites (value b) (h b) hout hw (hdet b) U n hU

end TiltedIsing.Impl.Transfer
