-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedBareContactInversion
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedTrimmedRowsInversion
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryMass
import TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Inversion of the grouped plane contact atoms -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 MeasureTheory
open scoped ENNReal

/-- The actual restored contact atoms have the inversion phase of their
ordered local labels. Inversion cancels the bare diagonal terms, and
neutrality restricts the remaining support to slopes and the quartic. -/
theorem finiteWindowAuxiliaryPlaneContactAtoms_map_inversion_of_neutral_and_bareCuts
    (w : Window) (g : ℝ) (j : ℕ) (V : SelectedPlaneWords) :
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let K (p : Σ r, FiniteWindowGroupedCutIndex r) := finiteWindowGroupedCut p.2.1 p.2.2
    let ν (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) V p.2
    let term := finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j V
    let a (lab : NativePositionLocalLabel 0) :=
      (∑' p, term lab p) - finiteWindowKineticContacts z' 0 lab
    (∀ p, PlaneFlavourNeutral w.D (K p).colors ∨ ν p = 0) →
    (∀ χ p, term (.inl (nativePositionLocalPairColors χ, none)) p = 0) →
    ∀ lab : NativePositionLocalLabel 0,
      let ℓ := nativePositionLocalWordLabels
      let atom := nativePositionContactAtoms ℓ
        (fun m => Fin.cases a (fun _ _ => 0) m) 0 lab
      atom.map Neg.neg =
        (∏ k, nativePositionInversionSign (ℓ.colors 0 lab k) (ℓ.directions 0 lab k)) • atom := by
  intro z z' K ν term a hNeutral hBare lab ℓ atom
  apply nativePositionContactAtoms_inversion_of_amplitude
  change (∏ k, nativePositionInversionSign (ℓ.colors 0 lab k) (ℓ.directions 0 lab k)) *
    a lab = a lab
  by_cases hDiag : ∃ (χ : Bool) (ax : Option (Fin 2)),
      lab = .inl (nativePositionLocalPairColors χ, ax.map fun b => (1,b))
  · obtain ⟨χ,ax,rfl⟩ := hDiag
    cases ax with
    | none =>
      have h : a (.inl (nativePositionLocalPairColors χ, none)) = 0 := by
        change (∑' p, term (.inl (nativePositionLocalPairColors χ, none)) p) - 0 = 0
        simp only [hBare, tsum_zero, sub_zero]
      change _ * a (.inl (nativePositionLocalPairColors χ, none)) =
        a (.inl (nativePositionLocalPairColors χ, none))
      rw [h, mul_zero]
    | some ax =>
      change (∏ k : Fin 2, nativePositionInversionSign (nativePositionLocalPairColors χ k)
        (nativePositionQuadraticContactDirs (some (1,ax)) k)) * _ = _
      simp [Fin.prod_univ_two, nativePositionInversionSign, nativePositionLocalPairColors,
        nativePositionQuadraticContactDirs]
  · by_cases hQuartic : lab = .inr nativePositionLocalQuarticColors
    · subst lab
      change (∏ k : Fin 4, nativePositionInversionSign (nativePositionLocalQuarticColors k) []) *
        _ = _
      norm_num [Fin.prod_univ_succ, nativePositionInversionSign, nativePositionLocalQuarticColors]
    · have h : a lab = 0 :=
        finiteWindowAuxiliaryPlaneContact_sub_kinetic_eq_zero_of_noncanonical w g j V lab
          hNeutral (fun χ ax h => hDiag ⟨χ,ax,h⟩) hQuartic
      rw [h, mul_zero]

/-- On the selected charts, weighted incoming words supply both the
neutrality and the history integrability needed to propagate inversion
to the actual restored plane contact atoms. -/
theorem selected_auxiliaryPlaneContactAtoms_map_inversion_of_weightedWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ)
      (hL : 0 < L) (M j : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ V : SelectedPlaneWords,
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let z := zAt w g j
      let z' := zAt w g (j+1)
      let R := ((2 : ℝ)^j)⁻¹
      let row (v : SelectedScalarInputWord) := V v.1.val 0 v.2 Fin.elim0
      ‖z‖ ≤ 1/4 →
      (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ v.2) ∨ row v = 0) →
      (∀ v, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row v).variation) < ⊤) →
      (∀ v, (row v).map Neg.neg =
        (∏ k, nativePositionInversionSign (v.2 k).1 (selectedPlaneDirections (v.2 k))) • row v) →
      ∀ lab : NativePositionLocalLabel 0,
        let ℓ := nativePositionLocalWordLabels
        let a (l : NativePositionLocalLabel 0) :=
          (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+z') j V l p) -
            finiteWindowKineticContacts z' 0 l
        let atom := nativePositionContactAtoms ℓ (fun m => Fin.cases a (fun _ _ => 0) m) 0 lab
        atom.map Neg.neg =
          (∏ k, nativePositionInversionSign (ℓ.colors 0 lab k) (ℓ.directions 0 lab k)) • atom := by
  obtain ⟨κn, hκn, hNeutral⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  obtain ⟨κi, hκi, hHistory⟩ := selectedPositionPlaneHistoryAtRatio_integrable P
  refine ⟨min κn κi, lt_min hκn hκi, ?_⟩
  intro i g L hL M j κ hκ hκ₀ V D w z z' R row hz hWordNeutral hPrice hInv lab
  apply finiteWindowAuxiliaryPlaneContactAtoms_map_inversion_of_neutral_and_bareCuts w g j V
  · exact hNeutral i g L hL M j κ hκ (hκ₀.trans (min_le_left ..)) V hz hWordNeutral hPrice
  · intro χ p
    let (k : Fin (p.1+1)) : Nonempty (Fin (p.2.1 k).1.val ⊕ Fin 0) :=
      ⟨.inl ⟨0,(p.2.1 k).1.property.2⟩⟩
    have hFin (k : Fin (p.1+1)) : IsFiniteMeasure (row (p.2.1 k)).variation := ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y))
        |>.trans_lt (hPrice (p.2.1 k))⟩
    apply finiteWindowGroupedPlaneOrdinaryContact_bareDiagonal_eq_zero_of_inversion D z (1+z') j
      (hz.trans (by norm_num)) V p χ
    · exact hFin
    · exact fun k => hInv (p.2.1 k)
    · have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
        have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
        rw [add_eq_left] at h
        rw [h, norm_zero]
        norm_num
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
      intro H
      have h := hHistory i 0 j z hFree hz κ hκ (hκ₀.trans (min_le_right ..)) K dirs
        (fun k t => selectedPlaneDirections_length_le_two ((p.2.1 k).2 t))
        (fun k => (p.2.1 k).1.property.2) 0 (fun k => row (p.2.1 k)) 1
        (fun k => hPrice (p.2.1 k)) H
      simpa only [one_mul, volume_pi] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
