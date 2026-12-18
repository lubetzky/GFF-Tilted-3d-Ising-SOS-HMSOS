-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticMesh
public import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import all TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import all TiltedIsing.Impl.Reference.PositionQuadraticTaylorContact
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Classification of the grouped ordinary plane contacts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1
open PlaneContract

/-- The diagonal quadratic labels and canonical quartic determine the
full signed grouped contact block on flavour-neutral plane cuts. -/
theorem finiteWindowGroupedPlaneContacts_eq_prescribed_of_diagonal_and_quartic
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords) :
    let cut (p : Σ r, FiniteWindowGroupedCutIndex r) := finiteWindowGroupedCut p.2.1 p.2.2
    let ν (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U p.2
    let term (p : Σ r, FiniteWindowGroupedCutIndex r) (lab : NativePositionLocalLabel 0) :=
      nativePositionContactAmplitude
        ((cut p).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
          (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP (cut p).colors (nativeDivisor D g (j+1)) (ν p) lab
    let agrees (lab : NativePositionLocalLabel 0) :=
      (∑' p, term p lab) - nativePositionKineticContacts D g (j+1) 0 lab =
        nativePositionPrescribedOrdinaryContacts D g (j+1) lab
    (∀ p, PlaneFlavourNeutral D (cut p).colors ∨ ν p = 0) →
    (∀ (χ : Bool) (axis : Option (Fin 2)),
      agrees (.inl (nativePositionLocalPairColors χ, axis.map fun a => (1,a)))) →
    agrees (.inr nativePositionLocalQuarticColors) →
    ∀ lab, agrees lab := by
  intro cut ν term agrees hNeutral hDiagonal hQuartic lab
  rcases lab with ⟨β,slope⟩ | β
  · have hVanishing
        (h : nativePositionLocalColorIndex (β 1) < nativePositionLocalColorIndex (β 0) ∨
          nativePositionQuadraticContactDirs slope 0 ≠ [] ∨ (β 0 = β 1 ∧ slope = none)) :
        agrees (.inl (β,slope)) := by
      have hZero (p) : term p (.inl (β,slope)) = 0 :=
        quadraticContactAmplitude_eq_zero_of_noncanonical _ _ _ _ _ β slope h
      change (∑' p, term p (.inl (β,slope))) - _ = _
      simp only [hZero, tsum_zero]
      change 0 - _ = 0
      rw [sub_eq_zero]
      rcases slope with _ | ⟨field, axis⟩
      · rfl
      · change 0 = (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0)
        rw [if_neg]
        rintro ⟨rfl, hβ⟩
        rw [hβ] at h
        simp [nativePositionLocalPairColors, nativePositionLocalColorIndex,
          nativePositionQuadraticContactDirs] at h
        exact (Nat.not_lt_of_ge (Nat.le_succ _)) h
    by_cases h : PlaneFlavourNeutral D β
    · rcases nativePositionNeutralQuadraticColors_canonical_or_reversed D β h with hβ | hRev
      · have hDiag (axis : Option (Fin 2)) :
            agrees (.inl (β, axis.map fun a => (1,a))) := by
          have he := hDiagonal (β 0).1 axis
          rw [← hβ] at he
          exact he
        rcases slope with _ | ⟨field, axis⟩
        · exact hDiag none
        · fin_cases field
          · exact hVanishing (Or.inr (Or.inl (by simp [nativePositionQuadraticContactDirs])))
          · exact hDiag (some axis)
      · exact hVanishing (Or.inl hRev)
    · have hZero (p) : term p (.inl (β,slope)) = 0 :=
        quadraticContactAmplitudeP_eq_zero_of_charge _ D _ _ _ β slope (hNeutral p) h
      change (∑' p, term p (.inl (β,slope))) - _ = _
      simp only [hZero, tsum_zero]
      change 0 - _ = 0
      rw [sub_eq_zero]
      rcases slope with _ | ⟨field, axis⟩
      · rfl
      · change 0 = (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0)
        rw [if_neg]
        rintro ⟨_, hβ⟩
        exact h (hβ.symm ▸ planeFlavourNeutral_localPairColors D (β 0).1)
  · by_cases hβ : β = nativePositionLocalQuarticColors
    · simpa only [hβ] using hQuartic
    · have hZero (p) : term p (.inr β) = 0 :=
        finiteWindowQuarticContact_eq_zero_of_noncanonical _ _ _ _ _ β hβ
      change (∑' p, term p (.inr β)) - 0 = nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr β)
      simp only [hZero, tsum_zero, sub_zero, nativePositionPrescribedOrdinaryContacts, ite_eq_right hβ]

/-- Every non-neutral ordinary cut vanishes on the native plane geometry
when the incoming words are neutral and have finite weighted variation. -/
theorem finiteWindowGroupedPlaneCuts_neutral_or_zero_of_weightedWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ → ∀ U : SelectedPlaneWords,
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let row (v : SelectedScalarInputWord) := U v.1.val 0 v.2 Fin.elim0
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ v.2) ∨ row v = 0) →
      (∀ v, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row v).variation) < ⊤) →
      ∀ p : Σ r, FiniteWindowGroupedCutIndex r,
        PlaneFlavourNeutral D (finiteWindowGroupedCut p.2.1 p.2.2).colors ∨
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U p.2 = 0 := by
  classical
  obtain ⟨κ₀, hκ₀, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j κ hκ hκcap U D R row hz hNeutral hPrice p
  obtain ⟨r, v, S⟩ := p
  let K := finiteWindowGroupedCut v S
  let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (v k).2
  let keep : Fin 0 → Σ k : Fin (r+1), Fin 0 := Fin.elim0
  let factor : ℂ := ((r+1 : ℂ)⁻¹)
  change PlaneFlavourNeutral D K.colors ∨
    K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep (fun k => row (v k))
      (fun _ => 1) factor = 0
  by_cases hK : PlaneFlavourNeutral D K.colors
  · exact Or.inl hK
  · right
    by_cases hBlocks : ∀ k, PlaneFlavourNeutral D (Prod.fst ∘ (v k).2)
    · let slots (k : Fin (r+1)) : Nonempty (Fin (v k).1.val ⊕ Fin 0) :=
        ⟨.inl ⟨0,(v k).1.property.2⟩⟩
      have hRowFinite (k : Fin (r+1)) : IsFiniteMeasure (row (v k)).variation := by
        letI := slots k
        constructor
        rw [← lintegral_one]
        exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y))
          |>.trans_lt (hPrice (v k))
      letI : ∀ k : Fin (r+1), IsFiniteMeasure (row (v k)).variation := hRowFinite
      have hMass : PlaneHistoryMass D g j K 0 dirs (fun k => row (v k))
          (factor * (r.factorial : ℂ)⁻¹ * ∏ k : Fin (r+1), (1 : ℂ)^((v k).1.val/2)) :=
        hHistory i g j hz κ hκ hκcap K 0 dirs
          (fun k l => selectedPlaneDirections_length_le_two ((v k).2 l)) slots
          (fun k => row (v k)) _ (fun k => hPrice (v k))
      exact K.coefficient_eq_zero_of_not_neutral D g j hz 0 dirs keep
        (fun k => row (v k)) (fun _ => 1) factor hBlocks hK hMass
    · obtain ⟨k, hk⟩ := not_forall.mp hBlocks
      exact K.coefficient_eq_zero_of_exists_zero D g j 0 dirs keep
        (fun k => row (v k)) (fun _ => 1) factor k ((hNeutral (v k)).resolve_left hk)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
