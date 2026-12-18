-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRestoredInversion
public import TiltedIsing.Impl.Reference.LatticeContactLimit
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedTrimmedRowsInversion
import Mathlib.Tactic

/-! # Engineering budget of the compensated grouped plane contacts -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 MeasureTheory

/-- The compensated contact mass in the grouped winding estimate is the
signed quartic and the four signed slopes in receiving units. Both weights
are independent of depth. -/
theorem finiteWindowAuxiliaryPlaneContactBudget_eq_quartic_add_slopes
    (w : Window) (g ρ : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    let R := ((2 : ℝ)^j)⁻¹
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let q : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    let A (l : NativePositionLocalLabel 0) :=
      (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U l p) -
        finiteWindowKineticContacts z' 0 l
    (∀ p : Σ r, FiniteWindowGroupedCutIndex r,
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      PlaneFlavourNeutral w.D K.colors ∨
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) U p.2 = 0) →
    (∀ χ : Bool, A (.inl (nativePositionLocalPairColors χ, none)) = 0) →
    (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2)
      (nativePositionLocalWordLabels.directions 0 l)) * ‖A l‖ₑ) =
      ENNReal.ofReal (ρ^4) * ‖A q‖ₑ +
        ENNReal.ofReal (ρ^2) * ∑ p : Bool × Fin 2, ‖A (nativePositionKineticLabel p.1 p.2)‖ₑ := by
  classical
  intro R z z' q A hNeutral hBare
  let s := R/2
  have hs : 0 < s := half_pos (inv_pos.mpr (pow_pos zero_lt_two _))
  let weight (l : NativePositionLocalLabel 0) :=
    ENNReal.ofReal (nativeJetContactWeight 0 ρ s (nativePositionLocalWordLabels.directions 0 l))
  let labels (p : Bool × Fin 2) := nativePositionKineticLabel p.1 p.2
  let K := Finset.univ.image labels
  let F (l : NativePositionLocalLabel 0) := weight l * ‖A l‖ₑ
  have hq : q ∉ K := by
    intro h
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
    dsimp only [labels, q, nativePositionKineticLabel] at hp
    exact Sum.inl_ne_inr hp
  have hS (χ : Bool) (ax : Fin 2) : labels (χ,ax) ∈ K :=
    Finset.mem_image_of_mem labels (Finset.mem_univ (χ,ax))
  have hZero (l : NativePositionLocalLabel 0) (hl : l ∉ insert q K) : A l = 0 := by
    by_cases hBareLabel : ∃ χ, l = .inl (nativePositionLocalPairColors χ, none)
    · obtain ⟨χ,rfl⟩ := hBareLabel
      exact hBare χ
    apply finiteWindowAuxiliaryPlaneContact_sub_kinetic_eq_zero_of_noncanonical w g j U l hNeutral
    · intro χ ax hEq
      cases ax with
      | none => exact hBareLabel ⟨χ,hEq⟩
      | some a => exact hl (Finset.mem_insert_of_mem (hEq ▸ hS χ a))
    · exact fun h => hl (h ▸ Finset.mem_insert_self q K)
  have hqWeight : weight q = ENNReal.ofReal (ρ^4) := by
    change ENNReal.ofReal (nativeJetContactWeight 0 ρ s (fun _ : Fin 4 => [])) = _
    unfold nativeJetContactWeight
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
    rw [show (Real.sqrt s)^4 = s^2 by
        rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hs.le],
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hs.ne'), max_eq_right (by positivity)]
  have hSlopeWeight (p : Bool × Fin 2) : weight (labels p) = ENNReal.ofReal (ρ^2) := by
    change ENNReal.ofReal (nativeJetContactWeight 0 ρ s
      (nativePositionQuadraticContactDirs (some (1,p.2)))) = _
    have hOrd : ordinaryJetOrder (nativePositionQuadraticContactDirs (some (1,p.2))) = 1 := by
      simp [ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
    rw [nativeJetContactWeight, hOrd, add_zero, pow_one, Real.sq_sqrt hs.le,
      mul_assoc, ← pow_two, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs.ne'),
      max_eq_right (sq_nonneg ρ)]
  change (∑ l, F l) = _
  rw [← Finset.sum_subset (Finset.subset_univ (insert q K))
    (fun l _ hl => by simp [F, hZero l hl]), Finset.sum_insert hq]
  change weight q * ‖A q‖ₑ + (∑ l ∈ K, F l) = _
  dsimp only [K]
  rw [hqWeight, Finset.sum_image (fun _ _ _ _ h => kineticLabel_injective h), Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => by dsimp only [F]; rw [hSlopeWeight])

/-- Weighted neutral plane words with the incoming inversion phases
supply the support assumptions in the signed contact budget. -/
theorem selected_auxiliaryPlaneContactBudget_eq_quartic_add_slopes_of_weightedWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ)
      (hL : 0 < L) (M j : ℕ) (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ U : SelectedPlaneWords,
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let R := ((2 : ℝ)^j)⁻¹
      let z := zAt w g j
      let z' := zAt w g (j+1)
      let row (v : SelectedScalarInputWord) := U v.1.val 0 v.2 Fin.elim0
      let A (l : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+z') j U l p) -
          finiteWindowKineticContacts z' 0 l
      ‖z‖ ≤ 1/4 →
      (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ v.2) ∨ row v = 0) →
      (∀ v, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(row v).variation) < ⊤) →
      (∀ v, (row v).map Neg.neg =
        (∏ k, nativePositionInversionSign (v.2 k).1 (selectedPlaneDirections (v.2 k))) • row v) →
      (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2)
        (nativePositionLocalWordLabels.directions 0 l)) * ‖A l‖ₑ) =
        ENNReal.ofReal (ρ^4) * ‖A (.inr nativePositionLocalQuarticColors)‖ₑ +
          ENNReal.ofReal (ρ^2) * ∑ p : Bool × Fin 2, ‖A (nativePositionKineticLabel p.1 p.2)‖ₑ := by
  obtain ⟨κn, hκn, hNeutral⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  obtain ⟨κa, hκa, hAtoms⟩ := selected_auxiliaryPlaneContactAtoms_map_inversion_of_weightedWords P
  refine ⟨min κn κa, lt_min hκn hκa, ?_⟩
  intro i g L hL M j κ ρ hκ hκ₀ U D w R z z' row A hz hWordNeutral hPrice hInv
  apply finiteWindowAuxiliaryPlaneContactBudget_eq_quartic_add_slopes w g ρ j U
  · exact hNeutral i g L hL M j κ hκ (hκ₀.trans (min_le_left ..)) U hz hWordNeutral hPrice
  · intro χ
    let l : NativePositionLocalLabel 0 := .inl (nativePositionLocalPairColors χ, none)
    let atom : VM 2 0 := VectorMeasure.dirac 0 (A l)
    have hAtom := hAtoms i g L hL M j κ hκ (hκ₀.trans (min_le_right ..)) U hz
      hWordNeutral hPrice hInv l
    change atom.map Neg.neg =
      (∏ k : Fin 2, nativePositionInversionSign (nativePositionLocalPairColors χ k) []) • atom at hAtom
    have hPhase : (∏ k : Fin 2, nativePositionInversionSign (nativePositionLocalPairColors χ k) [])
        = -1 := by
      simp [Fin.prod_univ_two, nativePositionInversionSign, nativePositionLocalPairColors]
    rw [hPhase] at hAtom
    have h := congrArg (fun μ : VM 2 0 => μ Set.univ) hAtom
    change (atom.map Neg.neg) Set.univ = ((-1 : ℂ) • atom) Set.univ at h
    rw [VectorMeasure.map_apply _ measurable_neg MeasurableSet.univ, Set.preimage_univ,
      smul_apply] at h
    have hVal : A l = -A l := by simpa [atom] using h
    change A l = 0
    linear_combination hVal / 2

/-- The signed slope symmetries extend the canonical kinetic cancellation
to both axes and both chiralities at the same outgoing window ratio. -/
theorem finiteWindowAuxiliaryPlaneSlopes_eq_kinetic_of_symmetries
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    let z' := zAt w g (j+1)
    let B (χ : Bool) (ax : Fin 2) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) (1+z') j U
        (nativePositionKineticLabel χ ax) p
    B true 1 = finiteWindowKineticContacts z' 0 (nativePositionKineticLabel true 1) →
    (∀ χ : Bool, B χ 0 = (-Complex.I * (if χ then 1 else -1)) * B χ 1) →
    B false 1 = -B true 1 →
    ∀ (χ : Bool) (ax : Fin 2), B χ ax = finiteWindowKineticContacts z' 0 (nativePositionKineticLabel χ ax) := by
  intro z' B hCanonical hRotate hReflect χ ax
  let k := (1+z')⁻¹ * z'
  have hStencil (χ : Bool) (a : Fin 2) :
      finiteWindowKineticContacts z' 0 (nativePositionKineticLabel χ a) =
        k * (if a = 0 then 1 else Complex.I * (if χ then 1 else -1)) := by
    cases χ <;> by_cases ha : a = 0 <;>
      simp [k, finiteWindowKineticContacts, nativePositionKineticLabel, nativePositionLocalPairColors, ha]
  have hOne (χ : Bool) : B χ 1 = k * (Complex.I * (if χ then 1 else -1)) := by
    have hTrue : B true 1 = k * Complex.I := by simpa using hCanonical.trans (hStencil true 1)
    cases χ
    · rw [hReflect, hTrue]
      simp only [Bool.false_eq_true, ite_false, mul_neg, mul_one]
    · simpa only [ite_true, mul_one] using hTrue
  have hZero : finiteWindowKineticContacts z' 0 (nativePositionKineticLabel χ 0) = k := by
    simpa using hStencil χ 0
  fin_cases ax
  · change B χ 0 = finiteWindowKineticContacts z' 0 (nativePositionKineticLabel χ 0)
    rw [hRotate, hOne, hZero]
    cases χ <;> simp only [Bool.false_eq_true, ite_false, ite_true, mul_neg, mul_one] <;>
      linear_combination -k * Complex.I_sq
  · simpa using (hOne χ).trans (hStencil χ 1).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
