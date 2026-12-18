-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedContactPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryStateKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneBudgetStep
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout

/-! # Signed forcing and the residual local price on grouped plane cuts -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- At positive depth the common relevant rows remove the pairless
contribution to the signed difference of the undivided Taylor reads. -/
theorem finiteWindowGroupedPlaneContact_tsum_sub_le_of_commonRelevant
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U V : SelectedPlaneWords)
    (lab : NativePositionLocalLabel 0)
    (hFin : ∀ l : SelectedScalarInputWord, IsFiniteMeasure (U l.1.val 0 l.2 Fin.elim0).variation)
    (hRelevant : ∀ l : SelectedScalarInputWord,
      ¬ 3 ≤ l.1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ l.2) →
        U l.1.val 0 l.2 Fin.elim0 = V l.1.val 0 l.2 Fin.elim0) :
    let A := finiteWindowGroupedPlaneOrdinaryContact D z 1 j U lab
    let B := finiteWindowGroupedPlaneOrdinaryContact D z 1 j V lab
    Summable A → Summable B →
    ‖(∑' p, A p) - (∑' p, B p)‖ₑ ≤
      ∑' r : ℕ, ∑' p : Fin (r+1) → SelectedScalarInputWord,
        ∑' b : {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs},
          ‖A ⟨r,p,b.val⟩ - B ⟨r,p,b.val⟩‖ₑ := by
  classical
  intro A B hA hB
  rw [← hA.tsum_sub hB]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun r => ?_
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun p => ?_
  refine le_of_eq (tsum_subtype_eq_of_support_subset ?_).symm
  intro l hl
  by_contra h
  have hz : (finiteWindowGroupedCut p l).pairs = 0 := Nat.eq_zero_of_not_pos h
  have hEq : A ⟨r,p,l⟩ = B ⟨r,p,l⟩ := by
    cases r with
    | zero =>
      exact finiteWindowGroupedPlaneContact_pairless_eq_of_commonRelevant D z 1 j U V ⟨p,l⟩
        hz (hFin (p 0)) (hRelevant (p 0)) lab
    | succ r =>
      have hZero (Y : SelectedPlaneWords) :
          finiteWindowGroupedPlaneOrdinaryContact D z 1 j Y lab ⟨r+1,p,l⟩ = 0 := by
        unfold finiteWindowGroupedPlaneOrdinaryContact finiteWindowGroupedOrdinaryCutAt
        dsimp only
        rw [(finiteWindowGroupedCut p l).coefficient_eq_zero_of_pairs_lt (hz.symm ▸ Nat.succ_pos r)]
        exact planeContactAmplitude_zero _ _ _
      exact (hZero U).trans (hZero V).symm
  exact hl (by simp [hEq])

/-- The signed kinetic cancellation leaves a local price bounded by the
running quartic, uniformly over the selected charts. -/
theorem finiteWindowStagedPlaneLocalMass_le_of_quartic_and_cancellation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (L : ℝ) (hL : 0 < L) (M : ℕ)
    (g κ ρ Kq : ℝ) (j : ℕ) (q : ℂ) (U : SelectedPlaneWords) :
    let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
    let R := stagedScale j
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let B (l : NativePositionLocalLabel 0) := ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U l p
    let A (l : NativePositionLocalLabel 0) := B l - finiteWindowKineticContacts z' 0 l
    let slope (χ : Bool) (a : Fin 2) := B (nativePositionKineticLabel χ a)
    let labels := nativePositionLocalWordLabels
    (∀ p : Σ r, FiniteWindowGroupedCutIndex r,
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      PlaneFlavourNeutral w.D K.colors ∨
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) U p.2 = 0) →
    (∀ χ : Bool, A (.inl (nativePositionLocalPairColors χ, none)) = 0) →
    A (nativePositionKineticLabel true 1) = 0 →
    (∀ χ : Bool, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) →
    slope false 1 = -slope true 1 →
    q = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * A (.inr nativePositionLocalQuarticColors) →
    ‖q‖ ≤ Kq * |g| →
    nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ ρ (R/2) (R/2) (labels.directions 0)
      (fun l => VectorMeasure.dirac 0 (A l)) ≤ ENNReal.ofReal (ρ^4/s.val^2 * Kq * |g|) := by
  intro w R z z' B A slope labels hNeutral hMass hKinetic hRot hReflect hQuartic hq
  let a : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases A (fun _ _ => 0)
  change nativeJetPlaneFamilyMass (labels.degree 0) κ ρ (R/2) (R/2) (labels.directions 0)
    (nativePositionContactAtoms labels a 0) ≤ _
  rw [nativePositionContactAtoms_plane_mass_eq]
  change (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (labels.directions 0 l)) * ‖A l‖ₑ) ≤ _
  have hBudget : (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (labels.directions 0 l)) * ‖A l‖ₑ) =
      ENNReal.ofReal (ρ^4) * ‖B (.inr nativePositionLocalQuarticColors)‖ₑ :=
    finiteWindowAuxiliaryPlaneContactBudget_eq_quartic_of_cancellation w g ρ j U
      hNeutral hMass hKinetic hRot hReflect
  rw [hBudget]
  let Δ := (packet7C3Parameters w.D).sqrtDisc
  have hΔ : s.val ≤ Δ := packet7C3SelectedChart_sqrtDisc_ge P i
  have hDelta : 0 < Δ := s.property.trans_le hΔ
  have hQnorm : ‖q‖ = Δ^2 * ‖B (.inr nativePositionLocalQuarticColors)‖ := by
    have hQ : A (.inr nativePositionLocalQuarticColors) = B (.inr nativePositionLocalQuarticColors) := by
      simp only [A,finiteWindowKineticContacts,Fin.cases_zero,sub_zero]
    rw [hQuartic,hQ,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hDelta]
  have hBound : s.val^2 * ‖B (.inr nativePositionLocalQuarticColors)‖ ≤ Kq * |g| := by
    rw [hQnorm] at hq
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hΔ _) (norm_nonneg _)).trans hq
  have hRead : ‖B (.inr nativePositionLocalQuarticColors)‖ ≤ Kq * |g| / s.val^2 :=
    (le_div_iff₀ (pow_pos s.property 2)).mpr (by simpa only [mul_comm] using hBound)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (show 0 ≤ ρ^4 from by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ρ^4 * (Kq * |g| / s.val^2) := mul_le_mul_of_nonneg_left hRead (by positivity)
    _ = _ := by ring

/-- At a positive receiving depth, the incoming auxiliary state supplies
the outgoing ratio before the local atom price is evaluated. The three
signed symmetry identities then reduce that price to the running quartic. -/
theorem selectedStagedPlaneLocalMass_of_auxiliaryState_and_contactSymmetries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε > (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ' ρ ρplus L : ℝ)
        (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞) (A₀ Kq : ℝ)
        (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ℕ → ∀ q : SectorWord 0, VM q.1 0),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let V := finiteWindowOrdinaryAsPlaneWords (v j)
        let z := zAt w g j
        let z' := zAt w g (j+1)
        let R := stagedScale j
        let B (l : NativePositionLocalLabel 0) := ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j V l p
        let A (l : NativePositionLocalLabel 0) := B l - finiteWindowKineticContacts z' 0 l
        let slope (χ : Bool) (a : Fin 2) := B (nativePositionKineticLabel χ a)
        let labels := nativePositionLocalWordLabels
        κ ≤ κ' → 16*Real.sqrt Γ ≤ ρ → ρ ≤ ρplus → t ≤ ENNReal.ofReal ε →
        ENNReal.ofReal (A₀*|g|) ≤ t → j+1 < jointStop w →
        StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u (v j) →
        (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) →
        StagedOrdinaryGroupedPlaneBudget w g κ' ρ A₀ Kq v →
        (∀ χ : Bool, A (.inl (nativePositionLocalPairColors χ, none)) = 0) →
        (∀ χ : Bool, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) →
        slope false 1 = -slope true 1 →
        VacLog w g j ∧ ‖z'‖ ≤ 1/201 ∧ ‖(1+z')⁻¹‖ ≤ 201/200 ∧
          nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ' ρplus (R/2) (R/2) (labels.directions 0)
            (fun l => VectorMeasure.dirac 0 (A l)) ≤ ENNReal.ofReal (ρplus^4/s.val^2 * Kq * |g|) := by
  obtain ⟨Γ,κK,hΓ,hκK,HK⟩ := selectedAuxiliaryState_kineticGuard_and_canonicalContact_of_smallMass P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  refine ⟨Γ,min κK κN,hΓ,lt_min hκK hκN,?_⟩
  intro κ hκ hκcap
  obtain ⟨ε,hε,HK⟩ := HK κ hκ (hκcap.trans (min_le_left ..))
  refine ⟨ε,hε,?_⟩
  intro i g κ' ρ ρplus L hL M j t A₀ Kq u v w V z z' R B A slope labels
    hκ' hρ hρplus ht hCap hj hState hScalar hPlane hBare hRot hReflect
  have hj₀ := (Nat.lt_succ_self j).trans hj
  have hMass := ((hPlane.to_planeBudget hκ') j hj₀).2.trans hCap
  obtain ⟨_,q,pure,_,_,_,_,hPrefix,_,hStep⟩ := hPlane
  have hz := (hPrefix j hj₀).2.1.trans_lt (by norm_num : (1 : ℝ)/201 < 1/4)
  obtain ⟨hVac,_,hz',hDiv,hCanonical⟩ := HK i g ρ ρplus L hL M j t u (v j)
    hρ hρplus ht hz hState hScalar hMass
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  obtain ⟨hWord,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρpos j (v j) t
    (ht.trans_lt ENNReal.ofReal_lt_top) hMass
  have hNeutral := HN i g L hL M j κ hκ.le (hκcap.trans (min_le_right ..)) V hz.le
    (fun p => (hPrefix j hj₀).2.2.2 ⟨p.1.val,p.2,Fin.elim0⟩)
    (fun p => hWord ⟨p.1.val,0,p.2,Fin.elim0⟩)
  exact ⟨hVac,hz',hDiv,finiteWindowStagedPlaneLocalMass_le_of_quartic_and_cancellation P i L hL M
    g κ' ρplus Kq j (q (j+1)) V hNeutral hBare hCanonical hRot hReflect
    (hStep j hj).2.1 (hPrefix (j+1) hj).1⟩

/-- At a positive receiving depth, the incoming auxiliary state supplies
the outgoing ratio before the local atom price is evaluated. The three
signed symmetry identities then reduce that price to the running quartic. -/
theorem selectedStagedPlaneLocalMass_of_currentRows_and_contactSymmetries
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ε > (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ' ρ ρplus L : ℝ)
        (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞) (Kq : ℝ) (qNext : ℂ)
        (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let V := finiteWindowOrdinaryAsPlaneWords v
        let z := zAt w g j
        let z' := zAt w g (j+1)
        let R := stagedScale j
        let B (l : NativePositionLocalLabel 0) := ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j V l p
        let A (l : NativePositionLocalLabel 0) := B l - finiteWindowKineticContacts z' 0 l
        let slope (χ : Bool) (a : Fin 2) := B (nativePositionKineticLabel χ a)
        let labels := nativePositionLocalWordLabels
        16*Real.sqrt Γ ≤ ρ → ρ ≤ ρplus → t ≤ ENNReal.ofReal ε →
        ‖z‖ < 1/4 →
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
        (∀ p : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ p.2.1) ∨ v p = 0) →
        StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
        (∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0) →
        qNext = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 *
          A (.inr nativePositionLocalQuarticColors) → ‖qNext‖ ≤ Kq * |g| →
        (∀ χ : Bool, A (.inl (nativePositionLocalPairColors χ, none)) = 0) →
        (∀ χ : Bool, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) →
        slope false 1 = -slope true 1 →
        VacLog w g j ∧ ‖z'‖ ≤ 1/201 ∧ ‖(1+z')⁻¹‖ ≤ 201/200 ∧
          nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ' ρplus (R/2) (R/2) (labels.directions 0)
            (fun l => VectorMeasure.dirac 0 (A l)) ≤ ENNReal.ofReal (ρplus^4/s.val^2 * Kq * |g|) := by
  obtain ⟨Γ,κK,hΓ,hκK,HK⟩ := selectedAuxiliaryState_kineticGuard_and_canonicalContact_of_smallMass P
  obtain ⟨κN,hκN,HN⟩ := selected_auxiliaryPlaneCuts_neutral_or_zero_of_weightedWords P
  refine ⟨Γ,min κK κN,hΓ,lt_min hκK hκN,?_⟩
  intro κ hκ hκcap
  obtain ⟨ε,hε,HK⟩ := HK κ hκ (hκcap.trans (min_le_left ..))
  refine ⟨ε,hε,?_⟩
  intro i g κ' ρ ρplus L hL M j t Kq qNext u v w V z z' R B A slope labels
    hρ hρplus ht hz hMass hNeutralWords hState hScalar hRead hQuartic hBare hRot hReflect
  obtain ⟨hVac,_,hz',hDiv,hCanonical⟩ := HK i g ρ ρplus L hL M j t u v
    hρ hρplus ht hz hState hScalar hMass
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  obtain ⟨hWord,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρpos j v t
    (ht.trans_lt ENNReal.ofReal_lt_top) hMass
  have hNeutral := HN i g L hL M j κ hκ.le (hκcap.trans (min_le_right ..)) V hz.le
    (fun p => hNeutralWords ⟨p.1.val,p.2,Fin.elim0⟩)
    (fun p => hWord ⟨p.1.val,0,p.2,Fin.elim0⟩)
  exact ⟨hVac,hz',hDiv,finiteWindowStagedPlaneLocalMass_le_of_quartic_and_cancellation P i L hL M
    g κ' ρplus Kq j qNext V hNeutral hBare hCanonical hRot hReflect hRead hQuartic⟩

/-- The signed cancellations identify the full restored contact function
with the single prescribed quartic used by the pure grouped step. -/
theorem finiteWindowStagedPlaneContacts_eq_quartic_of_cancellation
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) (q : ℂ) :
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let B (lab : NativePositionLocalLabel 0) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab p
    let A (lab : NativePositionLocalLabel 0) := B lab - finiteWindowKineticContacts z' 0 lab
    let slope (χ : Bool) (ax : Fin 2) := B (nativePositionKineticLabel χ ax)
    (∀ p : Σ r, FiniteWindowGroupedCutIndex r,
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      PlaneFlavourNeutral w.D K.colors ∨
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) U p.2 = 0) →
    (∀ χ, A (.inl (nativePositionLocalPairColors χ, none)) = 0) →
    A (nativePositionKineticLabel true 1) = 0 →
    (∀ χ, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) →
    slope false 1 = -slope true 1 →
    q = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * A (.inr nativePositionLocalQuarticColors) →
    A = nativePositionPrescribedQuarticContacts w.D q 0 := by
  intro z z' B A slope hNeutral hBare hCanonical hRot hReflect hq
  have hSlope := finiteWindowAuxiliaryPlaneSlopes_eq_kinetic_of_symmetries w g j U
    (sub_eq_zero.mp hCanonical) hRot hReflect
  have hDiagonal (χ : Bool) (axis : Option (Fin 2)) :
      A (.inl (nativePositionLocalPairColors χ, axis.map fun a => (1,a))) = 0 := by
    cases axis with
    | none => exact hBare χ
    | some a => exact sub_eq_zero.mpr (hSlope χ a)
  funext lab
  classical
  by_cases h : lab = .inr nativePositionLocalQuarticColors
  · subst lab
    rw [show nativePositionPrescribedQuarticContacts w.D q 0 (.inr nativePositionLocalQuarticColors) =
      q / ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 by
        simp only [nativePositionPrescribedQuarticContacts, Fin.cases_zero, ite_true]]
    apply (eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
      (packet7C3Parameters w.D).sqrtDisc_pos.ne'))).mpr
    rw [hq, mul_comm]
  · have hZero : nativePositionPrescribedQuarticContacts w.D q 0 lab = 0 := by
      cases lab with
      | inl β => rfl
      | inr β =>
        simp only [nativePositionPrescribedQuarticContacts, Fin.cases_zero,
          ite_eq_right (fun he => h (congrArg Sum.inr he))]
    rw [hZero]
    by_cases hD : ∃ (χ : Bool) (axis : Option (Fin 2)),
        lab = .inl (nativePositionLocalPairColors χ, axis.map fun a => (1,a))
    · obtain ⟨χ,axis,rfl⟩ := hD
      exact hDiagonal χ axis
    · exact finiteWindowAuxiliaryPlaneContact_sub_kinetic_eq_zero_of_noncanonical w g j U lab hNeutral
        (fun χ a he => hD ⟨χ,a,he⟩) h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
