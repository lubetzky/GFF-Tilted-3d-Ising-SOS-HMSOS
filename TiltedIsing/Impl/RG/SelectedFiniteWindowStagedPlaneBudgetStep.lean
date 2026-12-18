-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneCarry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput

/-! # Mass of the positive-depth staged plane successor -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem tsum_stagedTrimCuts
    (F : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) :
    (∑' p, F p) =
      (∑' p : {p : FiniteWindowGroupedCutIndex 0 // (finiteWindowGroupedCut p.1 p.2).pairs = 0},
        F ⟨0,p.val⟩) +
      (∑' p : {p : (Σ r, FiniteWindowGroupedCutIndex r) //
          p.1 ≠ 0 ∨ 0 < (finiteWindowGroupedCut p.2.1 p.2.2).pairs}, F p.val) := by
  classical
  let s : Set (Σ r, FiniteWindowGroupedCutIndex r) :=
    {p | p.1 ≠ 0 ∨ 0 < (finiteWindowGroupedCut p.2.1 p.2.2).pairs}
  let e : {p : FiniteWindowGroupedCutIndex 0 // (finiteWindowGroupedCut p.1 p.2).pairs = 0} ≃
      (sᶜ : Set (Σ r, FiniteWindowGroupedCutIndex r)) := {
    toFun p := ⟨⟨0,p.val⟩, by simp [s,p.property]⟩
    invFun p := by
      rcases p with ⟨⟨r,p⟩,hp⟩
      have hr : r = 0 := not_not.mp (not_or.mp hp).1
      subst r
      exact ⟨p, Nat.eq_zero_of_not_pos (not_or.mp hp).2⟩
    left_inv := by rintro ⟨p,hp⟩; rfl
    right_inv := by
      rintro ⟨⟨r,p⟩,hp⟩
      have hr : r = 0 := not_not.mp (not_or.mp hp).1
      subst r
      rfl }
  have hs := ((Equiv.Set.sumCompl s).tsum_eq F).symm
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable] at hs
  rw [hs, add_comm]
  exact congrArg (· + ∑' p : s, F p.val) (e.tsum_eq fun p : (sᶜ : Set _) => F p.val).symm

/-- On the actual ordered plane table, the positive-depth pairless branches
cost at most 51/100 of the incoming mass. Proper unary and connected
branches pay their reserved prices. The local block costs the weighted
moduli of the signed residual contacts. -/
theorem finiteWindowStagedPlaneRows_mass_le_of_atomicBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z z' : ℂ) (j : ℕ) (κ ρ : ℝ)
      (v : ∀ q : SectorWord 0, VM q.1 0) (x : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      let ζ := 1+z'
      let U := finiteWindowOrdinaryAsPlaneWords v
      let t := ENNReal.ofReal (2*(B/Γ))
      let weight (l : NativePositionLocalLabel 0) :=
        ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 l))
      let contact (l : NativePositionLocalLabel 0) :=
        finiteWindowGroupedPlaneOrdinaryContact D z ζ j U l
      let A (l : NativePositionLocalLabel 0) := (∑' k, contact l k) -
        finiteWindowKineticContacts z' 0 l
      let mass (k : ℕ) (u : ∀ q : SectorWord 0, VM q.1 0) :=
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
          (stagedScale k) (stagedScale k) (fun q => selectedPlaneDirections ∘ q.2.1) u
      let cap := (51/100 : ℝ≥0∞)*x +
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2) +
        ∑ l, weight l * ‖A l‖ₑ
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let trim (p : I) := (K p).trim
        (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
      let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
      let labels := nativePositionLocalWordLabels
      let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
      let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
      let d : ∀ p : S, Fin (f p) → List (Fin 2)
        | .inl p => (trim p.1).directions p.2
        | .inr l => labels.directions 0 l
      let row : ∀ p : S, VM (f p) 0
        | .inl p => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y p
        | .inr l => VectorMeasure.dirac 0 (A l)
      0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ → ‖z‖ < 1/4 →
      ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 → x < ⊤ → mass j v ≤ x → t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ q, ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) →
          ∃ c, v q = VectorMeasure.dirac 0 c) →
      (∀ l, Summable (contact l)) →
      (∀ l, HasSum (contact l) (∑' k, contact l k)) ∧
      nativeJetPlaneFamilyMass f κ ρ (R/2) (R/2) d row ≤ cap := by
  classical
  obtain ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,hTrim⟩ := finiteWindowGroupedContractedPlaneTrim_mass_le_of_wordPrice P
  refine ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,?_⟩
  intro i z z' j κ ρ v x D R ζ U t weight contact A mass cap I K trim Y labels S f d row
    hκ hκ₀ hρΓ hz hζ hInv hx hv hSmall hAtom hContact
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  obtain ⟨hWords,hActivity⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ j v x hx hv
  have hFin (p : SelectedScalarInputWord) : IsFiniteMeasure (U p.1.val 0 p.2 Fin.elim0).variation := by
    let : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y))).trans_lt
      (hWords ⟨p.1.val,0,p.2,Fin.elim0⟩)
  have hPrice : (∑' p : SelectedScalarInputWord, nativePositionPlaneLabelMass κ ρ R
      (selectedPlaneDirections ∘ p.2) (U p.1.val 0 p.2 Fin.elim0)) ≤ x := by
    let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
    have he : Function.Injective e := by
      rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
      have : n = m := congrArg Sigma.fst h
      subst m
      have : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
      subst q
      rfl
    exact (ENNReal.tsum_comp_le_tsum_of_injective he
      (fun p : SectorWord 0 => nativePositionPlaneLabelMass κ ρ R
        (selectedPlaneDirections ∘ p.2.1) (v p))).trans hv
  have hCarry := finiteWindowGroupedOrdinaryPlaneCarry_mass_le_of_atomicContacts D z ζ j κ ρ R
    hκ.le hρ.le (stagedScale_pos j) hInv U hFin (fun q => hAtom ⟨q.1.val,q.2,Fin.elim0⟩)
  have hContract := hTrim i z ζ j κ ρ hκ hκ₀ hρΓ hz hζ hInv U (ordinaryPlaneWordMass κ j v)
    hWords (fun _ p k => (ordinaryPlaneWordMass_allocated κ j v p k).symm.le)
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hActivity)).trans hSmall)
  refine ⟨fun l => (hContact l).hasSum, ?_⟩
  rw [nativeJetPlaneFamilyMass, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  refine add_le_add ?_ ?_
  · rw [ENNReal.tsum_sigma']
    rw [tsum_stagedTrimCuts]
    apply add_le_add
    · dsimp only at hCarry
      rw [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma'] at hCarry
      refine (Eq.le ?_).trans (hCarry.trans (mul_le_mul' le_rfl hPrice))
      exact tsum_congr fun p => tsum_congr fun b => rfl
    · have hBound :
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*(∑' q, envelopeActivity ρ 1 j (ordinaryPlaneWordMass κ j v) q) +
            C*t*(2*(∑' q, envelopeActivity ρ 1 j (ordinaryPlaneWordMass κ j v) q))^2) ≤
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2) := by
        gcongr
      dsimp only at hContract
      rw [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma'] at hContract
      refine (Eq.le ?_).trans (hContract.trans hBound)
      exact tsum_congr fun p => tsum_congr fun b => rfl
  · exact (nativePositionContactAtoms_plane_mass_eq nativePositionLocalWordLabels
      (fun m => if hm : m = 0 then hm.symm ▸ A else fun _ => 0) 0 κ ρ (R/2)).le

/-- Two ordinary plane tables with the same relevant rows have identical
signed contacts from the pairless carry, for any common divisor. -/
theorem finiteWindowGroupedPlaneContact_pairless_eq_of_commonRelevant
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (U V : SelectedPlaneWords)
    (p : FiniteWindowGroupedCutIndex 0)
    (hp : (finiteWindowGroupedCut p.1 p.2).pairs = 0)
    (hFin : IsFiniteMeasure (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation)
    (hRelevant : ¬ 3 ≤ (p.1 0).1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ (p.1 0).2) →
      U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0 = V (p.1 0).1.val 0 (p.1 0).2 Fin.elim0)
    (lab : NativePositionLocalLabel 0) :
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j U lab ⟨0,p⟩ =
      finiteWindowGroupedPlaneOrdinaryContact D z ζ j V lab ⟨0,p⟩ := by
  classical
  let K := finiteWindowGroupedCut p.1 p.2
  let dirs (i : Fin 1) := selectedPlaneDirections ∘ (p.1 i).2
  let trim := K.trim dirs (nativePositionSourceDegree_le 0)
  let G := nativePositionShellGeometryPAtRatio D j z
  let F (Y : SelectedPlaneWords) := finiteWindowGroupedOrdinaryCutAt G Y p
  change nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors ζ (F U) lab =
    nativePositionContactAmplitude trim nativePositionTrimGeometryP K.colors ζ (F V) lab
  obtain ⟨hd,hOrder,_,_,_⟩ :=
    finiteWindowGroupedOrdinaryPlaneCarry_pretrim D z j 0 1 le_rfl U p hp hFin
  change K.degree = (p.1 0).1.val at hd
  change ordinaryJetOrder (K.directions dirs) = ordinaryJetOrder (dirs 0) at hOrder
  by_cases hIrr : 3 ≤ K.degree/2 + (ordinaryJetOrder (K.directions dirs) + 0)
  · have hKeep : trim = .keep hIrr := by
      generalize trim = τ
      cases τ <;> first | rfl | omega
    rw [hKeep]
    by_cases h : K.degree = nativePositionLocalWordLabels.degree 0 lab <;>
      simp [nativePositionContactAmplitude, h, NativePositionTrim.contactAmplitudes]
  · have h := hRelevant (by simpa only [hd,hOrder,add_zero] using hIrr)
    have hX : (fun i : Fin 1 => U (p.1 i).1.val 0 (p.1 i).2 Fin.elim0) =
        (fun i : Fin 1 => V (p.1 i).1.val 0 (p.1 i).2 Fin.elim0) := by
      funext i
      obtain rfl := Fin.eq_zero i
      exact h
    have hCut : F U = F V := by
      unfold F finiteWindowGroupedOrdinaryCutAt
      rw [hX]
    rw [hCut]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
