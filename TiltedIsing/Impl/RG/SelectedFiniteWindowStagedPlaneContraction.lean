-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneFibreDifference
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedBranchDifference
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneCarryDifference
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneBudgetStep

/-! # Contraction of the signed grouped plane differences -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3 Packet7R1

/-- At a common ratio and with the same restored atoms, the outgoing plane
difference contracts by the carry rate plus the reserved unary and
connected prices. The coefficient is independent of depth. -/
theorem selectedStagedPlaneStep_differenceMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z ζ : ℂ),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ U V : SelectedPlaneWords,
      let word (Y : SelectedPlaneWords) (p : SelectedScalarInputWord) := Y p.1.val 0 p.2 Fin.elim0
      (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word U p).variation) < ⊤) →
      (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p).variation) < ⊤) →
      (∀ p : SelectedScalarInputWord,
        ¬ 3 ≤ p.1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2) → word U p = word V p) →
      let mass (p : SelectedScalarInputWord) := nativePositionPlaneLabelMass κ ρ R
        (selectedPlaneDirections ∘ p.2)
      let E := ∑' p, max (mass p (word U p)) (mass p (word V p))
      let Δ := ∑' p, mass p (word U p - word V p)
      E < ⊤ → Δ < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
      ∀ (a : NativePositionLocalLabel 0 → ℂ) (u v : ∀ p : SectorWord 0, VM p.1 0),
        StagedOrdinaryGroupedPlaneStep D z ζ j U a u →
        StagedOrdinaryGroupedPlaneStep D z ζ j V a v →
        nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
          (stagedScale (j+1)) (stagedScale (j+1)) (fun p => selectedPlaneDirections ∘ p.2.1) (u-v) ≤
          ((51/100 : ℝ≥0∞) + ENNReal.ofReal (2560*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) +
            4480 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E) * Δ := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,H⟩ := finiteWindowGroupedContractedPlaneBranchDifference_le P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g j z ζ D R hNative hz hDiv κ ρ hκ hκ₀ hρΓ U V word hU hV hSame mass E Δ hE hΔ hSmall
    a u v hu hv
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  classical
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let tr (p : I) := (K p).trim (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    (nativePositionSourceDegree_le 0)
  let cut (Y : SelectedPlaneWords) (p : I) :=
    finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) Y p.2
  let F (p : I) : ℝ≥0∞ := ∑' t : (tr p).Branch,
    nativePositionPlaneLabelMass κ ρ (R/2) ((tr p).directions t)
      (ζ⁻¹^((K p).degree/2) • (tr p).measure nativePositionTrimGeometryP (cut U p) t -
        ζ⁻¹^((K p).degree/2) • (tr p).measure nativePositionTrimGeometryP (cut V p) t)
  let β := ENNReal.ofReal (2560*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) +
    4480 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E
  have hCarry : (∑' p : {p : FiniteWindowGroupedCutIndex 0 //
        (finiteWindowGroupedCut p.1 p.2).pairs = 0}, F ⟨0,p.val⟩) ≤ (51/100 : ℝ≥0∞)*Δ := by
    have h := finiteWindowGroupedOrdinaryPlaneCarry_differenceMass_le D z ζ j κ ρ R
      hκ hρ.le (stagedScale_pos j) hDiv U V hU hV hSame
    dsimp only at h
    rw [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma'] at h
    exact h
  let J := {p : I // p.1 ≠ 0 ∨ 0 < (K p).pairs}
  let S : Set J := {p | 0 < (K p.val).pairs}
  have hSupp : Function.support (fun p : J => F p.val) ⊆ S := by
    intro p hp
    by_contra he
    have hPairs : (K p.val).pairs = 0 := Nat.eq_zero_of_not_pos he
    have hOrder : 0 < p.val.1 := Nat.pos_of_ne_zero
      (p.property.resolve_right (by simpa [hPairs]))
    have hZero (Y : SelectedPlaneWords) : cut Y p.val = 0 :=
      (K p.val).coefficient_eq_zero_of_pairs_lt (hPairs.symm ▸ hOrder) _ _ _ _ _ _ _
    exact hp (by simp [F, hZero, nativePositionPlaneLabelMass])
  let e : (Σ r : ℕ, Σ p : Fin (r+1) → SelectedScalarInputWord,
       {b : FiniteWindowPositiveCut p // 0 < (finiteWindowGroupedCut p b).pairs}) ≃ ↥S := {
    toFun p := ⟨⟨⟨p.1,p.2.1,p.2.2.val⟩, Or.inr p.2.2.property⟩, p.2.2.property⟩
    invFun p := ⟨p.val.val.1,p.val.val.2.1,⟨p.val.val.2.2,p.property⟩⟩
    left_inv := by rintro ⟨r,p,b,hb⟩; rfl
    right_inv := by rintro ⟨⟨⟨r,p,b⟩,hb⟩,hp⟩; rfl }
  have hWick : (∑' p : J, F p.val) ≤ β*Δ := by
    rw [← tsum_subtype_eq_of_support_subset hSupp, ← e.tsum_eq]
    simp only [ENNReal.tsum_sigma']
    exact H i g j z ζ hNative hz hDiv κ ρ hκ hκ₀ hρΓ U V hU hV hSmall
  have hTotal : (∑' p, F p) ≤ ((51/100 : ℝ≥0∞) + β)*Δ := by
    rw [tsum_stagedTrimCuts, add_mul]
    exact add_le_add hCarry hWick
  have hFinite : ((51/100 : ℝ≥0∞) + β)*Δ < ⊤ := by dsimp only [β]; finiteness
  have hFibre := StagedOrdinaryGroupedPlaneStep.differenceMass_le_of_branchMass D z ζ j κ ρ
    hκ.le hρ U V a u v hu hv
  have hResult := (hFibre (by
    rw [nativeJetPlaneFamilyMass, ENNReal.tsum_sigma']
    exact hTotal.trans_lt hFinite))
  refine hResult.trans ?_
  rw [add_assoc, nativeJetPlaneFamilyMass, ENNReal.tsum_sigma']
  exact hTotal

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
