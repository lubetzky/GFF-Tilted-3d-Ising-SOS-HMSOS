-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffContact
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCutoffWordStep
import TiltedIsing.Impl.Reference.FreeRun

/-! # Ordered cutoff successor with the signed contact subtraction -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- After the outgoing ratio has converged, the signed restored atoms
converge with the incoming words. Under a common summable branch price
and the individual branch limits, this constructs the cutoff-free
outgoing table in the exact weighted norm of the next kinetic step. -/
theorem selectedStagedPlaneWordLimit_succ_of_branchLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ a ρ : ℝ),
      0 < κ → κ ≤ κ₀ → 0 < a → 0 < ρ →
      ∀ {ι : Type} (l : Filter ι) [l.IsCountablyGenerated] (z Z : ι → ℂ) (z₀ Z₀ : ℂ)
        (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords)
        (u : ι → ∀ q : SectorWord 0, VM q.1 0) (M : SelectedScalarInputWord → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      let R' := stagedScale (j+1)
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let dirs (p : I) := fun k => selectedPlaneDirections ∘ (p.2.1 k).2
      let trim (p : I) := (K p).trim (dirs p) (nativePositionSourceDegree_le 0)
      let cut (z : ℂ) (Y : SelectedPlaneWords) (p : I) : VM (K p).degree 0 :=
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) Y p.2
      let branch (z Z : ℂ) (Y : SelectedPlaneWords) (b : NativePositionTrimFamilyLabel trim) :
          VM (K b.1).degree 0 :=
        nativePositionTrimFamily trim nativePositionTrimGeometryP (1 + Z) (cut z Y) b
      let atom (z Z : ℂ) (Y : SelectedPlaneWords) (lab : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+Z) j Y lab p) - finiteWindowKineticContacts Z 0 lab
      let out (Y : SelectedPlaneWords) (q : SelectedScalarInputWord) := Y q.1.val 0 q.2 Fin.elim0
      let mass {f : ℕ} (r : ℝ) (μ : VM f 0) := ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂μ.variation
      ‖z₀‖ ≤ 1/4 → Tendsto z l (𝓝 z₀) → (∀ᶠ t in l, ‖z t‖ ≤ 1/4) →
      1+Z₀ ≠ 0 → Tendsto Z l (𝓝 Z₀) →
      (∀ q, M q < ⊤) → (∀ q, mass R (out V q) ≤ M q) →
      (∀ᶠ t in l, ∀ q, mass R (out (U t) q) ≤ M q) →
      (∀ q, Tendsto (fun t => mass R (out (U t) q - out V q)) l (𝓝 0)) →
      (∀ᶠ t in l, StagedOrdinaryGroupedPlaneStep D (z t) (1+Z t) j (U t)
        (atom (z t) (Z t) (U t)) (u t)) →
      ∀ (E : I → ℝ≥0∞) (E' : NativePositionTrimFamilyLabel trim → ℝ≥0∞),
        (∑' p, E p) < ⊤ → (∑' b, E' b) < ⊤ →
        (∀ᶠ t in l, ∀ p : I, nativePositionPlaneLabelMass (f := (K p).degree) (m := 0) κ a R ((K p).directions (dirs p))
          (cut (z t) (U t) p) ≤ E p) →
        (∀ᶠ t in l, ∀ b : NativePositionTrimFamilyLabel trim,
          nativePositionPlaneLabelMass (f := (K b.1).degree) (m := 0) κ ρ R' ((trim b.1).directions b.2)
          (branch (z t) (Z t) (U t) b) ≤ E' b) →
        (∀ b : NativePositionTrimFamilyLabel trim,
          nativePositionPlaneLabelMass (f := (K b.1).degree) (m := 0) κ ρ R' ((trim b.1).directions b.2) (branch z₀ Z₀ V b) ≤ E' b) →
        (∀ b : NativePositionTrimFamilyLabel trim, Tendsto (fun t => mass (f := (K b.1).degree) R' (branch (z t) (Z t) (U t) b - branch z₀ Z₀ V b)) l (𝓝 0)) →
        ∃ v : ∀ q : SectorWord 0, VM q.1 0,
          StagedOrdinaryGroupedPlaneStep D z₀ (1+Z₀) j V (atom z₀ Z₀ V) v ∧
          ∀ q : SelectedScalarInputWord, Tendsto (fun t =>
            mass (f := q.1.val) R' (u t ⟨q.1.val,q.2,Fin.elim0⟩ - v ⟨q.1.val,q.2,Fin.elim0⟩)) l (𝓝 0) := by
  obtain ⟨κ₀,hκ₀,H⟩ := finiteWindowGroupedPlaneContacts_tsum_tendsto_of_wordVariation P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i j κ a ρ hκ hκcap ha hρ ι l hl z Z z₀ Z₀ U V u M D R R' I K dirs trim cut branch atom out mass
    hz₀ hz hGuard hZ₀ hZ hM hV hU hDiff hStep E E' hE hE' hRaw hBranch hBranch₀ hLim
  have hFree : ‖nativeStepRatio D 0 j‖ ≤ 1/4 := by
    have h : 1 + nativeStepRatio D 0 j = 1 := nativeDivisor_zero_coupling D j
    rw [add_eq_left] at h
    rw [h,norm_zero]
    norm_num
  have hAtom : ∀ lab, Tendsto (fun t => atom (z t) (Z t) (U t) lab) l (𝓝 (atom z₀ Z₀ V lab)) :=
    H i 0 j κ a hκ hκcap ha l z Z z₀ Z₀ U V M E hFree hz₀ hz hGuard hZ₀ hZ hM hV hU hDiff hE hRaw
  obtain ⟨v,hStep₀,_,hWord⟩ := StagedOrdinaryGroupedPlaneStep.exists_wordLimit_of_branchPrice
    D j κ ρ hκ.le hρ z (fun t => 1+Z t) z₀ (1+Z₀) U V
    (fun t => atom (z t) (Z t) (U t)) (atom z₀ Z₀ V) u
    hStep E' hE' hBranch hBranch₀ hLim hAtom
  exact ⟨v,hStep₀,hWord⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
