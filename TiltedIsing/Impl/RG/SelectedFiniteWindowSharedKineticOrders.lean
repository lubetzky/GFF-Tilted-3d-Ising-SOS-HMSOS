-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedKineticEnvelope
public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel

/-! # Auxiliary kinetic orders from the shared retained cuts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem groupedKineticTuple_tsum_eq
    (w : Window) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords) {r : ℕ}
    (p : Fin (r+1) → SelectedScalarInputWord)
    (hU : ∀ i, IsFiniteMeasure (U (p i).1.val 0 (p i).2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j z
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord w (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    (∑' S : FiniteWindowPositiveCut p, finiteWindowGroupedKineticTerm w z j U ⟨r, p, S⟩) =
      ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c w.L
        (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (Y (p i)))))) := by
  classical
  intro c C Y
  letI : Fact (0 < c/2*w.L) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI (i : Fin (r+1)) : IsFiniteMeasure
      (U (p i).1.val 0 (p i).2 Fin.elim0).variation := hU i
  rw [tsum_fintype]
  have hp : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
  unfold Y
  have h := auxiliaryOrdinaryTuple_kinetic_eq_retainedCuts_atRatio w z j
    (fun i => (p i).1.property.1) (fun i => Prod.fst ∘ (p i).2)
    (fun i => selectedPlaneDirections ∘ (p i).2)
    (fun i => U (p i).1.val 0 (p i).2 Fin.elim0)
  simpa only [hp, finiteWindowTransferWord_zeroTransfer_eq_paired,
    finiteWindowGroupedKineticTerm, finiteWindowGroupedCut] using h

/-- Each connected kinetic order is the signed sum of the cuts of that order
on the actual auxiliary input. The incoming ratio comes from the physical window. -/
theorem finiteWindowLevelOrder_hasSum_of_groupedKineticCuts
    (w : Window) (g B : ℝ) (j r : ℕ) (hB : 0 < B)
    (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ B)
    (U : SelectedPlaneWords) (hU : ∀ v : SelectedScalarInputWord,
      IsFiniteMeasure (U v.1.val 0 v.2 Fin.elim0).variation) :
    let c := packet7InitialRadius w.D
    let z := zAt w g j
    let aux : Window := ⟨w.D, B, hB, w.M⟩
    let Q := nativeReceivingLowModeProjection c B j
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c B z (ordinary w g j B)
    let Y (v : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2) Fin.elim0
        (U v.1.val 0 v.2 Fin.elim0)
    let read (k : FiniteWindowGroupedCutIndex r) :=
      finiteWindowGroupedKineticTerm aux z j U ⟨r, k⟩
    (∀ u, HasSum (fun v => (basis _).coord u (Q (Y v))) ((basis _).coord u (Q X))) →
    Summable read →
    HasSum read (nativeKineticTestTwo c B (stepLogCoefficient
      ((packet7C3Parameters w.D).shellCovariance c B j z) (substitute X) (r+1))) := by
  classical
  intro c z aux Q X Y read hY hAbs
  let C := (packet7C3Parameters w.D).shellCovariance c B j z
  let K := nativeKineticTestTwo c B
  let S (p : Fin (r+1) → SelectedScalarInputWord) :=
    ((r+1).factorial : ℂ)⁻¹ * K
      (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (Y (p i))))))
  have hOrder := (auxiliaryCumulant_hasSum_of_maskedRows
    (k := r+1) (I := fun _ => SelectedScalarInputWord) w.D B j z (fun _ => Y)
    (fun _ => X) (fun _ u => (hY u).summable.norm) (fun _ => hY)
    K (nativeKineticTestTwo_lowModeProjection_of_size w.D hB j hSize)).mul_left
      (((r+1).factorial : ℂ)⁻¹)
  have hValue : (∑' p, S p) = K (stepLogCoefficient C (substitute X) (r+1)) := by
    rw [stepLogCoefficient_eq_cumulant, map_smul, map_smul, smul_eq_mul]
    exact hOrder.tsum_eq
  have hCut (p : Fin (r+1) → SelectedScalarInputWord) :
      (∑' s : FiniteWindowPositiveCut p, read ⟨p, s⟩) = S p :=
    groupedKineticTuple_tsum_eq aux z j U p (fun i => hU (p i))
  rw [← hValue]
  have hRows (p : Fin (r+1) → SelectedScalarInputWord) :
      HasSum (fun s : FiniteWindowPositiveCut p => read ⟨p, s⟩) (S p) :=
    hCut p ▸ (hAbs.sigma_factor p).hasSum
  rw [(hAbs.hasSum.sigma hRows).tsum_eq]
  exact hAbs.hasSum

/-- Summing the priced cuts within each order gives the small order envelope
and signed limits used by the slope step. -/
theorem finiteWindowLevelOrders_of_groupedCutLimits
    {ι : Type*} {l : Filter ι}
    (order : ι → ℕ → ℂ)
    (read : ι → (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
    {cap : ℝ≥0∞} (hCap : cap ≠ ⊤) (hSmall : (∑' p, E p) ≤ cap)
    (hRead : ∀ᶠ B in l, ∀ r,
      HasSum (fun k : FiniteWindowGroupedCutIndex r => read B ⟨r, k⟩) (order B r))
    (hBound : ∀ᶠ B in l, ∀ p, ‖read B p‖ₑ ≤ E p)
    (hLim : ∀ p, Tendsto (fun B => read B p) l (𝓝 (v p))) :
    ∃ (u : ℕ → ℂ) (e : ℕ → ℝ≥0∞),
      (∑' r, e r) ≤ cap ∧
      (∀ᶠ B in l, ∀ r, ‖order B r‖ₑ ≤ e r) ∧
      ∀ r, Tendsto (fun B => order B r) l (𝓝 (u r)) := by
  let e (r : ℕ) := ∑' k : FiniteWindowGroupedCutIndex r, E ⟨r, k⟩
  have hSmall' : (∑' r, e r) ≤ cap :=
    (ENNReal.tsum_sigma' E).symm.trans_le hSmall
  refine ⟨fun r => ∑' k : FiniteWindowGroupedCutIndex r, v ⟨r, k⟩, e, hSmall', ?_, ?_⟩
  · filter_upwards [hRead, hBound] with B hB hE r
    rw [← (hB r).tsum_eq]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun k => hE ⟨r, k⟩)
  · intro r
    have he : e r ≠ ⊤ := ne_top_of_le_ne_top hCap
      ((ENNReal.le_tsum r).trans hSmall')
    exact (tendsto_tsum_of_enorm_le_envelope
      (fun B (k : FiniteWindowGroupedCutIndex r) => read B ⟨r, k⟩)
      (fun k => v ⟨r, k⟩) (fun k => E ⟨r, k⟩) he
      (hBound.mono fun B hB k => hB ⟨r, k⟩) (fun k => hLim ⟨r, k⟩)).congr'
        (hRead.mono fun B hB => (hB r).tsum_eq)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
