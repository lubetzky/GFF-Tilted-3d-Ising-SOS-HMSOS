-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneOrdinaryContactVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneCutVariation
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Planar cutoff limits of grouped restored contacts -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- The signed restored amplitude at each ordinary contact label follows
the actual grouped cut through the plane comparison, with the incoming
ratio used for the cut and the outgoing divisor used for the amplitude. -/
theorem finiteWindowGroupedPlaneContact_tendsto_of_movingInput_and_ratios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 < κ → κ ≤ κ₀ → ∀ {r : ℕ} (p : FiniteWindowGroupedCutIndex r)
        {ι : Type} (l : Filter ι) (z : ι → ℂ) (z₀ : ℂ) (_hz₀ : ‖z₀‖ ≤ 1/4)
        (U : ι → SelectedPlaneWords) (V : SelectedPlaneWords) (cap : ℝ≥0∞), cap < ⊤ →
        ∀ (lab : NativePositionLocalLabel 0) (ζ : ι → ℂ) (ζ₀ : ℂ), ζ₀ ≠ 0 → Tendsto ζ l (𝓝 ζ₀) →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let mass {f : ℕ} (μ : VM f 0) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      let row (Y : SelectedPlaneWords) (k : Fin (r+1)) := Y (p.1 k).1.val 0 (p.1 k).2 Fin.elim0
      let K := finiteWindowGroupedCut p.1 p.2
      let dirs (k : Fin (r+1)) := selectedPlaneDirections ∘ (p.1 k).2
      let cut (a : ℂ) (Y : SelectedPlaneWords) :=
        finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j a) Y p
      let read (a ζ' : ℂ) (Y : SelectedPlaneWords) :=
        nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.colors ζ' (cut a Y) lab
      ‖nativeStepRatio D g j‖ ≤ 1/4 → Tendsto z l (𝓝 z₀) → (∀ᶠ x in l, ‖z x‖ ≤ 1/4) →
      (∀ k, mass (row V k) ≤ cap) → (∀ᶠ x in l, ∀ k, mass (row (U x) k) ≤ cap) →
      (∀ k, Tendsto (fun x => mass (row (U x) k - row V k)) l (𝓝 0)) →
      Tendsto (fun x => read (z x) (ζ x) (U x)) l (𝓝 (read z₀ ζ₀ V)) := by
  classical
  obtain ⟨κ₁, hκ₁, hVariation⟩ :=
    selectedPositionPlaneRetainedSubset_weightedVariation_tendsto_of_movingInput_and_ratio P
  obtain ⟨κ₂, hκ₂, hMass⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j κ hκ hCap r p ι l z z₀ hz₀ U V cap hcap lab ζ ζ₀ hζ₀ hζ
    D R mass row K dirs cut read hg hzLim hz hV hU hDiff
  have hd (k : Fin (r+1)) (a : Fin (p.1 k).1.val) : (dirs k a).length ≤ 2 :=
    selectedPlaneDirections_length_le_two _
  let slots (k : Fin (r+1)) : Nonempty (Fin (p.1 k).1.val ⊕ Fin 0) :=
    ⟨.inl ⟨0, (p.1 k).1.property.2⟩⟩
  let keep : Fin 0 → Σ k : Fin (r+1), Fin 0 := Fin.elim0
  have hLim : Tendsto (fun x => mass (cut (z x) (U x) - cut z₀ V)) l (𝓝 0) :=
    hVariation i g j hg κ hκ.le (hCap.trans (min_le_left _ _)) K 0 dirs hd slots
      keep (fun _ => 1) ((r+1 : ℂ)⁻¹) l z z₀ hz₀ (fun x => row (U x)) (row V) cap hcap
      hzLim hz hV hU hDiff
  have hFin (a : ℂ) (ha : ‖a‖ ≤ 1/4) (Y : SelectedPlaneWords)
      (hY : ∀ k, mass (row Y k) ≤ cap) : mass (cut a Y) < ⊤ :=
    hMass i g j a hg ha κ hκ.le (hCap.trans (min_le_right _ _)) K 0 dirs hd slots keep
      (row Y) (fun _ => 1) ((r+1 : ℂ)⁻¹) (fun k => (hY k).trans_lt hcap)
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hMassTail : ∀ᶠ x in l, mass (cut (z x) (U x)) < ⊤ := by
    filter_upwards [hz,hU] with x hx hUx
    exact hFin (z x) hx (U x) hUx
  exact nativePositionOrdinaryContactAmplitudeP_tendsto_of_weightedVariation l
    (K.trim dirs (nativePositionSourceDegree_le 0)) R κ hR hκ K.degree_pos K.colors
    (fun x => cut (z x) (U x)) (cut z₀ V) ζ ζ₀ hζ hζ₀ lab hMassTail (hFin z₀ hz₀ V hV) hLim

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
