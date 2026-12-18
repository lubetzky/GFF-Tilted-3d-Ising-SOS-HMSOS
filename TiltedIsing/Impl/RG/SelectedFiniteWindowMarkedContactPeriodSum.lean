-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactPeriod
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedFirstSuccessor

/-! # Signed period limit of the aggregate one-mark contact -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed one-mark contact at a prescribed geometry and divisor
uses the original allocation, Taylor label and logarithmic coefficient. -/
@[expose] noncomputable def finiteWindowMarkedContactAt
    (G : NativePositionShellGeometry) (H : NativePositionTrimGeometry)
    (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) (lab : NativePositionLocalLabel 1)
    (p : Σ r : ℕ, FiniteWindowFirstCutIndex r) : ℂ :=
  let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.2.1 k).2
  let alloc : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
  let keep := finiteWindowAllocationSlots alloc
  let row := K.coefficient G 0 dirs keep
    (fun k => U (p.2.2.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.2.2.1 k).2
      (fun l => col (keep.symm ⟨k,l⟩))) (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
  nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 1)) H K.colors ζ row lab

/-- At fixed depth the moving marked contact sum uses one price before the
period. Its signed limit retains the same ordered plane cut for every term. -/
theorem finiteWindowMarkedContact_sum_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ κ' : ℝ), 0 ≤ κ → κ < κ' → κ' ≤ κ₀ →
      ∀ (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords) (col : Fin 1 → Fin 3)
        (z : ℝ → ℂ) (z₀ : ℂ) (ζ : {L : ℝ // 0 < L} → ℂ) (ζ₀ : ℂ),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T (L : Side) := packet7InitialRadius D/2*L.val
      let hT (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
      let I := Σ r : ℕ, FiniteWindowFirstCutIndex r
      let alloc (p : I) : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
      let word (Y : SelectedPlaneWords) (p : I) (k : Fin (p.1+1)) :=
        Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree (alloc p) k) (p.2.2.1 k).2
          (fun v => col ((finiteWindowAllocationSlots (alloc p)).symm ⟨k,v⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
      let torus (L : Side) (lab : NativePositionLocalLabel 1) :=
        letI : Fact (0 < T L) := ⟨hT L⟩
        letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L)⟩
        finiteWindowMarkedContactAt (selectedTorusGeometryAtRatio D (z L.val) j L.val)
          (nativePositionTrimGeometryT (T L) R hR) (ζ L) (U L) col lab
      let plane := fun lab => finiteWindowMarkedContactAt (nativePositionShellGeometryPAtRatio D j z₀)
        nativePositionTrimGeometryP ζ₀ V col lab
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      ζ₀ ≠ 0 → Tendsto ζ l (𝓝 ζ₀) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p, ∃ cap : ℝ≥0∞, cap < ⊤ ∧ ∀ᶠ L in l, ∀ k,
        mass L (word (U L) p k) ≤ cap ∧ mass L (word V p k) ≤ cap) →
      (∀ p k, Tendsto (fun L => mass L (word (U L) p k - word V p k)) l (𝓝 0)) →
      ∀ (e : I → ℝ≥0∞), (∑' p, e p) < ⊤ →
      (∀ᶠ L in l, ∀ lab p, ‖torus L lab p‖ₑ ≤ e p) →
      ∀ lab, Summable (plane lab) ∧ Tendsto (fun L => ∑' p, torus L lab p) l (𝓝 (∑' p, plane lab p)) := by
  obtain ⟨κ₀,hκ₀,H⟩ := finiteWindowGroupedMarkedContact_tendsto_of_movingWords P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ κ' hκ hReserve hκcap U V col z z₀ ζ ζ₀ D Side l R hR T hT I alloc word mass
    torus plane hg hz₀ hz hζ₀ hζ hV hV' hBounds hDiff e he hE lab
  letI : l.NeBot := comap_val_atTop_neBot
  have hTerm (p : I) : Tendsto (fun L => torus L lab p) l (𝓝 (plane lab p)) := by
    obtain ⟨cap,hcap,hBound⟩ := hBounds p
    exact H i g j κ κ' hκ hReserve hκcap U V p.2.2 col (alloc p) cap hcap.ne
      z z₀ hz₀ hz hg (hV p) (hV' p) hBound (hDiff p) ζ ζ₀ hζ₀ hζ lab
  have hPrice : ∀ᶠ L in l, ∀ p, ‖torus L lab p‖ₑ ≤ e p := hE.mono fun _ h => h lab
  refine ⟨?_, tendsto_tsum_of_enorm_le_envelope (fun L => torus L lab) (plane lab) e he.ne hPrice hTerm⟩
  apply Summable.of_norm
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  exact ((ENNReal.tsum_le_tsum fun p => le_of_tendsto (hTerm p).enorm
    (hPrice.mono fun _ h => h p)).trans_lt he).ne

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
