-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnTransportStep
public import TiltedIsing.Impl.Reference.PlaneMarkedProbeLimit
import Mathlib.Tactic

/-! # Signed contact and centred family limits at a marked shell -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A native projected column step has the explicit signed plane probe limit. -/
theorem selectedPositionColumn_planeProbe_of_comparison_and_cornerBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (U : ℝ → NativePositionWords labels)
        (plane : NativePositionPlaneWords labels κ ρ R),
      (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (plane 0).val).toReal < 1/(4*θ) →
      (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
        (labels.directions m) (U L m - (plane m).val)) atTop (𝓝 0)) →
      ∀ (x : ∀ L, Alg (irDim (packet7InitialRadius D) L)) {B : ℝ≥0∞}, B ≠ ⊤ →
      let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let index := {L : ℝ // 0 < L}
      let period := comap (Subtype.val : index → ℝ) atTop
      let rows (L : index) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionColumnRowsT labels D g w j L.val (U L.val) (x L.val) 1
      let mass (L : index) (a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1)
          (v : VectorMeasure ((Fin (next.degree 1 a) ⊕ Fin 1) → ℝ × ℝ) ℂ) :=
        haveI : Fact (0 < (R/2)*T L.val) :=
          ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
            (mul_pos (half_pos (packet7InitialRadius_pos D)) L.property)⟩
        nativeJetMass (T L.val) κ ρ (R/2) (R/2) (next.directions 1 a) v
      let N L := ∑' a : {a : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
        ∀ c : NativePositionLocalLabel 1, a ≠ .contact c}, mass L a.val (rows L a.val)
      (∀ᶠ L in period, N L ≤ B ∧
        (∑' a, mass L a (rows L a)) ≤
          (1 + ENNReal.ofReal (12 * (Real.pi / (T L.val * (R/2))))) * N L) →
      Tendsto (fun L => nativeOutgoingProbe D g w L (j+1)
        (nativeReceivingTransfer D g L j (x L))) atTop
        (𝓝 (nativePositionPlaneMarkedTaylorContact labels D g j (fun m => (plane m).val)
          (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g (j+1))) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hContact⟩ :=
    selectedPositionMarkedPair_tendsto_plane_of_incomingComparison P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j D R T hz hζ hin hout κ ρ hκ hcap hρ I labels hDirs U plane hMass hCmp
    x B hB next index period rows mass N hBudget
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  obtain ⟨u, hu, hPair⟩ :=
    nativePositionWords_comparison_of_sector_limits labels T κ ρ R hκ.le hρpos.le U plane hCmp
  have hEq : ∀ᶠ L in atTop, (fun m => (u L m).val) = U L := hu.mono fun _ hL => funext hL
  have hIndex : Tendsto (Subtype.val : index → ℝ) period atTop := tendsto_comap
  have hp := (hContact i g j w hz hζ hin hout κ ρ hκ hcap hρ labels hDirs u plane hκ.le
    hMass hPair).2
  refine hp x hB ?_
  filter_upwards [hBudget, hIndex.eventually hEq] with L hL hU
  change N L ≤ B ∧ _ at hL
  simpa only [hU] using hL

end TiltedIsing.Impl.Reference.Packet7R1
