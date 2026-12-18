-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryMovingShellLimit
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
public import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # The successor comparison on the ordinary position tracks -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem ordinaryPlaneRows_congr_contacts
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (V : NativePositionWords labels)
    (a b : ∀ m, NativePositionLocalLabel m → ℂ) (h : ∀ l, a 0 l = b 0 l) :
    nativePositionShellRowsP labels nativePositionLocalWordLabels D g j V a 0 =
      nativePositionShellRowsP labels nativePositionLocalWordLabels D g j V b 0 := by
  funext l
  cases l with
  | carry => rfl
  | wick => rfl
  | contact l =>
    simp only [nativePositionShellRowsP, nativePositionShellCoefficients, nativePositionContactAtoms, h l]
    rfl

/-- Identifying the normalized ordinary Taylor contacts with the
prescribed contacts closes the comparison step for the recursive tracks. -/
theorem selectedPositionOrdinaryTrackComparison_succ_of_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := packet7InitialRadius D/2*L
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U := nativePositionTorusTrack base D g 0 u
      let Y := nativePositionPlaneTrack base D g w 0 v
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ (Yf : NativePositionPlaneWords (labels j) κ ρ R)
        (Uf : ∀ L, NativePositionPeriodWords (labels j) (T L) κ ρ R),
      (∀ m, (Yf m).val = Y j m) →
      (∀ᶠ L : ℝ in atTop, ∀ m, (Uf L m).val = U j L m) →
      (nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ R R
        ((labels j).directions 0) (Y j 0)).toReal < 1/(4*θ) →
      (∀ hκ : 0 ≤ κ,
        Tendsto (fun L => ∑ m : Fin 2, nativeJetFamilyRealNorm m.val ((labels j).degree m) (T L)
          κ ρ R R ((labels j).directions m) (Uf L m -
            nativePositionPlaneWordsAtPeriod (labels j) (T L) κ ρ R hκ Yf m))
          atTop (𝓝 0)) →
      (∀ lab : NativePositionLocalLabel 0,
        nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
          nativePositionKineticContacts D g (j+1) 0 lab =
          nativePositionPrescribedContacts D g w (j+1) 0 lab) →
      Tendsto (fun L => nativeJetFamilyMassAt ((labels (j+1)).degree 0) (T L) κ ρ
        (((2 : ℝ)^(j+1))⁻¹) (((2 : ℝ)^(j+1))⁻¹) ((labels (j+1)).directions 0)
        (U (j+1) L 0 - Y (j+1) 0)) atTop (𝓝 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hShell⟩ :=
    selectedPositionOrdinaryShell_tendsto_of_incomingComparison P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j base u v D R T labels U Y hd hz hζ hin hout κ ρ hκ hcap hρ Yf Uf hY hU
    hActivity hCmp hContacts
  have hYe : (fun m => (Yf m).val) = Y j := funext hY
  have hActivity' : (nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ R R
      ((labels j).directions 0) (Yf 0).val).toReal < 1/(4*θ) := by rwa [hY]
  have h := hShell i g j hz hζ hin hout κ ρ hκ hcap hρ (labels j)
    (nativePositionTrackLabels_directions_length_le_two base hd j) Uf Yf hκ.le hActivity' (hCmp hκ.le)
  dsimp only at h
  rw [hYe] at h
  let S := {L : ℝ // 0 < L}
  have hIndex : Tendsto (Subtype.val : S → ℝ) (comap Subtype.val atTop) atTop := tendsto_comap
  have hmap : map (Subtype.val : S → ℝ) (comap Subtype.val atTop) = atTop := by
    rw [Filter.map_comap, Subtype.range_coe_subtype, inf_eq_left, le_principal_iff]
    exact Ioi_mem_atTop 0
  rw [← hmap, tendsto_map'_iff]
  refine h.congr' ?_
  filter_upwards [hIndex.eventually hU] with L hL
  have hT : 0 < T L.val := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRnext : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by rw [pow_succ, mul_inv_rev]; dsimp [R]; ring
  have hUe : (fun m => (Uf L.val m).val) = U j L.val := funext hL
  let shell (p : ℕ) :=
    haveI : Fact (0 < T L.val) := ⟨hT⟩
    haveI : Fact (0 < ((2 : ℝ)^p)⁻¹ * T L.val) := ⟨mul_pos (by positivity) hT⟩
    nativePositionShellRowsT_withContacts (labels j) D g p L.val (U j L.val)
  have hTor0 : U (j+1) L.val = shell (0+j) := by
    change nativePositionTorusTrackShell base D g 0 j L.val (U j L.val) = _
    unfold nativePositionTorusTrackShell
    exact dite_eq_left hT
  have hTor : U (j+1) L.val =
      haveI : Fact (0 < T L.val) := ⟨hT⟩
      haveI : Fact (0 < R*T L.val) := ⟨mul_pos hR hT⟩
      nativePositionShellRowsT_withContacts (labels j) D g j L.val (U j L.val) :=
    hTor0.trans (congrArg shell (Nat.zero_add j))
  have hPlane :
      nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (Y j)
        (fun m lab => nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) m lab -
          nativePositionKineticContacts D g (j+1) m lab) 0 = Y (j+1) 0 := by
    refine (ordinaryPlaneRows_congr_contacts (labels j) D g j (Y j) _
      (nativePositionPrescribedContacts D g w (j+1)) hContacts).trans ?_
    simp only [Y, nativePositionPlaneTrack, Nat.zero_add]
    rfl
  dsimp only [D] at hPlane
  simp only [Function.comp_apply, hRnext, nativeJetFamilyMassAt,
    dite_eq_left (mul_pos (half_pos hR) hT), hTor, hUe, hPlane]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
