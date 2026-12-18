-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.Reference.PositionOrdinaryTrackComparison
public import TiltedIsing.Impl.Reference.PositionTorusTrack
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.PositionOrdinarySector
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import Mathlib.Tactic

/-! # The successor comparison on the ordinary position tracks -/

public section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary comparison step uses the ordinary mass and comparison
alone. The normalized raw Taylor contacts converge, and their identification
with the prescribed contacts then propagates the comparison. -/
theorem selectedPositionOrdinaryTrack_contacts_and_comparison_succ_of_ordinaryComparison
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
      let M := nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ R R
        ((labels j).directions 0) (Y j 0)
      M < ⊤ → M.toReal < 1/(4*θ) →
      Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ R R
        ((labels j).directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) →
      let S := {L : ℝ // 0 < L}
      let qT (L : S) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (T L.val) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          (nativeDivisor D g j) (nativeDivisor D g (j+1)) (U j L.val)
      let qP := nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j)
      (∀ lab : NativePositionLocalLabel 0,
        Tendsto (fun L : S => qT L 0 lab) (comap Subtype.val atTop) (𝓝 (qP 0 lab))) ∧
      ((∀ lab : NativePositionLocalLabel 0,
        qP 0 lab - nativePositionKineticContacts D g (j+1) 0 lab =
          nativePositionPrescribedContacts D g w (j+1) 0 lab) →
      Tendsto (fun L => nativeJetFamilyMassAt ((labels (j+1)).degree 0) (T L) κ ρ
        (((2 : ℝ)^(j+1))⁻¹) (((2 : ℝ)^(j+1))⁻¹) ((labels (j+1)).directions 0)
        (U (j+1) L 0 - Y (j+1) 0)) atTop (𝓝 0)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hShell⟩ :=
    selectedPositionOrdinaryShell_tendsto_of_incomingComparison P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j base u v D R T labels U Y hd hz hζ hin hout κ ρ hκ hcap hρ M hM
    hActivity hCmp S qT qP
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hSlots (l : (nativePositionTrackLabels base j).1 0) :
      Nonempty (Fin ((labels j).degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩
  have hFin := nativeJetFamilyMassAt_price_eventually_le_of_comparison
    ((labels j).degree 0) ((labels j).even 0) hSlots ((labels j).directions 0)
    T κ ρ ρ R hκ.le hρpos.le le_rfl (fun L => U j L 0) (Y j 0) hCmp 1 (by simp)
  let Yf : NativePositionPlaneWords (labels j) κ ρ R :=
    Fin.cases ⟨Y j 0, hM⟩ (fun _ => ⟨0, by simp [nativeJetPlaneFamilyMass]⟩)
  let Uf (L : ℝ) : NativePositionPeriodWords (labels j) (T L) κ ρ R :=
    Fin.cases (if hh : nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ R R
      ((labels j).directions 0) (U j L 0) < ⊤ then ⟨U j L 0, hh⟩ else 0) (fun _ => 0)
  have hU : ∀ᶠ L in atTop, (Uf L 0).val = U j L 0 := hFin.mono fun L hL => by
    have hf := hL.trans_lt (ENNReal.add_lt_top.2 ⟨hM, ENNReal.one_lt_top⟩)
    exact congrArg Subtype.val (dite_eq_left hf)
  have hCmp' : Tendsto (fun L => ∑ m : Fin 2,
      nativeJetFamilyRealNorm m.val ((labels j).degree m) (T L) κ ρ R R
        ((labels j).directions m) (Uf L m -
          nativePositionPlaneWordsAtPeriod (labels j) (T L) κ ρ R hκ.le Yf m))
      atTop (𝓝 0) := by
    have hReal := ENNReal.continuousAt_toReal ENNReal.zero_ne_top |>.tendsto.comp hCmp
    simp only [ENNReal.toReal_zero] at hReal
    refine hReal.congr' ?_
    filter_upwards [hU] with L hL
    have hZero : nativePositionPlaneWordsAtPeriod (labels j) (T L) κ ρ R hκ.le Yf 1 = 0 :=
      Subtype.ext (by rfl)
    rw [Fin.sum_univ_two, hZero, show Uf L 1 = 0 from rfl, sub_zero]
    simp only [nativeJetFamilyRealNorm, show (0 : nativeJetFiniteFamilies 1
      ((labels j).degree 1) (T L) κ ρ R R ((labels j).directions 1)).val = 0 from rfl]
    have hZeroMass : nativeJetFamilyMassAt (m := 1) ((labels j).degree 1) (T L) κ ρ R R
        ((labels j).directions 1) 0 = 0 := by
      unfold nativeJetFamilyMassAt
      split <;> simp [nativeJetFamilyMass, nativeJetMass]
    rw [hZeroMass, ENNReal.toReal_zero, add_zero]
    change _ = (nativeJetFamilyMassAt _ _ _ _ _ _ _
      ((Uf L 0).val - Y j 0)).toReal
    rw [hL]
    rfl
  have h := hShell i g j hz hζ hin hout κ ρ hκ hcap hρ (labels j)
    (nativePositionTrackLabels_directions_length_le_two base hd j) Uf Yf hκ.le hActivity hCmp'
  have hIndex : Tendsto (Subtype.val : S → ℝ) (comap Subtype.val atTop) atTop := tendsto_comap
  refine ⟨?_, ?_⟩
  · intro lab
    have hLim := nativePositionOrdinaryTaylorContact_tendsto_of_shellComparison (labels j) D g j
      κ ρ hρpos (fun L m => (Uf L m).val) (fun m => (Yf m).val) h lab
    have hValue : nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1))
        (fun m => (Yf m).val) 0 lab = qP 0 lab :=
      nativePositionShellTaylorContacts_zero_congr _ _ _ _ _ _ _ rfl _
    dsimp only at hLim
    rw [hValue] at hLim
    refine hLim.congr' ?_
    filter_upwards [hIndex.eventually hU] with L hL
    let : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let : Fact (0 < R*T L.val) := ⟨mul_pos (by dsimp [R]; positivity) Fact.out⟩
    exact nativePositionShellTaylorContacts_zero_congr _ _ _ _ _ _ _ hL _
  intro hContacts
  dsimp only at h
  have hmap : map (Subtype.val : S → ℝ) (comap Subtype.val atTop) = atTop := by
    rw [Filter.map_comap, Subtype.range_coe_subtype, inf_eq_left, le_principal_iff]
    exact Ioi_mem_atTop 0
  rw [← hmap, tendsto_map'_iff]
  refine h.congr' ?_
  filter_upwards [hIndex.eventually hU] with L hL
  have hT : 0 < T L.val := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRnext : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by rw [pow_succ, mul_inv_rev]; dsimp [R]; ring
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
  let Y' : NativePositionWords (labels j) := fun m => (Yf m).val
  let a (V : NativePositionWords (labels j)) (m : Fin 2) (lab : NativePositionLocalLabel m) :=
    nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) V m lab -
      nativePositionKineticContacts D g (j+1) m lab
  have hY0 : Y' 0 = Y j 0 := rfl
  have hP :
      nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j Y' (a Y') 0 =
        nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (Y j) (a (Y j)) 0 :=
    (ordinaryPlaneRows_congr_contacts (labels j) D g j Y' _ _ fun l => by
      dsimp only [a]
      rw [nativePositionShellTaylorContacts_zero_congr _ _ _ _ _ Y' (Y j) hY0]).trans
      (nativePositionShellRowsP_zero_congr (labels j) nativePositionLocalWordLabels
        D g j Y' (Y j) _ (congrFun hY0))
  let : Fact (0 < T L.val) := ⟨hT⟩
  let : Fact (0 < R*T L.val) := ⟨mul_pos hR hT⟩
  have hT0 := nativePositionShellRowsT_withContacts_zero_congr (labels j)
    D g j L.val (fun m => (Uf L.val m).val) (U j L.val) hL
  simp only [Function.comp_apply, hRnext, nativeJetFamilyMassAt,
    dite_eq_left (mul_pos (half_pos hR) hT), hTor]
  rw [hT0, hP, hPlane]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
