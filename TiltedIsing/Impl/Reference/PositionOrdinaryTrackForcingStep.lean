-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryForcedStep
public import TiltedIsing.Impl.Reference.PositionUniformForcingRecurrence
public import TiltedIsing.Impl.Reference.PositionTorusTrack
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import all TiltedIsing.Impl.Reference.PositionOrdinaryTrackComparison
import TiltedIsing.Impl.Reference.PositionOrdinarySector
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Uniform comparison and sharp forcing along the ordinary tracks -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary signed track comparison is uniform at each fixed depth
on the same coupling set. The sharp recurrence then has a forcing term
that tends uniformly to zero at each depth. -/
theorem selectedPositionOrdinaryTracks_uniformComparison_of_forcing
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (κ ρ : ℝ),
      0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ∀ (K : Set ℂ) (u : K → ℝ → NativePositionWords base.2) (v : K → NativePositionWords base.2)
        (B margin : ℝ≥0∞), 0 < margin →
      B + B + margin ≤ ENNReal.ofReal (1/(2*θ)) →
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U (g : K) := nativePositionTorusTrack base D g.val 0 (u g)
      let Y (g : K) := nativePositionPlaneTrack base D g.val 1 0 (v g)
      let Δ j L (g : K) := nativeJetFamilyMassAt ((labels j).degree 0) (t*L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U g j L 0 - Y g j 0)
      let signed j (g : K) m l :=
        nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g.val j)
          nativePositionTrimGeometryP (nativeDivisor D g.val j) (nativeDivisor D g.val (j+1)) (Y g j) m l -
        nativePositionKineticContacts D g.val (j+1) m l
      let F j (L : ℝ) (g : K) :=
        if h : 0 < t*L then
          haveI : Fact (0 < t*L) := ⟨h⟩
          haveI : Fact (0 < R j*(t*L)) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) h⟩
          let out := nativePositionShellWordLabels (labels j) nativePositionLocalWordLabels
          nativeJetFamilyMassAt (out.degree 0) (t*L) κ ρ (R j/2) (R j/2) (out.directions 0)
            (nativePositionShellRowsT_withContacts (labels j) D g.val j L (Y g j) 0 -
              nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g.val j (Y g j) (signed j g) 0)
        else 0
      (∀ g : K, ∀ j, ‖nativeStepRatio D g.val j‖ ≤ 1/201) →
      (∀ (g : K) j l, signed j g 0 l = nativePositionPrescribedContacts D g.val 1 (j+1) 0 l) →
      (∀ (g : K) j, nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ B) →
      (∀ ε > 0, ∀ᶠ L in atTop, ∀ g, Δ 0 L g ≤ ε) →
      (∀ j ε, 0 < ε → ∀ᶠ L in atTop, ∀ g, F j L g ≤ ε) →
      (∀ j ε, 0 < ε → ∀ᶠ L in atTop, ∀ g, Δ j L g ≤ ε) ∧
      (ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionTorusTrimCost κ) ≤ 1/25 →
       320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
         (B + B + margin) ≤ 1/25 →
       ∃ G : ℕ → ℝ → K → ℝ≥0∞,
        (∀ j ε, 0 < ε → ∀ᶠ L in atTop, ∀ g, G j L g ≤ ε) ∧
        ∀ j, ∀ᶠ L in atTop, ∀ g, Δ (j+1) L g ≤ ENNReal.ofReal (decay (3/4)) * Δ j L g + G j L g) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionOrdinaryShell_forcedStep P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i base κ ρ hκ hCap hDegree hBase K u v B margin hMargin hSmall
    D t R labels U Y Δ signed F hz hContacts hPlane hSeed hForce
  have ht : 0 < t := packet7InitialRadius_half_pos D
  have hR (j : ℕ) : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
  have hB : B < ⊤ := (le_self_add.trans le_self_add).trans_lt (hSmall.trans_lt ENNReal.ofReal_lt_top)
  choose C hC hBudget using fun j : ℕ => hStep j κ ρ hκ hCap hDegree
  let extra j := 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + C j
  have hExtra j : extra j < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top, hC j⟩
  have hLocal (j : ℕ) : ∀ᶠ L in atTop, ∀ g, Δ j L g ≤ margin →
      Δ (j+1) L g ≤ C j * Δ j L g + F j L g ∧
      (ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionTorusTrimCost κ) ≤ 1/25 →
       320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
         (B+B+margin) ≤ 1/25 →
       Δ (j+1) L g ≤ ENNReal.ofReal (decay (3/4)) * Δ j L g + (extra j * Δ j L g + F j L g)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL g hDiff
    have hPos : 0 < t*L := mul_pos ht hL
    let : Fact (0 < t*L) := ⟨hPos⟩
    let : Fact (0 < R j*(t*L)) := ⟨mul_pos (hR j) hPos⟩
    let : Fact (0 < (R j/2)*(t*L)) := ⟨mul_pos (half_pos (hR j)) hPos⟩
    let M := nativeJetFamilyMass (m := (0 : Fin 2).val) ((labels j).degree 0) (t*L) κ ρ (R j) (R j) ((labels j).directions 0)
    have hMv : M (Y g j 0) ≤ B := by
      have h := nativeJetFamilyMassAt_le_plane ((labels j).degree 0)
        (fun l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩) (t*L) κ ρ (R j) (R j) hκ.le
        ((labels j).directions 0) (Y g j 0)
      simp only [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*(t*L))] at h
      exact h.trans (hPlane g j)
    have hΔ : M (U g j L 0 - Y g j 0) = Δ j L g := by
      simp only [Δ, M, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*(t*L))]
    have hMu : M (U g j L 0) ≤ margin + B := by
      have h := nativeJetFamilyMass_sub_le ((labels j).degree 0) (t*L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U g j L 0) (Y g j 0) 0
      simp only [Pi.zero_apply, sub_zero] at h
      exact h.trans (add_le_add (hΔ.trans_le hDiff) hMv)
    let Uf : NativePositionPeriodWords (labels j) (t*L) κ ρ (R j) :=
      Fin.cases ⟨U g j L 0, by
        change nativeJetFamilyMassAt _ _ _ _ _ _ _ _ < ⊤
        rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*(t*L))]
        exact hMu.trans_lt (ENNReal.add_lt_top.mpr ⟨le_add_self.trans_lt
          (hSmall.trans_lt ENNReal.ofReal_lt_top), hB⟩)⟩ (fun _ => 0)
    let Yf : NativePositionPeriodWords (labels j) (t*L) κ ρ (R j) :=
      Fin.cases ⟨Y g j 0, by
        change nativeJetFamilyMassAt _ _ _ _ _ _ _ _ < ⊤
        rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*(t*L))]
        exact hMv.trans_lt hB⟩ (fun _ => 0)
    have hMassSum : M (Uf 0).val + M (Yf 0).val ≤ B+B+margin :=
      (add_le_add hMu hMv).trans_eq (by ac_rfl)
    have hTor (A A' : NativePositionWords (labels j)) (hA : A 0 = A' 0) :
        nativePositionShellRowsT_withContacts (labels j) D g.val j L A 0 =
          nativePositionShellRowsT_withContacts (labels j) D g.val j L A' 0 :=
      nativePositionShellRowsT_withContacts_zero_congr (labels j) D g.val j L A A' hA
    let a (V : NativePositionWords (labels j)) m l :=
      nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g.val j)
        nativePositionTrimGeometryP (nativeDivisor D g.val j) (nativeDivisor D g.val (j+1)) V m l -
      nativePositionKineticContacts D g.val (j+1) m l
    let Y' : NativePositionWords (labels j) := fun m => (Yf m).val
    have hP :
        nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g.val j Y' (a Y') 0 =
          nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g.val j (Y g j) (signed j g) 0 :=
      (ordinaryPlaneRows_congr_contacts (labels j) D g.val j Y' _ _ fun l => by
        dsimp only [a, signed]
        rw [nativePositionShellTaylorContacts_zero_congr _ _ _ _ _ Y' (Y g j) rfl]).trans
        (nativePositionShellRowsP_zero_congr (labels j) nativePositionLocalWordLabels
          D g.val j Y' (Y g j) _ (fun _ => rfl))
    have hPNext : nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g.val j (Y g j)
        (signed j g) 0 = Y g (j+1) 0 := by
      refine (ordinaryPlaneRows_congr_contacts (labels j) D g.val j (Y g j) _ _ (hContacts g j)).trans ?_
      simp only [Y, nativePositionPlaneTrack, Nat.zero_add]
      rfl
    have hTNext :
        nativePositionShellRowsT_withContacts (labels j) D g.val j L (fun m => (Uf m).val) 0 =
          U g (j+1) L 0 := by
      refine (hTor (fun m => (Uf m).val) (U g j L) rfl).trans ?_
      let shell (p : ℕ) :=
        haveI : Fact (0 < ((2 : ℝ)^p)⁻¹*(t*L)) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hPos⟩
        nativePositionShellRowsT_withContacts (labels j) D g.val p L (U g j L)
      have hTor0 : U g (j+1) L = shell (0+j) := by
        change nativePositionTorusTrackShell base D g.val 0 j L (U g j L) = _
        unfold nativePositionTorusTrackShell
        exact dite_eq_left hPos
      exact congrFun (hTor0.trans (congrArg shell (Nat.zero_add j))).symm 0
    have hRNext : R (j+1) = R j/2 := by
      simp [R, pow_succ, div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹]
    have hζ : nativeDivisor D g.val (j+1) ≠ 0 := by
      intro hzero
      rw [nativeDivisor_eq_one_add_stepRatio] at hzero
      have h := hz g (j+1)
      rw [show nativeStepRatio D g.val (j+1) = -1 by linear_combination hzero, norm_neg, norm_one] at h
      norm_num at h
    have h := hBudget j i g.val ((hz g j).trans (by norm_num)) hζ
      ((nativeDivisor_inv_norm_le_of_smallStepRatio D g.val j (hz g j)).trans (by norm_num))
      (nativeDivisor_inv_norm_le_of_smallStepRatio D g.val (j+1) (hz g (j+1)))
      hL (labels j) Uf Yf (nativePositionTrackLabels_directions_length_le_two base hBase j)
      (hMassSum.trans hSmall)
    let Δrel := ∑' l, if NativePositionIrrelevantLabel (labels j) 0 l then 0 else
      nativeJetMass (t*L) κ ρ (R j) (R j) ((labels j).directions 0 l) (U g j L 0 l - Y g j 0 l)
    have hRel : Δrel ≤ Δ j L g := by
      rw [← hΔ]
      unfold Δrel M nativeJetFamilyMass
      exact ENNReal.tsum_le_tsum fun l => by split_ifs <;> simp [Pi.sub_apply]
    let out := nativePositionShellWordLabels (labels j) nativePositionLocalWordLabels
    let M' := nativeJetFamilyMass (m := (0 : Fin 2).val) (out.degree 0) (t*L) κ ρ (R j/2) (R j/2)
      (out.directions 0)
    let Z (V : NativePositionPeriodWords (labels j) (t*L) κ ρ (R j)) :=
      nativePositionShellRowsT_withContacts (labels j) D g.val j L (fun m => (V m).val) 0
    let Q := nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g.val j Y' (a Y') 0
    have hAux : M' (U g (j+1) L 0 - Y g (j+1) 0) = Δ (j+1) L g := by
      simp only [Δ, hRNext, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R j/2)*(t*L))]
      rfl
    have hForc : M' (Z Yf - Q) = F j L g := by
      simp only [Z, Q, hP, hTor (fun m => (Yf m).val) (Y g j) rfl, F, dite_eq_left hPos,
        nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R j/2)*(t*L))]
      rfl
    have hNorm : M' (Z Uf - Q) ≤ C j * Δ j L g + M' (Z Yf - Q) ∧
        (ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionTorusTrimCost κ) ≤ 1/25 →
         320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
           (M (U g j L 0) + M (Y g j 0)) ≤ 1/25 →
         M' (Z Uf - Q) ≤ ENNReal.ofReal (decay (3/4)) * Δ j L g +
           (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * Δrel + C j * Δ j L g + M' (Z Yf - Q))) := by
      rw [← hΔ]
      exact h
    rw [hForc, show Z Uf = U g (j+1) L 0 from hTNext,
      show Q = Y g (j+1) 0 from hP.trans hPNext] at hNorm
    refine ⟨hAux.symm.trans_le hNorm.1, fun hun hconn => ?_⟩
    have hs := hNorm.2 hun ((mul_le_mul' le_rfl hMassSum).trans hconn)
    exact (hAux.symm.trans_le hs).trans (by
      dsimp only [extra]
      rw [add_mul]
      exact add_le_add le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl hRel) le_rfl) le_rfl))
  have hUniform := eventually_uniform_difference_of_forcing_and_weakStep Δ F C margin hMargin hC
    hSeed hForce (fun j => (hLocal j).mono fun _ h g hb => (h g hb).1)
  refine ⟨hUniform, fun hun hconn => ⟨fun j L g => extra j * Δ j L g + F j L g, ?_, ?_⟩⟩
  · intro j ε hε
    have hHalf : 0 < ε/2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
    let e := (ε/2)/(extra j+1)
    have hCoeff := ENNReal.add_lt_top.mpr ⟨hExtra j, ENNReal.one_lt_top⟩
    have he : 0 < e := ENNReal.div_pos_iff.mpr ⟨hHalf.ne', hCoeff.ne⟩
    filter_upwards [hUniform j e he, hForce j _ hHalf] with L hΔ hF g
    have h := mul_le_mul' (show extra j ≤ extra j + 1 from le_self_add) (hΔ g)
    have heq : (extra j+1)*e = ε/2 := by
      rw [mul_comm]
      exact ENNReal.div_mul_cancel (by positivity) hCoeff.ne
    exact (add_le_add (h.trans_eq heq) (hF g)).trans_eq (ENNReal.add_halves ε)
  · intro j
    filter_upwards [hLocal j, hUniform j margin hMargin] with L hL hΔ g
    exact (hL g (hΔ g)).2 hun hconn

end TiltedIsing.Impl.Reference.Packet7R1
