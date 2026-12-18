-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryInputDifference
public import TiltedIsing.Impl.Reference.PositionTorusOrdinaryContraction
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Weak and sharp one-step bounds with the same-input forcing term -/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The price of changing the torus input is separated from the
finite-period error of applying both shells to the frozen plane input.
With the unary and connected reserves the only linear loss above the
three-quarter contraction lies in the relevant rows and contacts. -/
theorem selectedPositionOrdinaryShell_forcedStep
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let t := packet7InitialRadius D/2
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 201/200 →
      ∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < t*L)] [Fact (0 < R*(t*L))] [Fact (0 < (R/2)*(t*L))]
          {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
          (U V : NativePositionPeriodWords labels (t*L) κ ρ R),
        (∀ m l k, (labels.directions m l k).length ≤ 2) →
        let inputMass := nativeJetFamilyMass (labels.degree 0) (t*L) κ ρ R R (labels.directions 0)
        let u := (U 0).val
        let v := (V 0).val
        let Δ := inputMass (u - v)
        let Δrel := ∑' l, if NativePositionIrrelevantLabel labels 0 l then 0 else
          nativeJetMass (t*L) κ ρ R R (labels.directions 0 l) (u l - v l)
        let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let M := nativeJetFamilyMass (out.degree 0) (t*L) κ ρ (R/2) (R/2) (out.directions 0)
        let T (Y : NativePositionPeriodWords labels (t*L) κ ρ R) :=
          nativePositionShellRowsT_withContacts labels D g j L (fun m => (Y m).val) 0
        let a := fun m l =>
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1))
            (fun m => (V m).val) m l - nativePositionKineticContacts D g (j+1) m l
        let Q := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j (fun m => (V m).val) a 0
        let forcing := M (T V - Q)
        inputMass u + inputMass v ≤ ENNReal.ofReal (1/(2*θ)) →
        M (T U - Q) ≤ C * Δ + forcing ∧
        (ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionTorusTrimCost κ) ≤ 1/25 →
        320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
          (inputMass u + inputMass v) ≤ 1/25 →
        M (T U - Q) ≤ ENNReal.ofReal (decay (3/4)) * Δ +
          (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * Δrel + C * Δ + forcing)) := by
  obtain ⟨θW, ΓW, κW, hθW, hΓW, hκW, hWeak⟩ := selectedPositionTorusOrdinaryShell_uniform_inputDifference P
  obtain ⟨θS, ΓS, κS, hθS, hΓS, hκS, hSharp⟩ := selectedPositionTorusOrdinaryShell_difference_le_of_smallDisc P
  let θ := max θW θS
  let Γ := max ΓW ΓS
  have hθ : 0 < θ := hθW.trans_le (le_max_left ..)
  refine ⟨θ, Γ, min κW κS, hθ, hΓW.trans (le_max_left ..), lt_min hκW hκS, ?_⟩
  intro j κ ρ hκ hCap hDegree
  have hDegree' (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hDegree
  have hρ : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓW))).trans_le (hDegree' ΓW (le_max_left ..))
  obtain ⟨C, hC, hBound⟩ := hWeak j κ ρ hκ (hCap.trans (min_le_left ..)) (hDegree' ΓW (le_max_left ..))
  refine ⟨C, hC, ?_⟩
  intro i g D R t hz hζ hd hInv L hL _ _ _ I labels U V hDirs inputMass u v Δ Δrel out M T a Q forcing hSmall
  have hPair (θ' : ℝ) (hθ' : 0 < θ') (hθ'θ : θ' ≤ θ) :
      inputMass u + inputMass v ≤ ENNReal.ofReal (1/(2*θ')) :=
    hSmall.trans (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hθ'θ (by norm_num))))
  have hWeakUV : M (T U - T V) ≤ C * Δ :=
    hBound i g hz hζ hd (hInv.trans (by norm_num)) hL labels U V hDirs (hPair θW hθW (le_max_left ..))
  have hTri : M (T U - Q) ≤ M (T U - T V) + forcing :=
    nativeJetFamilyMass_sub_le (out.degree 0) (t*L) κ ρ (R/2) (R/2) (out.directions 0) (T U) (T V) Q
  refine ⟨hTri.trans (add_le_add hWeakUV le_rfl), fun hUnary hConnected => ?_⟩
  let E := ∑' l, max (nativeJetMass (t*L) κ ρ R R (labels.directions 0 l) (u l))
    (nativeJetMass (t*L) κ ρ R R (labels.directions 0 l) (v l))
  have hE : E ≤ inputMass u + inputMass v := by
    unfold E inputMass nativeJetFamilyMass
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun l => max_le le_self_add le_add_self
  have hAct : ENNReal.ofReal θS * E ≤ 1/2 := by
    calc
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (1/(2*θ)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) (hE.trans hSmall)
      _ = ENNReal.ofReal (1/2 : ℝ) := by
        rw [← ENNReal.ofReal_mul hθ.le]
        congr 1
        field_simp
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hTrim : 0 ≤ nativePositionTorusTrimCost κ := by unfold nativePositionTorusTrimCost; positivity
  have hUnary' : ENNReal.ofReal (512 * ΓS / ρ^2 * nativePositionTorusTrimCost κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hUnary
    gcongr
    exact le_max_right _ _
  have hDegreeS : 16 * Real.sqrt ΓS ≤ ρ := by
    have h := hDegree' ΓS (le_max_right ..)
    linarith [Real.sqrt_nonneg ΓS]
  have hConn' : 320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θS * E ≤ 1/25 :=
    (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_max_right ..))) hE).trans hConnected
  let rows (Y : NativePositionPeriodWords labels (t*L) κ ρ R) : NativePositionWords labels :=
    fun m => (Y m).val
  let atContacts (Y : NativePositionPeriodWords labels (t*L) κ ρ R) m l :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT (t*L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) (rows Y) m l -
    nativePositionKineticContacts D g (j+1) m l
  let bc (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0) :=
    nativeJetMass (t*L) κ ρ (R/2) (R/2) (out.directions 0 l) (T U l - T V l)
  have hContact : (∑' l : NativePositionLocalLabel 0, bc (.contact l)) ≤ M (T U - T V) := by
    change _ ≤ ∑' l, bc l
    rw [nativePositionShellLabel_tsum]
    exact le_add_left le_add_self
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hShell := hSharp i g j hz hζ hInv κ hκ (hCap.trans (min_le_right ..)) ρ hρ hDegreeS hUnary'
    hL labels nativePositionLocalWordLabels (rows U) (rows V) (atContacts U) (atContacts V) hDirs
    (nativePosition_spatialVariation_lt_top_of_finiteFamily labels (t*L) κ ρ R hρ hR U)
    (nativePosition_spatialVariation_lt_top_of_finiteFamily labels (t*L) κ ρ R hρ hR V) hAct hConn'
  have hSharpUV : M (T U - T V) ≤ ENNReal.ofReal (decay (3/4)) * Δ +
      32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * Δrel + C * Δ :=
    hShell.trans (add_le_add le_rfl (hContact.trans hWeakUV))
  exact (hTri.trans (add_le_add hSharpUV le_rfl)).trans_eq (by ac_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
