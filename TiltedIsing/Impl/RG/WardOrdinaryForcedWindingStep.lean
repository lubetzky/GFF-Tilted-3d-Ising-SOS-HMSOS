-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryVolumeForcing
public import TiltedIsing.Impl.RG.WardOrdinaryInputAmplification
import TiltedIsing.Impl.Reference.LabelledComparisonNorm
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The plane shell with its signed Taylor contacts in the same units
as the native torus shell. -/
@[expose] noncomputable def wardOrdinaryPlaneShellWithContacts
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (U : NativePositionWords labels) :
    NativePositionWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels) :=
  let contacts m l := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
    nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) U m l -
      nativePositionKineticContacts D g (j+1) m l
  nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U contacts

/-- A common torus shell has uniform input amplification and its
same-input plane comparison gains the signed winding factor. -/
theorem selectedWardOrdinaryShell_forcedWindingStep
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ η κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < η ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ β C c : ℝ, 0 ≤ β ∧ 0 ≤ C ∧ 0 < c ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels)
        (ρ : ℝ), 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      let ζ := nativeDivisor D g (j+1)
      ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 9/8 →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ l, IsFiniteMeasure (U 0 l).variation) →
      let mass := nativeJetFamilyMass (labels.degree 0) T κ ρ R R (labels.directions 0)
      let plane := nativeJetPlaneFamilyMass (labels.degree 0) (κ+η) ρ R R (labels.directions 0) (V 0)
      ENNReal.ofReal θ*(mass (U 0)+plane) ≤ 1/2 →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
        (nativePositionShellRowsT_withContacts labels D g j L U 0 -
          wardOrdinaryPlaneShellWithContacts labels D g j V 0) ≤
        ENNReal.ofReal β * mass (U 0-V 0) +
          ENNReal.ofReal (C*Real.exp (-c*Real.sqrt (R*L)))*plane := by
  obtain ⟨θf, Γf, η, κf, hθf, hΓf, hη, hκf, hForce⟩ := selectedWardOrdinaryVolume_forcing_le_of_activity P
  obtain ⟨θa, Γa, κa, hθa, hΓa, hκa, hAmp⟩ := selectedWardOrdinaryShell_amplification_le_of_activity P
  let θ := max θf θa
  let Γ := max Γf Γa
  have hθ : 0 < θ := hθf.trans_le (le_max_left ..)
  refine ⟨θ, Γ, η, min κf κa, hθ, hΓf.trans (le_max_left ..), hη, lt_min hκf hκa, ?_⟩
  intro κ hκ hCap
  obtain ⟨F, hF, c, hc, hFrc⟩ := hForce κ hκ (hCap.trans (min_le_left ..))
  obtain ⟨B, hB, hAmpl⟩ := hAmp κ hκ (hCap.trans (min_le_right ..))
  refine ⟨B.toReal, F.toReal, c, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, hc, ?_⟩
  intro i g j D R hz L hRL T _ _ _ I labels U V ρ hρ hRes ζ hζ hDiv hDirs hU mass plane hSmall out
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hRL) hR.le
  have hFin : mass (U 0)+plane < ⊤ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hSmall
  let w (l : I 0) := ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂(V 0 l).variation
  have hSlots (l : I 0) : Nonempty (Fin (labels.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, labels.positive 0 l⟩⟩
  have hW (l : I 0) : w l < ⊤ := by
    have hTerm := (ENNReal.le_tsum (f := fun l =>
      ENNReal.ofReal (ρ^(labels.degree 0 l)*(Real.sqrt R)^(labels.degree 0 l)*
        R^(ordinaryJetOrder (labels.directions 0 l))/R^2)*w l) l).trans_lt
      (le_add_self.trans_lt hFin)
    exact ENNReal.lt_top_of_mul_ne_top_right hTerm.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hV (l : I 0) : IsFiniteMeasure (V 0 l).variation := by
    letI : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) := hSlots l
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le (κ+η) (by positivity) (R • x)).trans_lt (hW l)
  have hProj : mass (V 0) ≤ plane := by
    have h := nativeJetFamilyMassAt_le_plane (labels.degree 0) hSlots T κ ρ R R hκ.le
      (labels.directions 0) (V 0)
    have hMono : nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
        (labels.directions 0) (V 0) ≤ plane := by
      unfold nativeJetPlaneFamilyMass plane
      refine ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl ?_
      letI : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) := hSlots l
      exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter _ _ (by linarith) _
    exact (by simpa only [mass, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)] using h :
      mass (V 0) ≤ _).trans hMono
  have hRA : 16*Real.sqrt Γa ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γf Γa)) (by norm_num)).trans hRes
  have hRF : 16*Real.sqrt Γf ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γf Γa)) (by norm_num)).trans hRes
  have hGram : Γf ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓf)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by nlinarith [Real.sqrt_nonneg Γf]) 2
  have hField : ρ*Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4*ρ := by
    rw [mul_comm ρ]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by linarith)) hρ.le
  have hA := hAmpl i g j hz hL labels U V ρ hρ hRA hDiv hDirs hU hV
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) (add_le_add le_rfl hProj)).trans hSmall)
  have hS := hFrc i g j hz L hRL labels V ρ ρ hρ hρ hζ (by linarith) hGram
    (by linarith) hDirs hW
    ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left ..)) le_add_self).trans hSmall)
  let F₁ (Y : NativePositionWords labels) := nativePositionShellRowsT_withContacts labels D g j L Y 0
  let F₂ := wardOrdinaryPlaneShellWithContacts labels D g j V 0
  have hTri := nativeJetFamilyMass_sub_le (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
    (F₁ U) (F₁ V) F₂
  refine hTri.trans (add_le_add ?_ ?_)
  · rw [ENNReal.ofReal_toReal hB.ne]
    exact hA
  · simpa only [F₁, F₂, wardOrdinaryPlaneShellWithContacts,
      nativeJetPlaneFamilyMass, plane, out, T, R, D, Nat.add_zero, Fin.val_zero, Pi.sub_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hF.ne] using hS

end TiltedIsing.Impl.RG.Weak51.WardMerger
