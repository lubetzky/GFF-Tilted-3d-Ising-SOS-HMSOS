-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactSummability
import TiltedIsing.Impl.RG.SelectedFiniteWindowLinearSteinerSeed
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic

/-! # Seed ratio and restored quartic prices for the grouped induction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The incoming ratio at the seed is linear on the actual joint
physical-period and cutoff tail. -/
theorem selectedStagedSeedRatio_le_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Z d : ℝ, 0 < Z ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          ‖zAt ⟨packet7C3SelectedChart P i,L,hL,M⟩ g 0‖ ≤ Z*|g| := by
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,H⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K isCompact_Icc hpos
  obtain ⟨d₀,C,hd₀,hC,Hnative⟩ := selectedNativeUV_kinetic_le P
  refine ⟨C+1,min (γ*s.val^2) d₀,by positivity,lt_min (mul_pos hγ (pow_pos s.property 2)) hd₀,?_⟩
  intro i g hg
  rcases eq_or_ne g 0 with rfl | hgz
  · exact Eventually.of_forall fun L hL => Eventually.of_forall fun M => by
      simp [finiteWindow_zAt_zero_at_zero_coupling]
  let D := packet7C3SelectedChart P i
  have hg' : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    refine (norm_selected_div_discriminant_le P i (g : ℂ)).trans_lt ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (div_lt_iff₀ (pow_pos s.property _)).mpr (hg.trans_le (min_le_left ..))
  have hgNative : ‖(g : ℂ)‖ < d₀ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hg.trans_le (min_le_right (γ*s.val^2) d₀)
  have hNative : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ C*|g| := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      (Hnative i (g : ℂ) hgNative).1
  filter_upwards [H D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    g hg' (|g|) (abs_pos.mpr hgz)] with L hL
  intro hLpos
  filter_upwards [hL hLpos] with M hM
  calc
    _ ≤ _ := norm_le_norm_sub_add _ (nativeStepRatio D (g : ℂ) 0)
    _ ≤ |g|+C*|g| := add_le_add hM.le hNative
    _ = _ := by ring

/-- With the quadratic contacts cancelled, the restored atom price is
directly linear in the undivided cut mass. This bounds the first shared
atom before the guarded quartic bootstrap supplies a trajectory cap. -/
theorem finiteWindowStagedQuarticAtomPrice_le_of_pretrimMass
    (w : Window) (g : ℝ) (j : ℕ) (κ a ρ : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (U : SelectedPlaneWords) :
    let R := stagedScale j
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio w.D j z) U p.2
    let mass := nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs Y
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    let A (l : NativePositionLocalLabel 0) :=
      (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U l p) -
        finiteWindowKineticContacts z' 0 l
    let Δ : ℂ := (packet7C3Parameters w.D).sqrtDisc
    let q := Δ^2 * A lab
    let C := ENNReal.ofReal ((201/200 : ℝ)^2) *
      (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹))
    mass < ⊤ → ‖(1+z')⁻¹‖ ≤ 201/200 →
    A = nativePositionPrescribedQuarticContacts w.D q 0 →
    ‖q‖ₑ ≤ (‖Δ‖ₑ^2*C)*mass ∧
    (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2)
      (nativePositionLocalWordLabels.directions 0 l)) * ‖A l‖ₑ) ≤
        (ENNReal.ofReal (ρ^4)*C)*mass := by
  classical
  intro R z z' I K dirs Y mass lab A Δ q C hMass hDiv hA
  let read := ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j U lab p
  have hRead : ‖read‖ₑ ≤
      (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹))*mass :=
    enorm_tsum_le_tsum_enorm.trans
      (finiteWindowGroupedPlaneOrdinaryContact_enorm_tsum_le_of_pretrimMass
        w.D z j κ a hκ ha U hMass lab)
  have hScaled (p : I) : finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab p =
      (1+z')⁻¹^2 * finiteWindowGroupedPlaneOrdinaryContact w.D z 1 j U lab p := by
    unfold finiteWindowGroupedPlaneOrdinaryContact
    rw [nativePositionContactAmplitude_eq_rescale, show
      nativePositionLocalWordLabels.degree 0 lab / 2 = 2 by dsimp only [lab]; decide]
  have hAlab : A lab = (1+z')⁻¹^2 * read := by
    have hzLab : finiteWindowKineticContacts z' 0 lab = 0 := rfl
    simp only [A,hzLab,sub_zero,hScaled,tsum_mul_left,read]
  have hDiv' : ‖(1+z')⁻¹‖ₑ^2 ≤ ENNReal.ofReal ((201/200 : ℝ)^2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hDiv _)
  have hPrice : ‖A lab‖ₑ ≤ C*mass := by
    rw [hAlab,enorm_mul,enorm_pow]
    exact (mul_le_mul' hDiv' hRead).trans_eq (mul_assoc _ _ _).symm
  refine ⟨?_,?_⟩
  · change ‖Δ^2 * A lab‖ₑ ≤ _
    rw [enorm_mul,enorm_pow]
    exact (mul_le_mul' le_rfl hPrice).trans_eq (mul_assoc _ _ _).symm
  · rw [Finset.sum_eq_single lab]
    · have hWeight : nativeJetContactWeight 0 ρ (R/2)
          (nativePositionLocalWordLabels.directions 0 lab) = ρ^4 := by
        change nativeJetContactWeight 0 ρ (R/2) (fun _ : Fin 4 => []) = ρ^4
        have hR : 0 < R/2 := half_pos (stagedScale_pos j)
        unfold nativeJetContactWeight
        simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
        rw [show (Real.sqrt (R/2))^4 = (R/2)^2 by
            rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hR.le],
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne'), max_eq_right (by positivity)]
      rw [hWeight]
      exact (mul_le_mul' le_rfl hPrice).trans_eq (mul_assoc _ _ _).symm
    · intro l _ hl
      have hZero : A l = 0 := by
        rw [hA]
        cases l with
        | inl _ => rfl
        | inr β =>
          simp only [nativePositionPrescribedQuarticContacts,Fin.cases_zero,
            ite_eq_right (fun he => hl (congrArg Sum.inr he))]
      rw [hZero,enorm_zero,mul_zero]
    · simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
