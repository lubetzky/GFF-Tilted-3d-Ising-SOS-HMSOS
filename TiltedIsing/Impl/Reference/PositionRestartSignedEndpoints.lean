-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionRestartEndpointDifferences
public import TiltedIsing.Impl.Reference.PositionPlanePureSeed
public import TiltedIsing.Impl.Reference.SelectedQuarticEndpointDefect
import TiltedIsing.Impl.Reference.PlaneGuardedPureScalar
import TiltedIsing.Impl.Reference.SelectedGuardedPureQuartic
import Mathlib.Tactic

/-! # The scalar and prescribed quartic defects on the native receiving prefix -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed shell readouts identify the scalar and prescribed-ratio
quartic defects. Only the already controlled incoming masses are used,
and the error constant is fixed by the seed bound. -/
theorem selectedPositionRestartSignedEndpoints_of_guardedReceiving
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e : ℝ, 0 < S ∧ 0 < e ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
    ENNReal.ofReal (512*Γ/ρ^2*nativePositionPlaneTrimConstant κ) ≤ 1/25 →
    ∀ A ≥ (0 : ℝ), ∃ F ≥ (0 : ℝ),
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (J : ℕ)
      (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (M : ℝ≥0∞),
    let D := packet7C3SelectedChart P i
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels j := (nativePositionTrackLabels base j).2
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let U := nativePositionPlaneTrack base D g 1 0 seed
    let V := nativePositionPlaneTrack base D g 1 0 (nativePositionPlanePureQuarticSeed D g)
    let mass j (Y : NativePositionWords (labels j)) :=
      nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j) ((labels j).directions 0) (Y 0)
    let z := nativeStepRatio D g
    let q j := packet7C3ComplexQuartic D j g
    let localQuartic : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    M < ⊤ → ENNReal.ofReal θ*M ≤ 1/2 →
    320*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ*M ≤ 1/25 →
    ENNReal.ofReal A * ‖g‖ₑ ≤ M →
    (∀ j ≤ J, ‖q j‖ ≤ e) → (∀ j ≤ J+1, ‖z j‖ ≤ 1/201) →
    (∀ j ≤ J, mass j (U j) + mass j (V j) ≤ M) →
    mass 0 (U 0) + mass 0 (V 0) ≤ ENNReal.ofReal A * ‖g‖ₑ →
    z (J+1) = -(Complex.I * nativePositionKineticContactSeriesP (labels J) D g J (U J)) →
    nativePositionShellTaylorContacts (labels J) (nativePositionShellGeometryP D g J)
        nativePositionTrimGeometryP (nativeDivisor D g J) (nativeDivisor D g (J+1)) (U J) 0 localQuartic -
      nativePositionKineticContacts D g (J+1) 0 localQuartic =
        nativePositionPrescribedContacts D g 1 (J+1) 0 localQuartic →
    ‖z (J+1) - criticalComplexPrefixScalar D J (fun k => q k, fun k => z k)‖ ≤ F * ‖g‖ * decay (3/4)^J ∧
    ‖(q (J+1) - q J) - coefficientRgPrescribedReferencePrefixBeta D J (fun k => q k, fun k => z k)‖ ≤
      F * ‖g‖ * decay (3/4)^J := by
  obtain ⟨S₁,e₁,hS₁,he₁,hPureK⟩ :=
    selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_finiteGuards support hsupport
  obtain ⟨S₂,e₂,hS₂,he₂,hPureQ⟩ :=
    selectedPositionPlanePureTrack_quartic_eq_prescribed_of_prefixGuards support hsupport
  obtain ⟨S₃,e₃,H,hS₃,he₃,hH,hDefect⟩ :=
    selectedNativeQuartic_prescribedDefect_le_of_guardedSignedEndpointBounds support hsupport
  refine ⟨min S₁ (min S₂ S₃),min e₁ (min e₂ e₃),lt_min hS₁ (lt_min hS₂ hS₃),
    lt_min he₁ (lt_min he₂ he₃),?_⟩
  intro W b s P hs
  obtain ⟨θ₁,Γ₁,κ₁,a₁,hθ₁,hΓ₁,hκ₁,ha₁,hK⟩ := hPureK P (hs.trans (by simp))
  obtain ⟨θ₂,Γ₂,κ₂,a₂,hθ₂,hΓ₂,hκ₂,ha₂,hQ⟩ := hPureQ P (hs.trans (by simp))
  obtain ⟨θ₃,Γ₃,κ₃,hθ₃,hΓ₃,hκ₃,hCompare⟩ := selectedPositionRestartEndpointDifferences_of_seedMass P
  let θ := θ₁+θ₂+θ₃
  let Γ := Γ₁+Γ₂+Γ₃+a₁^2+a₂^2
  have hΓ : 1 ≤ Γ := by dsimp [Γ]; nlinarith [sq_nonneg a₁, sq_nonneg a₂]
  refine ⟨θ,Γ,min κ₁ (min κ₂ κ₃),by dsimp [θ]; linarith,hΓ,lt_min hκ₁ (lt_min hκ₂ hκ₃),?_⟩
  intro κ ρ hκ hκcap hDegree hTrim A hA
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hDegree
  have hΓ₃' : Γ₃ ≤ Γ := by dsimp [Γ]; nlinarith [sq_nonneg a₁, sq_nonneg a₂]
  have hReserve {x : ℝ} (hx : x ≤ Γ) : Real.sqrt x ≤ ρ/20 := by
    linarith [Real.sqrt_le_sqrt hx]
  obtain ⟨B,hB,hEnd⟩ := hCompare κ ρ hκ (hκcap.trans (by simp)) hρ
    (by linarith [hReserve hΓ₃']) ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ₃' (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ))).trans hTrim) A hA
  let F := max B (((2*(1+b*s.val))^2*(201/200)^2*B) + 12*H*B)
  refine ⟨F,hB.trans (le_max_left ..),?_⟩
  intro i g J seed M D base labels R U V mass z q localQuartic hM hSmall hTrimSmall hSeedSmall
    hq hz hMass hSeed hScalar hActual
  have hCost (t : ℝ) (ht : t ≤ θ) : ENNReal.ofReal t*M ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl).trans hSmall
  have hPureMass (t : ℝ) (ht : t ≤ θ) (j : ℕ) (hj : j ≤ J) :
      mass j (V j) < ⊤ ∧ ENNReal.ofReal t*mass j (V j) ≤ 1/2 := by
    have h := le_add_self.trans (hMass j hj)
    exact ⟨h.trans_lt hM,(mul_le_mul' le_rfl h).trans (hCost t ht)⟩
  have ha₁ρ : a₁ ≤ ρ/20 := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_pos ha₁] using
      hReserve (show a₁^2 ≤ Γ by dsimp [Γ]; nlinarith [sq_nonneg a₂])
  have ha₂ρ : a₂ ≤ ρ/20 := by
    simpa [Real.sqrt_sq_eq_abs, abs_of_pos ha₂] using
      hReserve (show a₂^2 ≤ Γ by dsimp [Γ]; nlinarith [sq_nonneg a₁])
  have hΓ₁ρ := hReserve (show Γ₁ ≤ Γ by dsimp [Γ]; nlinarith [sq_nonneg a₁, sq_nonneg a₂])
  have hΓ₂ρ := hReserve (show Γ₂ ≤ Γ by dsimp [Γ]; nlinarith [sq_nonneg a₁, sq_nonneg a₂])
  have hGram {t : ℝ} (ht : 0 ≤ t) (h : Real.sqrt t ≤ ρ/20) : t ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt ht]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  obtain ⟨hDiffK,hDiffQ,hReadK⟩ := hEnd i g J seed (nativePositionPlanePureQuarticSeed D g) M hM
    (hCost _ (by dsimp [θ]; linarith))
    ((mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (show θ₃ ≤ θ by dsimp [θ]; linarith))) le_rfl).trans hTrimSmall)
    hSeedSmall hz hMass hSeed
  have hPureK' := hK i g 1 J hκ (hκcap.trans (by simp)) hρ
    (by linarith) (by linarith) (hGram (zero_le_one.trans hΓ₁) hΓ₁ρ)
    (fun j hj => (hq j hj).trans (by simp)) hz (hPureMass θ₁ (by dsimp [θ]; linarith)) J le_rfl
  have hPureQ' := hQ i g 1 J hκ (hκcap.trans (by simp)) hρ
    (by linarith) (by linarith) (hGram (zero_le_one.trans hΓ₂) hΓ₂ρ)
    (fun j hj => (hq j hj).trans (by simp)) hz (hPureMass θ₂ (by dsimp [θ]; linarith)) J le_rfl
  have hKinetic : ‖z (J+1) - criticalComplexPrefixScalar D J (fun k => q k, fun k => z k)‖ ≤
      B * ‖g‖ * decay (3/4)^J := by
    rw [← hPureK', ← hReadK, hScalar]
    simpa only [← neg_mul, ← mul_sub, norm_neg, norm_mul, Complex.norm_I, one_mul] using hDiffK
  have hQuartic := hDefect P (hs.trans (by simp)) (B := B) (F := B)
    i g J (labels J) (U J) (V J) hActual hPureQ' hDiffQ
    (fun j hj => (hq j hj).trans (by simp)) hz hKinetic
  exact ⟨hKinetic.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left ..) (norm_nonneg _)) (by positivity [decay_pos (3/4)])),
    hQuartic.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right ..) (norm_nonneg _)) (by positivity [decay_pos (3/4)]))⟩

end TiltedIsing.Impl.Reference.Packet7R1
