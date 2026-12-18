-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionRestartSignedEndpoints
public import TiltedIsing.Impl.Reference.PositionOrdinaryGuardedInduction
import TiltedIsing.Impl.Reference.PositionPlaneGuardedQuarticMass
import TiltedIsing.Impl.Reference.PositionEndpointWeights
import TiltedIsing.Impl.Reference.SelectedCausalQuarticDefect
import TiltedIsing.Impl.Reference.SelectedQuarticPrefixStep
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import TiltedIsing.Impl.Reference.C3QuarticRealSlice
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # The actual ordinary restart on one disc -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The neutral matched seed and the flat reference bound close the
quartic and ratio guards together on a single coupling disc. -/
theorem selectedPositionRestartRun_of_neutralSeed_and_complexFlatBeta
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∀ {ef CF η₀ : ℝ}, 0 < ef → 0 ≤ CF → 0 < η₀ →
    (∀ i j (p : ℂ), ‖p‖ < ef → ‖coefficientRgComplexReferencePrefixBeta
      (packet7C3SelectedChart P i) j (fun _ => p)‖ ≤ CF * ‖p‖^2 * decay (1/2)^j) →
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
    ENNReal.ofReal (512*Γ/ρ^2*nativePositionPlaneTrimConstant κ) ≤ 1/25 →
    ∀ C₀ μ : ℝ, 0 ≤ C₀ → 0 < μ → ∃ d B Q F : ℝ, 0 < d ∧ 0 < B ∧ 0 ≤ Q ∧ 0 ≤ F ∧ B*d ≤ μ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    let base := nativePositionOrdinaryTrackSeedLabels
    ∀ (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let label j := (nativePositionTrackLabels base j).2
    let U := nativePositionTorusTrack base D g 0 u
    let Y := nativePositionPlaneTrack base D g 1 0 v
    let rows j := ∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      (∀ X, read (nativeReceivingLowModeProjection c L j X) = read X) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
        (read (nativeReceivingLowModeProjection c L j (nativePositionTorusTrackTarget D g 1 0 j L 0)))
    let cmp j := Tendsto (fun L => nativeJetFamilyMassAt ((label j).degree 0) (T L) κ ρ
      (R j) (R j) ((label j).directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0)
    let mass j := nativeJetPlaneFamilyMass ((label j).degree 0) κ ρ (R j) (R j) ((label j).directions 0) (Y j 0)
    let z := nativeStepRatio D g
    let q j := packet7C3ComplexQuartic D j g
    (∀ l, PlaneFlavourNeutral D (base.2.colors 0 l) ∨ v 0 l = 0) →
    rows 0 → cmp 0 → mass 0 ≤ ENNReal.ofReal (C₀*‖g‖) →
    ‖z 0‖ ≤ F*‖g‖ ∧ ∀ j,
      ‖z j‖ ≤ min η₀ (1/201) ∧ ‖q j‖ ≤ Q*‖g‖ ∧ rows j ∧ cmp j ∧ mass j ≤ ENNReal.ofReal (B*‖g‖) ∧
      LocalValuesConverge c (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        c packet7Gaussian g (j+1)) ∧
      (∀ l : NativePositionLocalLabel 0, nativePositionShellTaylorContacts (label j)
        (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
        (nativeDivisor D g (j+1)) (Y j) 0 l - nativePositionKineticContacts D g (j+1) 0 l =
          nativePositionPrescribedContacts D g 1 (j+1) 0 l) ∧
      ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => q k, fun k => z k)‖ ≤ F*‖g‖*decay (3/4)^j ∧
      ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j (fun k => q k, fun k => z k)‖ ≤
        F*‖g‖*decay (3/4)^j := by
  obtain ⟨Se,ee,hSe,hee,hEndpoints⟩ := selectedPositionRestartSignedEndpoints_of_guardedReceiving support hsupport
  obtain ⟨Sh,eh,ηh,hSh,heh,hηh,hHalf⟩ := selectedNativeQuartic_halfRate_of_guardedEndpointForcing support hsupport
  obtain ⟨Si,ei,L,hSi,hei,hL,hIncrements⟩ := selectedNativeQuartic_prefixIncrement_of_flatBeta_and_halfRateDefect support hsupport
  obtain ⟨S₀,hS₀,hZero⟩ := packet7C3Selected_zeroStop_real_on_disc support hsupport
  refine ⟨min Se (min Sh (min Si S₀)),lt_min hSe (lt_min hSh (lt_min hSi hS₀)),?_⟩
  intro W b s P hs ef CF η₀ hef hCF hη₀ hFlat
  obtain ⟨θe,Γe,κe,hθe,hΓe,hκe,hEnd⟩ := hEndpoints P (hs.trans (by simp))
  obtain ⟨θr,Γr,N,κr,dr,hθr,hΓr,hN,hκr,hdr,hRun⟩ :=
    selectedPositionOrdinaryTrack_induction_of_guardedEndpointIncrement P
  obtain ⟨Γm,κm,hΓm,hκm,hMass⟩ := selectedPositionPlaneTracks_mass_le_of_seed_and_quarticPrefix P
  obtain ⟨d₀,A,hD₀,hA,hQ₀⟩ := hZero W s b P (hs.trans (by simp))
  obtain ⟨dz,Z,hdz,hZ,hZ₀⟩ := selectedNativeUV_kinetic_le P
  let Γ := max Γe (max Γr Γm)
  have hΓ : 1 ≤ Γ := hΓe.trans (by simp [Γ])
  refine ⟨Γ,min κe (min κr κm),hΓ,lt_min hκe (lt_min hκr hκm),?_⟩
  intro κ ρ hκ hκcap hρΓ hTrim C₀ μ hC₀ hμ
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hDegree {G : ℝ} (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hTrim' {G : ℝ} (hG : G ≤ Γ) :
      ENNReal.ofReal (512*G/ρ^2*nativePositionPlaneTrimConstant κ) ≤ 1/25 :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ))).trans hTrim
  let A₀ := C₀ + ρ^4*(A/s.val^2)
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  obtain ⟨F₀,hF₀,hCompare⟩ := hEnd κ ρ hκ (hκcap.trans (by simp)) (hDegree (by simp [Γ]))
    (hTrim' (by simp [Γ])) A₀ hA₀
  let F := max F₀ Z
  have hF : 0 ≤ F := hF₀.trans (le_max_left ..)
  let η := min η₀ (min ηh (1/201))
  have hη : 0 < η := lt_min hη₀ (lt_min hηh (by norm_num))
  have hη' : η ≤ 1/201 := by dsimp [η]; simp
  let τ := decay (1/2)
  let σ := decay (3/4)
  have hτ : 0 < τ := decay_pos _
  have hτ' : τ < 1 := decay_lt_one (by norm_num)
  have hσ : 0 < σ := decay_pos _
  have hστ : σ < τ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let C := max (F*(1+τ/σ)+CF) L
  have hC : 0 ≤ C := hL.trans (le_max_right ..)
  let X := (1-τ)⁻¹ + (1-σ/τ)⁻¹
  have hX : 0 < X := add_pos (inv_pos.mpr (sub_pos.mpr hτ'))
    (inv_pos.mpr (sub_pos.mpr ((div_lt_one hτ).mpr hστ)))
  let ε := min (ef/2) (min ee (min eh (min ei (1/(2*((C+1)*X))))))
  have hε : 0 < ε := lt_min (half_pos hef)
    (lt_min hee (lt_min heh (lt_min hei (by positivity))))
  have hFeedback : C*ε*X ≤ 1/2 := by
    have he : ε ≤ 1/(2*((C+1)*X)) := by dsimp [ε]; simp
    calc
      _ ≤ ((C+1)*X)*ε := by linarith [mul_nonneg hε.le hX.le,
        show C*ε*X + ε*X = ((C+1)*X)*ε by ring]
      _ ≤ ((C+1)*X)*(1/(2*((C+1)*X))) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by field_simp
  let Q := A + 2*C*(1+ε*A)/(1-τ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hρm := hDegree (G := Γm) (by simp [Γ])
  obtain ⟨B,dm,hB,hdm,hPlane⟩ := hMass κ hκ (hκcap.trans (by simp)) ρ hρ
    (by linarith [Real.sqrt_nonneg Γm])
    (nativePosition_planeTrimReserve_of_endpointReserve (hTrim' (G := Γm) (by simp [Γ]))) Q C₀ hQ hC₀
  let Mr := min (1/(8*θr)) (min 1 ((ρ*Real.sqrt (1/2))^2*η/(72*(N+8*θr+1))))
  have hMr : 0 < Mr := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let t := nativePositionPlaneTrimConstant κ
  have ht : 0 ≤ t := nativePositionPlaneTrimConstant_nonneg κ
  let m := min Mr (min μ (min (1/(2*θe)) (1/(25*(320*(t+1)*θe)))))
  have hm : 0 < m := lt_min hMr (lt_min hμ (lt_min (by positivity) (by positivity)))
  let d := min d₀ (min dz (min dr (min dm (min (m/(B+A₀+1)) (min (ε/(Q+1)) (η/(Z+1)))))))
  have hd : 0 < d := lt_min hD₀ (lt_min hdz (lt_min hdr (lt_min hdm
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hDB : B*d ≤ m := by
    have hb : d ≤ m/(B+A₀+1) := by dsimp [d]; simp
    linarith [(le_div_iff₀ (show 0 < B+A₀+1 by positivity)).mp hb,
      mul_nonneg hA₀ hd.le]
  refine ⟨d,B,Q,F,hd,hB,hQ,hF,hDB.trans (by dsimp [m]; simp),?_⟩
  intro i g hg base u v D c T R label U Y rows cmp mass z q hNeutral hRows hCmp hSeed
  have hSmall : Q*‖g‖ ≤ ε := by
    have hb : ‖g‖ ≤ ε/(Q+1) := hg.le.trans (by dsimp [d]; simp)
    linarith [(le_div_iff₀ (show 0 < Q+1 by positivity)).mp hb, norm_nonneg g]
  have hInitial := (hQ₀ i).2.2.1 g (mem_ball_zero_iff.mpr (hg.trans_le (by dsimp [d]; simp)))
  have hInitialZ := (hZ₀ i g (hg.trans_le (by dsimp [d]; simp))).1
  have hZGuard : ‖z 0‖ ≤ η := hInitialZ.trans (by
    have hz' : ‖g‖ ≤ η/(Z+1) := hg.le.trans (by dsimp [d]; simp)
    linarith [(le_div_iff₀ (show 0 < Z+1 by positivity)).mp hz', norm_nonneg g])
  have hZF : ‖z 0‖ ≤ F*‖g‖ := hInitialZ.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  let V := nativePositionPlaneTrack base D g 1 0 (nativePositionPlanePureQuarticSeed D g)
  let mass' j (Y' : NativePositionWords (label j)) := nativeJetPlaneFamilyMass ((label j).degree 0) κ ρ
    (R j) (R j) ((label j).directions 0) (Y' 0)
  have hJoint j (hGuard : ∀ k ≤ j, ‖z k‖ ≤ η ∧ ‖q k‖ ≤ Q*‖g‖) :
      mass j + mass' j (V j) ≤ ENNReal.ofReal (B*‖g‖) :=
    hPlane i g 1 v j (hg.trans_le (by dsimp [d]; simp)) (fun k hk => (hGuard k hk).1.trans hη')
      (fun k hk => (hGuard k hk).2)
      (by simpa only [mass, label, Y, R, nativePositionTrackLabels, nativePositionPlaneTrack, pow_zero, inv_one]
        using hSeed)
  have hgMass : B*‖g‖ ≤ m := (mul_le_mul_of_nonneg_left hg.le hB.le).trans hDB
  have hSeedJoint : mass 0 + mass' 0 (V 0) ≤ ENNReal.ofReal A₀ * ‖g‖ₑ := by
    have hpure : mass' 0 (V 0) ≤ ENNReal.ofReal (ρ^4*(A/s.val^2)*‖g‖) := by
      simp only [mass', label, V, R, nativePositionTrackLabels, nativePositionPlaneTrack, pow_zero, inv_one]
      rw [nativePositionPlanePureQuarticSeed_mass, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (selected_quartic_div_sqrtDisc_sq_le P i hA 0 hInitial) (by positivity)).trans_eq (by ring))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hA₀, show A₀*‖g‖ = C₀*‖g‖+ρ^4*(A/s.val^2)*‖g‖ by
      dsimp [A₀]; ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hSeed hpure
  let endpoint j :=
    ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => q k, fun k => z k)‖ ≤ F*‖g‖*σ^j ∧
    ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j (fun k => q k, fun k => z k)‖ ≤
      F*‖g‖*σ^j
  refine ⟨hZF,?_⟩
  have hState := hRun i g base u v κ ρ η A C ε endpoint (hg.trans_le (by dsimp [d]; simp))
    hκ (hκcap.trans (by simp)) (hDegree (by simp [Γ])) hη hη' hNeutral
    (fun _ _ _ => Nat.zero_le _) hZGuard hRows hCmp hA hC hε.le hInitial hFeedback hSmall
    (fun j hGuard => le_self_add.trans ((hJoint j hGuard).trans
      (ENNReal.ofReal_le_ofReal (hgMass.trans (min_le_left ..))))) ?_ ?_
  · intro j
    obtain ⟨hzj,hqj,hrows,hcmp,_,_,hLocal,hContact,hEndpoint,_⟩ := hState j
    have hAll k (_hk : k ≤ j) : ‖z k‖ ≤ η ∧ ‖q k‖ ≤ Q*‖g‖ := ⟨(hState k).1,(hState k).2.1⟩
    exact ⟨hzj.trans (le_min (min_le_left ..) hη'),hqj,hrows,hcmp,
      le_self_add.trans (hJoint j hAll),hLocal,hContact,hEndpoint⟩
  · intro j hj hNext hScalar hContact
    have hζ k (hk : k ≤ j+1) : ‖z k‖ ≤ 1/201 :=
      ((Nat.lt_or_eq_of_le hk).elim (fun hl => (hj k (Nat.le_of_lt_succ hl)).1)
        (fun he => he ▸ hNext)).trans hη'
    have hq k (hk : k ≤ j) : ‖q k‖ ≤ ε := (hj k hk).2.trans hSmall
    have hM : ENNReal.ofReal m < ⊤ := ENNReal.ofReal_lt_top
    have hc₁ : ENNReal.ofReal θe * ENNReal.ofReal m ≤ 1/2 := by
      rw [← ENNReal.ofReal_mul hθe.le]
      have hm' : m ≤ 1/(2*θe) := by dsimp [m]; simp
      have hm'' := (le_div_iff₀ (show 0 < 2*θe by positivity)).mp hm'
      simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal
        (show θe*m ≤ 1/2 by linarith)
    have hc₂ : 320*ENNReal.ofReal t*ENNReal.ofReal θe*ENNReal.ofReal m ≤ 1/25 := by
      rw [← ENNReal.ofReal_ofNat 320, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hm' : m ≤ 1/(25*(320*(t+1)*θe)) := by dsimp [m]; simp
      have hm'' := (le_div_iff₀ (show 0 < 25*(320*(t+1)*θe) by positivity)).mp hm'
      have heq : m*(25*(320*(t+1)*θe)) = (320*t*θe*m)*25 + 25*320*θe*m := by ring
      rw [heq] at hm''
      simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal
        (show 320*t*θe*m ≤ 1/25 by linarith [mul_nonneg hθe.le hm.le])
    have hsm : ENNReal.ofReal A₀ * ‖g‖ₑ ≤ ENNReal.ofReal m := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hA₀]
      have hb : ‖g‖ ≤ m/(B+A₀+1) := hg.le.trans (by dsimp [d]; simp)
      exact ENNReal.ofReal_le_ofReal (by
        linarith [(le_div_iff₀ (show 0 < B+A₀+1 by positivity)).mp hb,
          mul_nonneg hB.le (norm_nonneg g), norm_nonneg g])
    obtain ⟨hScalar',hQuartic'⟩ := hCompare i g j v (ENNReal.ofReal m) hM hc₁ hc₂ hsm
      (fun k hk => (hq k hk).trans (by dsimp [ε]; simp)) hζ
      (fun k hk => (hJoint k (fun l hl => hj l (hl.trans hk))).trans (ENNReal.ofReal_le_ofReal hgMass))
      hSeedJoint hScalar (hContact (.inr nativePositionLocalQuarticColors))
    exact ⟨hScalar'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left ..) (norm_nonneg _)) (pow_nonneg hσ.le _)),
      hQuartic'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left ..) (norm_nonneg _)) (pow_nonneg hσ.le _))⟩
  · intro j hj hEnd
    have hq k (hk : k ≤ j) : ‖q k‖ ≤ ε := (hj k hk).2.trans hSmall
    have hDefect := hHalf P (hs.trans (by simp)) i g j F hF
      (fun k hk => (hq k hk).trans (by dsimp [ε]; simp))
      (fun k hk => (hj k hk).1.trans (by dsimp [η]; simp)) hZF hEnd
    have hFlat' := hFlat i j (q j) ((hq j le_rfl).trans_lt ((min_le_left ..).trans_lt (half_lt_self hef)))
    exact hIncrements P (hs.trans (by simp)) i g j hε
      (by dsimp [ε]; simp) hCF (by positivity) hq hFlat' hDefect

end TiltedIsing.Impl.Reference.Packet7R1
