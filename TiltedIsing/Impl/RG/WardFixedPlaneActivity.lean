-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryGrowingHorizon
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
import TiltedIsing.Impl.Reference.PositionOrdinaryMatchedSuccessor
import TiltedIsing.Impl.Reference.PositionOrdinarySector
import TiltedIsing.Impl.Reference.PositionPlaneGuardedQuarticMass
import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import all TiltedIsing.Impl.Reference.PositionOrdinaryTrackComparison
import Mathlib.Tactic

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem signedRows_eq_prescribed
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (X Y : NativePositionWords labels)
    (hEq : X 0 = Y 0)
    (hContact : ∀ l : NativePositionLocalLabel 0,
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y 0 l -
        nativePositionKineticContacts D g (j+1) 0 l =
      nativePositionPrescribedContacts D g 1 (j+1) 0 l) :
    wardOrdinaryPlaneShellWithContacts labels D g j X 0 =
      nativePositionShellRowsP labels nativePositionLocalWordLabels D g j Y
        (nativePositionPrescribedContacts D g 1 (j+1)) 0 := by
  unfold wardOrdinaryPlaneShellWithContacts
  refine (ordinaryPlaneRows_congr_contacts labels D g j X _ _ ?_).trans
    (nativePositionShellRowsP_zero_congr labels nativePositionLocalWordLabels D g j X Y _ (congrFun hEq))
  intro l
  rw [nativePositionShellTaylorContacts_zero_congr _ _ _ _ _ _ _ hEq]
  exact hContact l

/-- A fixed neutral plane seed matched at the top has the signed plane
prefix budget. Fixed-depth comparison identifies the signed contacts,
and the guarded prescribed track supplies the uniform mass bound. -/
theorem selectedWardSignedPlane_prefixMass_of_matchedSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (κ η ρ Q C : ℝ), 0 < κ → 0 ≤ η → κ+η ≤ κ₀ → 20*Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant (κ+η) ≤ 1/4 →
      0 ≤ Q → 0 ≤ C → ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      ∀ (u : ℝ → NativePositionWords base.2) (seed : NativePositionWords base.2),
      let V := wardOrdinarySignedPlaneTrack base D g seed
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ j, ‖packet7C3ComplexQuartic D j g‖ ≤ Q*‖g‖) →
      (∀ l, PlaneFlavourNeutral D (base.2.colors 0 l) ∨ seed 0 l = 0) →
      nativeJetPlaneFamilyMass (base.2.degree 0) (κ+η) ρ 1 1 (base.2.directions 0) (seed 0) ≤
        ENNReal.ofReal (C*‖g‖) →
      (∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) →
      Tendsto (fun L => nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1
        (base.2.directions 0) (u L 0-seed 0)) atTop (𝓝 0) →
      ∀ N, ∀ j ≤ N, nativeJetPlaneFamilyMass ((labels j).degree 0) (κ+η) ρ (R j) (R j)
        ((labels j).directions 0) (V j 0) ≤ ENNReal.ofReal (B*‖g‖) := by
  obtain ⟨Γm, κm, hΓm, hκm, hMass⟩ := selectedPositionPlaneTracks_mass_le_of_seed_and_quarticPrefix P
  obtain ⟨θ, Γs, M, κs, δ, hθ, hΓs, hM, hκs, hδ, hSucc⟩ :=
    selectedPositionOrdinaryTrack_succ_of_neutralComparison P
  obtain ⟨κn,hκn,hNeutral⟩ := selectedPositionPlaneTrack_neutral_zero_of_prefixMass_and_seed P
  let Γ := max Γm Γs
  have hΓ : 1 ≤ Γ := hΓm.trans (le_max_left ..)
  refine ⟨Γ, min κm (min κs κn), hΓ, lt_min hκm (lt_min hκs hκn), ?_⟩
  intro κ η ρ Q C hκ hη hCap hReserve hTrim hQ hC
  have hκ' : 0 < κ+η := by linarith
  have hρ : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 20) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le
      hReserve
  have hWeight (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hReserve
  have hTrim' : 512*Γm/ρ^2 * nativePositionPlaneTrimConstant (κ+η) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right ?_ (nativePositionPlaneTrimConstant_nonneg _)).trans hTrim
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
      (sq_nonneg ρ)
  obtain ⟨B, dm, hB, hdm, hBound⟩ := hMass (κ+η) hκ' (hCap.trans (min_le_left ..))
    ρ hρ (by linarith [hWeight Γm (le_max_left ..), Real.sqrt_nonneg Γm]) hTrim' Q C hQ hC
  let margin := min (1/(8*θ)) (min 1 ((ρ*Real.sqrt (1/2))^2*(1/201)/(72*(M+8*θ+1))))
  have hMargin : 0 < margin := by dsimp only [margin]; positivity
  let d := min dm (min δ (margin/B))
  refine ⟨B, d, hB, lt_min hdm (lt_min hδ (div_pos hMargin hB)), ?_⟩
  intro i g hg D c T base labels R u seed V hRatio hQuartic hSeedNeutral hSeed hRows hCmp
  let Y := nativePositionPlaneTrack base D g 1 0 seed
  let U := nativePositionTorusTrack base D g 0 u
  let mass (k : ℕ) (κ' : ℝ) :=
    nativeJetPlaneFamilyMass ((labels k).degree 0) κ' ρ (R k) (R k) ((labels k).directions 0) (Y k 0)
  have hStrong k : mass k (κ+η) ≤ ENNReal.ofReal (B*‖g‖) := by
    have hh := hBound i g 1 seed k (hg.trans_le (min_le_left ..))
      (fun j _ => hRatio j) (fun j _ => hQuartic j) hSeed
    exact le_self_add.trans hh
  have hWeak k : mass k κ ≤ ENNReal.ofReal (B*‖g‖) :=
    (nativeJetPlaneFamilyMass_mono_spatial ((labels k).degree 0)
      (fun l => ⟨.inl ⟨0, (labels k).positive 0 l⟩⟩) (show κ ≤ κ+η by linarith) ρ (R k) (R k) ((labels k).directions 0) (Y k 0)).trans (hStrong k)
  have hSmall k : mass k κ ≤ ENNReal.ofReal margin := by
    refine (hWeak k).trans (ENNReal.ofReal_le_ofReal ?_)
    have hg' := (lt_div_iff₀ hB).mp (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
    linarith
  have hDirs m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  let rows (k : ℕ) := ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
    let mask := nativeReceivingLowModeProjection c L k
    (∀ X, read (mask X) = read X) →
    HasSum (fun l => read (nativePositionTorusTrackRow base D k L hT 0 (U k L) l))
      (read (mask (nativePositionTorusTrackTarget D g 1 0 k L 0)))
  let vac (k : ℕ) := ∀ᶠ L : ℝ in atTop, ∀ t < k, nativeReceivingVacuum D g L t ≠ 0
  let comp (k : ℕ) := Tendsto (fun L => nativeJetFamilyMassAt ((labels k).degree 0) (T L) κ ρ (R k) (R k)
    ((labels k).directions 0) (U k L 0-Y k 0)) atTop (𝓝 0)
  have hStates (k : ℕ) : rows k ∧ vac k ∧ comp k ∧ V k 0 = Y k 0 := by
    induction k with
    | zero =>
      exact ⟨hRows, Eventually.of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim,
        by simpa only [comp, labels, R, U, Y, pow_zero, inv_one, nativePositionTrackLabels,
          nativePositionTorusTrack, nativeJetRecursiveTrack, Nat.rec_zero, nativePositionPlaneTrack] using! hCmp, rfl⟩
    | succ k ih =>
      obtain ⟨hRowsk,hVack,hCompk,hEq⟩ := ih
      have hn := hNeutral i g 1 k base seed hDirs hSeedNeutral hκ.le
        ((by linarith : κ ≤ κ+η).trans (hCap.trans ((min_le_right ..).trans (min_le_right ..)))) hρ
        (fun j _ => (hRatio j).trans (by norm_num)) (fun j _ => (hWeak j).trans_lt ENNReal.ofReal_lt_top)
        k le_rfl
      have hkcap : κ ≤ κs :=
        (by linarith : κ ≤ κ+η).trans (hCap.trans ((min_le_right ..).trans (min_le_left ..)))
      obtain ⟨_,_,_,hContact,hVac',hComp',hRows'⟩ := hSucc i g k base u seed κ ρ (1/201)
        (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) hκ hkcap (hWeight Γs (le_max_right ..))
        (by norm_num) le_rfl hDirs hn (hRatio k) hRowsk hVack hCompk (hSmall k)
      refine ⟨hRows' ((hWeak (k+1)).trans_lt ENNReal.ofReal_lt_top),hVac',hComp',?_⟩
      simp only [V, Y, labels, nativePositionTrackLabels, wardOrdinarySignedPlaneTrack,
        nativePositionPlaneTrack, Nat.zero_add]
      exact signedRows_eq_prescribed (labels k) D g k (V k) (Y k) hEq hContact
  intro N j _
  rw [(hStates j).2.2.2]
  exact hStrong j

end TiltedIsing.Impl.RG.Weak51.WardMerger
