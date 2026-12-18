-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeSeedInitialization
public import TiltedIsing.Impl.Reference.PositionOrdinaryReceivingPrefix
public import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import TiltedIsing.Impl.Reference.PositionOrdinaryMatchedContacts
import TiltedIsing.Impl.Reference.PositionEndpointWeights
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Ordinary receiving induction from the derivative seed -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
  TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The arbitrary-base ordinary induction on the derivative-labelled
seed. The spatial and field reserves precede the coupling radius.
The uniform native guards are used at the same selected chart. -/
theorem packet9RouteB_selectedDerivativeOrdinaryTrack_of_guards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (cap G : ℝ) (hcap : 0 < cap)
    {d₀ Q : ℝ} (hd₀ : 0 < d₀) (hQ : 0 ≤ Q)
    (hGuards : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < d₀ →
      let D := packet7C3SelectedChart P i
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) ∧
      ∀ j, ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (j+1)).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) :
    ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let base := packet9RouteBDerivativeSeedBase
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T (L : ℝ) := c/2*L
        ∀ (F : RouteBReferenceOrders), F.PinnedViaUV D →
        ∃ (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
          let U := nativePositionTorusTrack base D g 0 u
          let Y := nativePositionPlaneTrack base D g 1 0 v
          let labels (j : ℕ) := (nativePositionTrackLabels base j).2
          let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
          (∀ l : NativePositionLocalLabel 0,
            v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) ∧
          (∀ (a : Fin 3 → Fin 2 → ℂ) (hfin) f (hf : 2 ≤ f) (he : Even f)
              (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
            HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
              (prepared D g 0 (packet9RouteBReferencePlaneSeed D g a F hfin) f 0
                (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E)) ∧
          ∀ j,
            (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
              let mask := nativeReceivingLowModeProjection c L j
              (∀ X, read (mask X) = read X) →
              HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
                (read (mask (nativePositionTorusTrackTarget D g 1 0 j L 0)))) ∧
            Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ (R j) (R j)
              ((labels j).directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) ∧
            (∀ᶠ L in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
            nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
              ((labels j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g‖) ∧
            (∀ l, PlaneFlavourNeutral D ((labels j).colors 0 l) ∨ Y j 0 l = 0) ∧
            ∀ lab : NativePositionLocalLabel 0,
              nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
                nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
                nativePositionKineticContacts D g (j+1) 0 lab =
                nativePositionPrescribedContacts D g 1 (j+1) 0 lab := by
  obtain ⟨κ₀,hκ₀,hSeed⟩ := packet9RouteB_selectedDerivativeSeed_initialization P
  obtain ⟨θs,Γs,κs,hθs,hΓs,hκs,hSize⟩ := selectedPositionPlaneTrack_ordinaryRemainder_le P
  obtain ⟨κn,hκn,hNeutral⟩ := selectedPositionPlaneTrack_neutral_zero_of_prefixMass_and_seed P
  obtain ⟨θp,Γp,N,κp,dp,hθp,hΓp,hN,hκp,hdp,hPrefix⟩ :=
    selectedPositionOrdinaryTrack_prefix_of_seed_mass_and_contacts P
  obtain ⟨θc,Γc,κc,dc,hθc,hΓc,hκc,hdc,hContact⟩ :=
    selectedPositionOrdinaryTrack_contacts_of_neutralComparison P
  let κCore := min κ₀ (min κs (min κn (min κp κc)))
  let κ := min cap κCore
  have hκ : 0 < κ := lt_min hcap (lt_min hκ₀ (lt_min hκs (lt_min hκn (lt_min hκp hκc))))
  have hκCore : κ ≤ κCore := min_le_right _ _
  let ΓCore := max Γs (max Γp Γc)
  let Γ := max G ΓCore
  have hΓCore : ΓCore ≤ Γ := le_max_right _ _
  have hΓ : 1 ≤ Γ := hΓs.trans ((le_max_left _ _).trans hΓCore)
  obtain ⟨ρ,hρ,hρΓ,_,hTrim⟩ := nativePosition_endpointWeight_choice Γ κ
  have hρone : 1 ≤ ρ := by
    have h := Real.sqrt_le_sqrt hΓ
    rw [Real.sqrt_one] at h
    linarith
  have hΓs' : Γs ≤ Γ := (le_max_left _ _).trans hΓCore
  have hΓp' : Γp ≤ Γ := (le_max_left _ _).trans ((le_max_right _ _).trans hΓCore)
  have hΓc' : Γc ≤ Γ := (le_max_right _ _).trans ((le_max_right _ _).trans hΓCore)
  have hρG : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show G ≤ Γ from le_max_left _ _))
      (by norm_num)).trans hρΓ
  have hρs : 16 * Real.sqrt Γs ≤ ρ := by
    have h := Real.sqrt_le_sqrt hΓs'
    linarith [Real.sqrt_nonneg Γ]
  have hρp : 20 * Real.sqrt Γp ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓp') (by norm_num)).trans hρΓ
  have hρc : 20 * Real.sqrt Γc ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓc') (by norm_num)).trans hρΓ
  have hκ₀' : κ ≤ κ₀ := hκCore.trans (min_le_left _ _)
  have hκs' : κ ≤ κs := hκCore.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκn' : κ ≤ κn := hκCore.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκp' : κ ≤ κp := hκCore.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hκc' : κ ≤ κc := hκCore.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hTrimS : 512*Γs/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 := by
    apply le_trans _ hTrim
    gcongr <;> exact nativePositionPlaneTrimConstant_nonneg κ
  obtain ⟨dSeed,C,hdSeed,hC,hInit⟩ := hSeed ρ hρone
  obtain ⟨A,dSize,hA,hdSize,hPlane⟩ :=
    hSize κ hκ hκs' ρ hρ hρs hTrimS Q C hQ hC.le
  let B := 2*A
  have hB : 0 < B := by dsimp [B]; positivity
  let q := min (1/(8*θp))
    (min 1 ((ρ * Real.sqrt (1/2))^2 * (1/201) / (72*(N+8*θp+1))))
  let qc := 1/(8*θc)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqc : 0 < qc := by dsimp [qc]; positivity
  let δ := min (min d₀ dSeed) (min (min dSize dp) (min dc (min q qc / B)))
  have hδ : 0 < δ := lt_min (lt_min hd₀ hdSeed)
    (lt_min (lt_min hdSize hdp) (lt_min hdc (div_pos (lt_min hq hqc) hB)))
  refine ⟨κ,hκ,min_le_left _ _,ρ,hρone,hρG,δ,B,hδ,hB,?_⟩
  intro i g hg base D c T F hF
  have hg₀ : ‖g‖ < d₀ := hg.trans_le (by dsimp [δ]; simp)
  have hgSeed : ‖g‖ < dSeed := hg.trans_le (by dsimp [δ]; simp)
  have hgSize : ‖g‖ < dSize := hg.trans_le (by dsimp [δ]; simp)
  have hgp : ‖g‖ < dp := hg.trans_le (by dsimp [δ]; simp)
  have hgc : ‖g‖ < dc := hg.trans_le (by dsimp [δ]; simp)
  have hgSmall : B * ‖g‖ ≤ min q qc := by
    have h := (lt_div_iff₀ hB).mp (hg.trans_le (by dsimp [δ]; simp : δ ≤ min q qc / B))
    simpa only [mul_comm] using h.le
  obtain ⟨hz,hQuartic⟩ := hGuards i g hg₀
  obtain ⟨u,v,hRows₀,hComp₀,hMass₀,hAtoms,hBare⟩ := hInit i g hgSeed
  let U := nativePositionTorusTrack base D g 0 u
  let Y := nativePositionPlaneTrack base D g 1 0 v
  let labels (j : ℕ) := (nativePositionTrackLabels base j).2
  let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
  let mass j := nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
    ((labels j).directions 0) (Y j 0)
  have hDirs := packet9RouteB_derivativeSeedBase_directions_le_two
  have hSlots (l : base.1 0) : Nonempty (Fin (base.2.degree 0 l) ⊕ Fin 0) :=
    ⟨.inl ⟨0,base.2.positive 0 l⟩⟩
  have hm₀ : nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (v 0) ≤
      ENNReal.ofReal (C*‖g‖) :=
    (nativeJetPlaneFamilyMass_mono_spatial (base.2.degree 0) hSlots hκ₀' ρ 1 1
      (base.2.directions 0) (v 0)).trans hMass₀
  have hN (j : ℕ) : ‖((packet7C3NativeOrdinaryHistory D g).normalization j)⁻¹‖ ≤ 17/16 := by
    rw [packet7C3NativeOrdinaryHistory_normalization_eq]
    exact (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) (hz (j+1))).trans (by norm_num)
  have hMass (j : ℕ) : mass j ≤ ENNReal.ofReal (B*‖g‖) := by
    have hs₀ : nativePositionPlaneIrrelevantMass base.2 κ ρ 1 0 v +
        nativePositionPlaneRelevantMass base.2 κ ρ 1 0 v ≤ ENNReal.ofReal (C*‖g‖) :=
      (nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant base.2 κ ρ 1 0 v).symm.trans_le hm₀
    have hzHalf (k : ℕ) : ‖nativeStepRatio D g (0+k)‖ ≤ 1/2 := by
      simpa only [Nat.zero_add] using (hz k).trans (show (1/201 : ℝ) ≤ 1/2 by norm_num)
    have hNorm (k : ℕ) : ‖((packet7C3NativeOrdinaryHistory D g).normalization (0+k))⁻¹‖ ≤ 17/16 := by
      simpa only [Nat.zero_add] using hN k
    have hQ' (k : ℕ) : ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (0+k+1)).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q * ‖(g : ℂ)‖ := by
      simpa only [Nat.zero_add, Complex.norm_real] using hQuartic k
    have hI : nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^0)⁻¹ 0 v ≤
        ENNReal.ofReal (C*‖(g : ℂ)‖) := by
      simp only [Complex.norm_real, pow_zero, inv_one]
      exact le_trans le_self_add hs₀
    have hR : nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^0)⁻¹ 0 v ≤
        ENNReal.ofReal (C*‖(g : ℂ)‖) := by
      simp only [Complex.norm_real, pow_zero, inv_one]
      exact le_trans le_add_self hs₀
    have hgC : ‖(g : ℂ)‖ < dSize := by simpa only [Complex.norm_real] using hgSize
    have hb := hPlane i (g : ℂ) 1 0 base v hgC hDirs hzHalf hNorm hQ' hI hR j
    unfold mass
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    simp only [Nat.zero_add, Complex.norm_real] at hb
    exact (add_le_add hb.1 hb.2).trans_eq (by
      rw [← ENNReal.ofReal_add (mul_nonneg hA.le (norm_nonneg g))
        (mul_nonneg hA.le (norm_nonneg g))]
      congr 1
      dsimp [B]
      ring)
  have hNeu (j : ℕ) : ∀ l, PlaneFlavourNeutral D ((labels j).colors 0 l) ∨ Y j 0 l = 0 :=
    hNeutral i (g : ℂ) 1 j base v hDirs (hBare F hF).1 hκ.le hκn' hρ
      (fun k _ => (hz k).trans (by norm_num)) (fun k _ => (hMass k).trans_lt ENNReal.ofReal_lt_top)
      j le_rfl
  have hInitComp : Tendsto (fun L => nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1
      (base.2.directions 0) (u L 0 - v 0)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hComp₀ (fun _ => bot_le)
      (fun L => nativeJetFamilyMassAt_mono_spatial (base.2.degree 0) hSlots (T L) hκ₀' ρ 1 1
        (base.2.directions 0) (u L 0 - v 0))
  have hAll := hPrefix i (g : ℂ) 1 base u v κ ρ (by simpa only [Complex.norm_real] using hgp)
    hκ hκp' hρp hDirs hRows₀
    (by
      simp only [nativePositionTrackLabels, nativePositionTorusTrack, nativePositionPlaneTrack,
        nativeJetRecursiveTrack, pow_zero, inv_one]
      change Tendsto (fun L => nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1
        (base.2.directions 0) (u L 0 - v 0)) atTop (𝓝 0)
      exact hInitComp)
    (fun j _ => (hMass j).trans (ENNReal.ofReal_le_ofReal (hgSmall.trans (min_le_left _ _)))) (by
    intro j guard rows comp vac lab
    have hVac : ∀ᶠ L in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0 :=
      vac.mono fun L hL k hk => hL k (hk.trans_le (Nat.le_succ j))
    exact (hContact i (g : ℂ) j base u v (by simpa only [Complex.norm_real] using hgc)
      (hz j) (hz (j+1)) κ ρ hκ hκc' hρc hDirs (hNeu j) rows hVac comp
      ((hMass j).trans (ENNReal.ofReal_le_ofReal (hgSmall.trans (min_le_right _ _))))).2 lab)
  refine ⟨u,v,hAtoms,(hBare F hF).2,?_⟩
  intro j
  obtain ⟨_,hRows,hComp,hVac⟩ := hAll j
  refine ⟨hRows,hComp,hVac,hMass j,hNeu j,?_⟩
  exact (hContact i (g : ℂ) j base u v (by simpa only [Complex.norm_real] using hgc)
    (hz j) (hz (j+1)) κ ρ hκ hκc' hρc hDirs (hNeu j) hRows hVac hComp
      ((hMass j).trans (ENNReal.ofReal_le_ofReal (hgSmall.trans (min_le_right _ _))))).2

/-- Proposition 10 supplies both native guards on the same selected
chart. The common radius is reduced before the ordinary track is run. -/
theorem packet9RouteB_selectedDerivativeOrdinaryTrack_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (cap G : ℝ), 0 < cap →
      ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
          let base := packet9RouteBDerivativeSeedBase
          let D := packet7C3SelectedChart P i
          let c := packet7InitialRadius D
          let T (L : ℝ) := c/2*L
          ∀ (F : RouteBReferenceOrders), F.PinnedViaUV D →
          ∃ (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
            let U := nativePositionTorusTrack base D g 0 u
            let Y := nativePositionPlaneTrack base D g 1 0 v
            let labels (j : ℕ) := (nativePositionTrackLabels base j).2
            let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
            (∀ l : NativePositionLocalLabel 0,
              v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) ∧
            (∀ (a : Fin 3 → Fin 2 → ℂ) (hfin) f (hf : 2 ≤ f) (he : Even f)
                (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
              HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
                (prepared D g 0 (packet9RouteBReferencePlaneSeed D g a F hfin) f 0
                  (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E)) ∧
            ∀ j,
              (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
                let mask := nativeReceivingLowModeProjection c L j
                (∀ X, read (mask X) = read X) →
                HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
                  (read (mask (nativePositionTorusTrackTarget D g 1 0 j L 0)))) ∧
              Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ (R j) (R j)
                ((labels j).directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) ∧
              (∀ᶠ L in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
              nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
                ((labels j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g‖) ∧
              (∀ l, PlaneFlavourNeutral D ((labels j).colors 0 l) ∨ Y j 0 l = 0) ∧
              ∀ lab : NativePositionLocalLabel 0,
                nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
                  nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j) 0 lab -
                  nativePositionKineticContacts D g (j+1) 0 lab =
                  nativePositionPrescribedContacts D g 1 (j+1) 0 lab := by
  obtain ⟨S,hS,H⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  refine ⟨S,hS,?_⟩
  intro W b s P hs cap G hcap
  obtain ⟨r,M,hr,hM,hLinear⟩ := H P hs
  let d := min r ((1/201)/M)
  have hd : 0 < d := lt_min hr (div_pos (by norm_num) hM)
  have hQ : 0 ≤ M/s.val^2 := by positivity [s.property]
  refine packet9RouteB_selectedDerivativeOrdinaryTrack_of_guards P cap G hcap hd hQ ?_
  intro i g hg D
  have hg' : ‖(g : ℂ)‖ < d := by simpa only [Complex.norm_real] using hg
  have hgLin : ‖(g : ℂ)‖ < r := hg'.trans_le (min_le_left _ _)
  have hSmall : M * ‖(g : ℂ)‖ ≤ 1/201 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hM).mp (hg'.trans_le (min_le_right _ _))).le
  refine ⟨fun j => ((hLinear i (g : ℂ) hgLin j).1).trans hSmall,?_⟩
  intro j
  simpa only [Complex.norm_real] using
    selected_quartic_div_sqrtDisc_sq_le P i hM.le (j+1) ((hLinear i (g : ℂ) hgLin (j+1)).2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
