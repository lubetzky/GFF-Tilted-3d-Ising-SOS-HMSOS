-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalOrdinarySeed
public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
import TiltedIsing.Impl.Reference.PositionOrdinaryReceivingPrefix
import TiltedIsing.Impl.Reference.PositionOrdinaryVacuumStep
import TiltedIsing.Impl.Reference.PositionOrdinaryMatchedContacts

/-! # Ordinary receiving from canonical seed data and prefix masses -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordinary prefix comparison with the vacuum guards strictly
before the current shell. -/
@[expose] def routeB_nativeOrdinaryTrackBeforeLogAt (D : AdaptedInfraredCutoffData) (g : ℂ)
    (κ ρ B : ℝ) (U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (j : ℕ) : Prop :=
  let base := nativePositionOrdinaryTrackSeedLabels
  let L := (nativePositionTrackLabels base j).2
  let Y := nativePositionPlaneTrack base D g 1 0 V j
  let X := nativePositionTorusTrack base D g 0 U j
  let R := ((2 : ℝ)^j)⁻¹
  let c := packet7InitialRadius D
  let T (t : ℝ) := c/2*t
  ‖nativeStepRatio D g j‖ ≤ 1/201 ∧
  nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (Y 0) ≤ ENNReal.ofReal (B*‖g‖) ∧
  Tendsto (fun t => nativeJetFamilyMassAt (L.degree 0) (T t) κ ρ R R
    (L.directions 0) (X t 0 - Y 0)) atTop (𝓝 0) ∧
  (∀ᶠ t in atTop, ∀ k < j, nativeReceivingVacuum D g t k ≠ 0) ∧
  ∀ᶠ t in atTop, ∀ (ht : 0 < T t) (read : Alg (irDim c t) →ₗ[ℂ] ℂ),
    let Q := nativeReceivingLowModeProjection c t j
    (∀ Z, read (Q Z) = read Z) →
    HasSum (fun l => read (nativePositionTorusTrackRow base D j t ht 0 (X t) l))
      (read (Q (nativePositionTorusTrackTarget D g 1 0 j t 0)))

/-- The canonical seed propagates its finite-period reads and the existing
vacuum guards using its neutral ordinary plane mass along the prefix. -/
theorem routeB_selectedCanonicalOrdinaryReceiving_of_seed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ d : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧ ∃ ε : ℝ → ℝ,
      (∀ ρ > 0, 0 < ε ρ) ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ ρ B : ℝ),
        ‖g‖ < d → 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ → B * ‖g‖ ≤ ε ρ →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T (t : ℝ) := c/2*t
        let base := nativePositionOrdinaryTrackSeedLabels
        let L (j : ℕ) := (nativePositionTrackLabels base j).2
        let V := selectedOrdinaryUVSeedWords P i g
        let Y := nativePositionPlaneTrack base D g 1 0 V
        let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
        ∀ (U : ℝ → NativePositionWords base.2),
          (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
          (∀ j, nativeJetPlaneFamilyMass ((L j).degree 0) κ ρ (R j) (R j)
            ((L j).directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g‖)) →
          (∀ j l, PlaneFlavourNeutral D ((L j).colors 0 l) ∨ Y j 0 l = 0) →
          Tendsto (fun t => nativeJetFamilyMassAt (base.2.degree 0) (T t) κ ρ 1 1
            (base.2.directions 0) (U t 0 - V 0)) atTop (𝓝 0) →
          (∀ᶠ t in atTop, ∀ (ht : 0 < T t) (read : Alg (irDim c t) →ₗ[ℂ] ℂ),
            let Q := nativeReceivingLowModeProjection c t 0
            (∀ Z, read (Q Z) = read Z) →
            HasSum (fun l => read (nativePositionTorusTrackRow base D 0 t ht 0 (U t) l))
              (read (Q (nativePositionTorusTrackTarget D g 1 0 0 t 0)))) →
          ∀ j, routeB_nativeOrdinaryTrackBeforeLogAt D g κ ρ B U V j := by
  obtain ⟨θP, ΓP, N, κP, dP, hθP, hΓP, hN, hκP, hdP, hPrefix⟩ :=
    selectedPositionOrdinaryTrack_prefix_of_seed_mass_and_contacts P
  obtain ⟨θC, ΓC, κC, dC, hθC, _, hκC, hdC, hContact⟩ :=
    selectedPositionOrdinaryTrack_contacts_of_neutralComparison P
  let Γ := max ΓP ΓC
  let eP (ρ : ℝ) := min (1/(8*θP)) (min 1 ((ρ * Real.sqrt (1/2))^2 * (1/201) / (72*(N+8*θP+1))))
  let e ρ := min (eP ρ) (1/(8*θC))
  refine ⟨Γ, min κP κC, min dP dC, hΓP.trans (le_max_left ..), lt_min hκP hκC,
    lt_min hdP hdC, e, ?_, ?_⟩
  · intro ρ hρ
    dsimp [e, eP]
    exact lt_min (lt_min (by positivity) (lt_min one_pos (by positivity)))
      (by positivity)
  intro i g κ ρ B hg hκ hCap hρ hSmall D c T base L V Y R U hz hM hNeutral hCmp₀ hRead₀
  simp only [lt_min_iff] at hg
  have hPrice {Γ' : ℝ} (h : Γ' ≤ Γ) : 20 * Real.sqrt Γ' ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans hρ
  have hCapP := hCap.trans (min_le_left κP κC)
  have hCapC := hCap.trans (min_le_right κP κC)
  have hP := hPrice (le_max_left ΓP ΓC)
  have hC := hPrice (le_max_right ΓP ΓC)
  have hDirs (m l k) : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hActivity (j : ℕ) : nativeJetPlaneFamilyMass ((L j).degree 0) κ ρ (R j) (R j)
      ((L j).directions 0) (Y j 0) ≤ ENNReal.ofReal (1/(8*θC)) :=
    (hM j).trans (ENNReal.ofReal_le_ofReal (hSmall.trans
      (min_le_right ..)))
  have hContacts (j : ℕ) (hRead : _) (hCmp : _)
      (hGuard : ∀ᶠ t in atTop, ∀ k < j+1, nativeReceivingVacuum D g t k ≠ 0) :=
    (hContact i g j base U V hg.2 (hz j) (hz (j+1)) κ ρ hκ hCapC hC hDirs (hNeutral j)
      hRead (hGuard.mono fun _ h k hk => h k (hk.trans (Nat.lt_succ_self j))) hCmp (hActivity j)).2
  have hRows := hPrefix i g 1 base U V κ ρ hg.1 hκ hCapP hP hDirs hRead₀ (by
      refine ENNReal.tendsto_nhds_zero.mpr fun ε hε =>
        ((ENNReal.tendsto_nhds_zero.mp hCmp₀) ε hε).mono fun t ht => ?_
      simp only [base, V, nativePositionTrackLabels, pow_zero, inv_one,
        nativePositionTorusTrack, nativeJetRecursiveTrack, nativePositionPlaneTrack]
      exact ht)
    (fun j _ => (hM j).trans (ENNReal.ofReal_le_ofReal (hSmall.trans (min_le_left ..))))
    (fun j _ => hContacts j)
  intro j
  obtain ⟨_, hRead, hCmp, hGuard⟩ := hRows j
  exact ⟨hz j, hM j, hCmp, hGuard, hRead⟩

/-- One more vacuum step supplies the current logarithm guard on the
same incoming ordinary words. -/
theorem routeB_nativeOrdinaryTrackAt_of_guardedComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (κ ρ B : ℝ),
        ‖g‖ < d → 0 ≤ κ → 16 * Real.sqrt Γ ≤ ρ → B * ‖g‖ ≤ 1/(8*θ) →
        let D := packet7C3SelectedChart P i
        ∀ (U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
          (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
          routeB_nativeOrdinaryTrackBeforeLogAt D g κ ρ B U V j →
          routeB_nativeOrdinaryTrackAt D g κ ρ B U V j := by
  obtain ⟨θ, Γ, d, hθ, hΓ, hd, hVac⟩ := selectedPositionOrdinaryVacuum_succ_of_receivingComparison P
  refine ⟨θ, Γ, d, hθ, hΓ, hd, ?_⟩
  intro i g j κ ρ B hg hκ hρ hSmall D U V h
  obtain ⟨hz, hMass, hCmp, hGuard, hRead⟩ := h
  let base := nativePositionOrdinaryTrackSeedLabels
  let L := (nativePositionTrackLabels base j).2
  let X := nativePositionTorusTrack base D g 0 U j
  let Y := nativePositionPlaneTrack base D g 1 0 V j
  refine ⟨hz, hMass, hCmp, ?_, hRead⟩
  as_aux_lemma =>
    have hLog := hVac i g j hg (hz.trans (by norm_num)) κ ρ hκ hρ L X Y
      (nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0)
      (by simpa only [nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add,
        nativePositionTorusTrackRow] using hRead)
      hGuard hCmp (hMass.trans (ENNReal.ofReal_le_ofReal hSmall))
    simpa only [nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add] using hLog

end TiltedIsing.Impl.Reference.Packet7R1
