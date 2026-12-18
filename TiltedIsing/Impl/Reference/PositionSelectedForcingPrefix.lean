-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionMatchedForcingNet
public import TiltedIsing.Impl.Reference.PositionPlaneTrackFiniteNet
public import TiltedIsing.Impl.Reference.PositionSeedFiniteNet
import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Same-input forcing on the selected ordinary plane prefix -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A smaller spatial exponent reduces the comparison mass on each
signed family. The measure representatives and engineering weights agree. -/
theorem nativeJetPlaneFamilyMass_mono_spatial
    {I : Type*} {m : ℕ} (f : I → ℕ) (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m))
    {κ κ' : ℝ} (hκ : κ ≤ κ') (ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetPlaneFamilyMass f κ ρ s r dirs U ≤ nativeJetPlaneFamilyMass f κ' ρ s r dirs U := by
  unfold nativeJetPlaneFamilyMass
  apply ENNReal.tsum_le_tsum
  intro l
  let := hSlots l
  exact mul_le_mul' le_rfl (lintegral_mono fun x =>
    referencePlanar_steinerWeight_mono_parameter κ' κ hκ (r • x))

private theorem selectedPositionOrdinaryTrack_forcing_uniform_of_seedNet
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (κ κ' ρ : ℝ) (hκ : 0 < κ) (hReserve : κ < κ'), κ' ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      1 ≤ ρ →
      ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ seed : ℂ → NativePositionWords base.2,
      let Y g := nativePositionPlaneTrack base D g 1 0 (seed g)
      ∀ (K : Set ℂ) (N : ℕ),
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q,
        nativeJetPlaneFamilyMass (base.2.degree 0) κ' ρ 1 1 (base.2.directions 0)
          (seed g.val 0 - seed q.val 0) ≤ ε) →
      (∀ g ∈ K, ∀ j ≤ N+1, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ j ≤ N, ∃ B ≥ 0, ∀ g ∈ K, ‖packet7C3ComplexQuartic D (j+1) g‖ ≤ B) →
      (∀ g ∈ K, ∀ j ≤ N, nativeJetPlaneFamilyMass ((labels j).degree 0) κ' ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ ENNReal.ofReal (1/(4*θ))) →
      (∀ g ∈ K, ∀ j ≤ N, nativeJetPlaneFamilyMass ((labels j).degree 1) κ' ρ (R j) (R j)
        ((labels j).directions 1) (Y g j 1) < ⊤) →
      let forcing (j : ℕ) (L : ℝ) (g : ℂ) (hL : 0 < L) :=
        haveI : Fact (0 < t*L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        haveI : Fact (0 < R j*(t*L)) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        let out := nativePositionShellWordLabels (labels j) nativePositionLocalWordLabels
        let a := fun m l => nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y g j) m l -
          nativePositionKineticContacts D g (j+1) m l
        nativeJetFamilyMassAt (out.degree 0) (t*L) κ ρ (R j/2) (R j/2) (out.directions 0)
          (nativePositionShellRowsT_withContacts (labels j) D g j L (Y g j) 0 -
            nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (Y g j) a 0)
      ∀ j ≤ N, ∀ ε : ℝ≥0∞, 0 < ε → ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ g ∈ K, ∀ hL : 0 < L,
        forcing j L g hL ≤ ε := by
  obtain ⟨θN, ΓN, κN, hθN, hΓN, hκN, hTrack⟩ := selectedPositionPlaneTrack_finiteNet_of_seed P
  obtain ⟨θF, ΓF, κF, hθF, hΓF, hκF, hForcing⟩ :=
    selectedPositionOrdinaryShellRows_eventually_uniform_of_inputNet P
  let θ := max θN θF
  let Γ := max ΓN ΓF
  have hθ : 0 < θ := hθN.trans_le (le_max_left ..)
  refine ⟨θ, Γ, min κN κF, hθ, hΓN.trans (le_max_left ..), lt_min hκN hκF, ?_⟩
  intro κ κ' ρ hκ hReserve hCap hDegree hρ i D t base labels R seed Y K N hSeedNet
    hRatio hQuartic hOrd hMarked forcing j hj
  let M (k : ℕ) (m : Fin 2) :=
    nativeJetPlaneFamilyMass (m := m.val) ((labels k).degree m) κ ρ (R k) (R k) ((labels k).directions m)
  let M' (k : ℕ) (m : Fin 2) :=
    nativeJetPlaneFamilyMass (m := m.val) ((labels k).degree m) κ' ρ (R k) (R k) ((labels k).directions m)
  have hMono (k : ℕ) (m : Fin 2) (U : NativePositionWords (labels k)) : M k m (U m) ≤ M' k m (U m) :=
    nativeJetPlaneFamilyMass_mono_spatial ((labels k).degree m)
      (fun l => ⟨.inl ⟨0, (labels k).positive m l⟩⟩) hReserve.le ρ (R k) (R k) ((labels k).directions m) (U m)
  have hDegree' (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hDegree
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hDirs m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hCapMass (c : ℝ) (hc : 0 < c) (hcθ : c ≤ θ) (g : K) (k : ℕ) (hk : k ≤ N) :
      M k 0 (Y g.val k 0) ≤ ENNReal.ofReal (1/(4*c)) :=
    (hMono k 0 (Y g.val k)).trans ((hOrd g.val g.property k hk).trans (ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hcθ (by norm_num)))))
  have hSpatial (g : K) (k : ℕ) (hk : k ≤ N) (m : Fin 2) (l : (nativePositionTrackLabels base k).1 m) :
      (∫⁻ x, referencePlanar_steinerWeight κ' (R k • x) ∂(Y g.val k m l).variation) < ⊤ := by
    apply nativePositionPlane_integral_lt_top_of_mass (labels k) κ' ρ (R k) hρpos
      (inv_pos.mpr (pow_pos zero_lt_two _))
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact Fin.cases (motive := fun m => M' k m (Y g.val k m) < ⊤)
      ((hOrd g.val g.property k hk).trans_lt ENNReal.ofReal_lt_top)
      (fun l => by have h : l = 0 := Fin.eq_zero l; subst l; exact hMarked g.val g.property k hk) m
  have hParam (k : ℕ) (hk : k < j) : ∃ B : ℝ,
      ∀ (g : K) l, ‖nativePositionPrescribedContacts D g.val 1 (k+1) 0 l‖ ≤ B := by
    obtain ⟨B, hB, hQ⟩ := hQuartic k (hk.le.trans hj)
    refine ⟨B / s.val^2, fun g l => ?_⟩
    have hDiv : ‖((packet7C3NativeOrdinaryHistory D g.val).localCoefficients (k+1)).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ B / s.val^2 := by
      have hs := packet7C3SelectedChart_sqrtDisc_ge P i
      rw [packet7C3NativeOrdinaryHistory_quartic_eq, norm_div, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (s.property.trans_le hs)]
      exact (div_le_div_of_nonneg_right (hQ g.val g.property) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hB (pow_pos s.property 2) (pow_le_pow_left₀ s.property.le hs 2))
    change ‖nativePositionPrescribedOrdinaryContacts D g.val (k+1) l‖ ≤ B / s.val^2
    cases l with
    | inl l => simpa [nativePositionPrescribedOrdinaryContacts] using (show 0 ≤ B / s.val^2 by positivity)
    | inr l =>
      by_cases hl : l = nativePositionLocalQuarticColors
      · simpa only [nativePositionPrescribedOrdinaryContacts, if_pos hl] using hDiv
      · simpa [nativePositionPrescribedOrdinaryContacts, hl] using (show 0 ≤ B / s.val^2 by positivity)
  have hSeed (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q,
      M 0 0 (seed g.val 0 - seed q.val 0) ≤ ε := by
    obtain ⟨Q, hQ⟩ := hSeedNet ε hε
    refine ⟨Q, fun g => ?_⟩
    obtain ⟨q, hq, hNear⟩ := hQ g
    let U : NativePositionWords base.2 := seed g.val - seed q.val
    refine ⟨q, hq, (hMono 0 0 U).trans ?_⟩
    simp only [M', labels, nativePositionTrackLabels, R, pow_zero, inv_one, U, Pi.sub_apply]
    exact hNear
  have hNet := hTrack i base κ κ' ρ hκ hReserve (hCap.trans (min_le_left ..))
    (hDegree' ΓN (le_max_left ..)) 1 K (fun g => seed g.val) j hDirs
    (fun g k hk => hRatio g.val g.property k (hk.trans (hj.trans (Nat.le_succ N))))
    hParam (fun g k hk => hCapMass θN hθN (le_max_left ..) g k (hk.le.trans hj))
    (fun g k hk => (hMono k 1 (Y g.val k)).trans_lt (hMarked g.val g.property k (hk.le.trans hj)))
    (fun g k hk => hSpatial g k (hk.le.trans hj)) hSeed j le_rfl
  let U (g : K) : NativePositionPlaneWords (labels j) κ ρ (R j) := fun m =>
    ⟨Y g.val j m, Fin.cases (motive := fun m => M j m (Y g.val j m) < ⊤)
      ((hCapMass θF hθF (le_max_right ..) g j hj).trans_lt ENNReal.ofReal_lt_top)
      (fun l => by have h : l = 0 := Fin.eq_zero l; subst l
                   exact (hMono j 1 (Y g.val j)).trans_lt (hMarked g.val g.property j hj)) m⟩
  have hz (g : K) : ‖nativeStepRatio D g.val j‖ ≤ 1/2 ∧ nativeDivisor D g.val (j+1) ≠ 0 ∧
      ‖(nativeDivisor D g.val j)⁻¹‖ ≤ 17/16 ∧ ‖(nativeDivisor D g.val (j+1))⁻¹‖ ≤ 201/200 := by
    have hin := hRatio g.val g.property j (hj.trans (Nat.le_succ N))
    have hout := hRatio g.val g.property (j+1) (Nat.succ_le_succ hj)
    refine ⟨hin.trans (by norm_num), ?_, (nativeDivisor_inv_norm_le_of_smallStepRatio D g.val j hin).trans
      (by norm_num), nativeDivisor_inv_norm_le_of_smallStepRatio D g.val (j+1) hout⟩
    intro hzero
    rw [nativeDivisor_eq_one_add_stepRatio] at hzero
    have he : nativeStepRatio D g.val (j+1) = -1 := by linear_combination hzero
    rw [he, norm_neg, norm_one] at hout
    norm_num at hout
  intro ε hε
  obtain ⟨L₀,hL₀⟩ := hForcing i j (labels j) κ κ' ρ hκ hReserve (hCap.trans (min_le_right ..))
    (hDegree' ΓF (le_max_right ..)) K U (nativePositionTrackLabels_directions_length_le_two base hDirs j)
    hz (fun g => hSpatial g j hj) (fun g => hCapMass θF hθF (le_max_right ..) g j hj) hNet ε hε
  exact ⟨L₀, fun L hL g hg hp => hL₀ L hL ⟨g,hg⟩ hp⟩

/-- On the selected matched plane track, the common-label same-input
forcing is uniformly small on compact coupling sets through a fixed
guarded prefix. The incoming seed is selected at the stronger weight. -/
theorem selectedPositionOrdinaryTrack_forcing_uniform_of_prefixBudgets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    let S := selectedPositionOrdinaryTrackSeed_uniformComparison P
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (κ κ' ρ : ℝ) (hκ : 0 < κ) (hReserve : κ < κ'), κ' ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ (hρ : 1 ≤ ρ) (hcap : κ' ≤ S.choose),
      let H := S.choose_spec.2 ρ hρ
      ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let t := packet7InitialRadius D/2
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let seed := (H.choose_spec.choose_spec.2.2 i κ' (hκ.trans hReserve) hcap).choose_spec.choose
      let Y g := nativePositionPlaneTrack base D g 1 0 (seed g)
      ∀ (K : Set ℂ), IsCompact K → K ⊆ ball 0 H.choose → ∀ (N : ℕ),
      (∀ g ∈ K, ∀ j ≤ N+1, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ j ≤ N, ∃ B ≥ 0, ∀ g ∈ K, ‖packet7C3ComplexQuartic D (j+1) g‖ ≤ B) →
      (∀ g ∈ K, ∀ j ≤ N, nativeJetPlaneFamilyMass ((labels j).degree 0) κ' ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ ENNReal.ofReal (1/(4*θ))) →
      (∀ g ∈ K, ∀ j ≤ N, nativeJetPlaneFamilyMass ((labels j).degree 1) κ' ρ (R j) (R j)
        ((labels j).directions 1) (Y g j 1) < ⊤) →
      let forcing (j : ℕ) (L : ℝ) (g : ℂ) (hL : 0 < L) :=
        haveI : Fact (0 < t*L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        haveI : Fact (0 < R j*(t*L)) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        let out := nativePositionShellWordLabels (labels j) nativePositionLocalWordLabels
        let a := fun m l => nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y g j) m l -
          nativePositionKineticContacts D g (j+1) m l
        nativeJetFamilyMassAt (out.degree 0) (t*L) κ ρ (R j/2) (R j/2) (out.directions 0)
          (nativePositionShellRowsT_withContacts (labels j) D g j L (Y g j) 0 -
            nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (Y g j) a 0)
      ∀ j ≤ N, ∀ ε : ℝ≥0∞, 0 < ε → ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ g ∈ K, ∀ hL : 0 < L,
        forcing j L g hL ≤ ε := by
  intro S
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hForcing⟩ :=
    selectedPositionOrdinaryTrack_forcing_uniform_of_seedNet P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ κ' ρ hκ hReserve hCap hDegree hρ hcap H i D t base labels R seed Y K hK hSub N
  have hSeed := selectedPositionOrdinaryTrackSeed_finiteNet P ρ hρ i κ' (hκ.trans hReserve) hcap K hK hSub
  exact hForcing κ κ' ρ hκ hReserve hCap hDegree hρ i seed K N
    (fun ε hε => by
      obtain ⟨Q, hQ⟩ := hSeed ε hε
      exact ⟨Q, fun g => hQ g.val g.property⟩)

end TiltedIsing.Impl.Reference.Packet7R1
