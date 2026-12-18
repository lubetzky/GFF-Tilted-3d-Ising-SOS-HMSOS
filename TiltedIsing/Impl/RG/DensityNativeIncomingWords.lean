-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrack

import TiltedIsing.Impl.Reference.SelectedColumnPrefixTrimReserve
import TiltedIsing.Impl.Reference.NativeBirthTransport
import TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import Mathlib.Tactic

/-! # Weighted incoming words for the native density unit -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual masked shell input and the born or propagated source have
incoming words converging in weighted variation to the corresponding
plane birth track. The ordinary comparison and the marked comparison
use the same seed, period and degree weight. -/
theorem packet8Density_nativeBirthIncomingWords_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 < cap →
      ∃ d κ ρ B : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20*Real.sqrt G ≤ ρ ∧ 0 < B ∧
      ENNReal.ofReal (512*G/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 ∧
      ∃ seed : (W.weights × DressedSourceParameter s.val b) → ball (0 : ℂ) d →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
      ∀ i (g : ball (0 : ℂ) d) w t n,
        let D := packet7C3SelectedChart P i
        let j := t+n
        let c := packet7InitialRadius D
        let T (L : ℝ) := c/2*L
        let R := ((2 : ℝ)^j)⁻¹
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let labels := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
        let Y := nativePositionPlaneBirthTrack D g.val w t (seed i g) n
        let X (L : ℝ) (m : Fin 2) : Alg (irDim c L) := if m = 0 then
          nativePositionTorusTrackTarget D g.val 1 0 j L 0
          else if n = 0 then nativeSourceUnit D g.val w L t else nativeBirthIterate D g.val w L j t
        ‖nativeStepRatio D g.val j‖ ≤ 1/201 ∧
        (∀ m l k, (labels.directions m l k).length ≤ 2) ∧
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y 0) ≤
          ENNReal.ofReal (B * ‖g.val‖) ∧
        nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) (Y 1) < ⊤ ∧
        (∀ᶠ L in atTop,
          (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
            packet7C3UVProfile c packet7Gaussian g.val L N) ≠ 0) ∧
          Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g.val L j)
            (substitute (X L 0)) r)‖) ∧ ∀ k < j+1, nativeReceivingVacuum D g.val L k ≠ 0) ∧
        ∃ U : ℝ → NativePositionWords labels,
          (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
            (labels.directions m) (U L m - Y m)) atTop (𝓝 0)) ∧
          ∀ᶠ L in atTop, ∀ (hL : 0 < L) (m : Fin 2) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
            haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
            let Q := nativeReceivingLowModeProjection c L j
            (∀ z, read (Q z) = read z) →
            HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
              (labels.colors m l) (labels.directions m l) (U L m l))) (read (Q (X L m))) := by
  obtain ⟨S, hS, hOrdinary⟩ := selectedNativeColumnOrdinaryPrefix_of_proposition10_and_trimReserve
    support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs G κ₀ hκ₀
  obtain ⟨θ, Γ, cap, δ, hθ, _, hcap, hδ, hSuccessor⟩ := selectedPositionColumn_successor_with_planeProbe P
  obtain ⟨dO, _, B, κ, ρ, hdO, _, hB, hκ, hκcap, hρ, hρΓ, hTrim, ordT, ordP, _, hOrd⟩ :=
    hOrdinary P hs (max Γ G) (min cap κ₀) (lt_min hcap hκ₀)
  have hWeight {C : ℝ} (hC : C ≤ max Γ G) : 20 * Real.sqrt C ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC) (by norm_num)).trans hρΓ
  have hTrimG : ENNReal.ofReal (512*G/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrim
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right Γ G) (by norm_num)) (sq_nonneg ρ))
      (nativePositionPlaneTrimConstant_nonneg κ)
  obtain ⟨dB, hdB, hBirthEven⟩ := selectedBirthIterate_even_translate P
  obtain ⟨dR, hdR, hBirthQuarter⟩ := selectedBirthIterate_quarterTurn P
  let d := min dO (min dB (min dR (min δ ((1/(8*θ))/B))))
  let lift (g : ball (0 : ℂ) d) : ball (0 : ℂ) dO := ⟨g.val, ball_subset_ball (min_le_left ..) g.property⟩
  refine ⟨d, κ, ρ, B, lt_min hdO (lt_min hdB (lt_min hdR (lt_min hδ (by positivity)))),
    hκ, hκcap.trans (min_le_right ..), hρ, hWeight (le_max_right ..), hB, hTrimG,
    fun i g => ordP i (lift g), ?_⟩
  intro i gSub w t n D j c T Rj a labels Yj X
  let g := gSub.val
  have hnorm : ‖g‖ < d := mem_ball_zero_iff.mp gSub.property
  let gO := lift gSub
  let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
  let χ := decide (w = 1)
  let label k := (nativePositionPlaneBirthLabels χ t k).2
  let Y (k : ℕ) : NativePositionWords (label k) := nativePositionPlaneBirthTrack D g w t (ordP i gO) k
  let x (j : ℕ) (L : ℝ) : Alg (irDim c L) :=
    if j = t then nativeSourceUnit D g w L t else nativeBirthIterate D g w L j t
  have hNext (j L) (hj : t ≤ j) :
      x (j+1) L = nativeReceivingRemainder D g w L j (x j L) := by
    have hne : j+1 ≠ t := by omega
    simp only [x, ite_eq_right hne]
    by_cases hjt : j = t
    · subst j
      simp only [ite_true, nativeBirthIterate, sourceRemainderEvolution_self, LinearMap.id_apply]
    · have hlt : t+1 ≤ j := by omega
      simp only [ite_eq_right hjt, nativeBirthIterate, sourceRemainderEvolution, ite_eq_left hlt,
        LinearMap.comp_apply]
  have hSym (L : ℝ) (hL : 0 < L) (hTL : 1 ≤ T L) (j : ℕ) :
      parityMap _ (x j L) = x j L ∧
      (∀ z, nativeOrdinaryTranslate c L (T L) z (x j L) = x j L) ∧
      nativeChargeMap c L (x j L) = x j L ∧
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (x j L) =
        (Complex.I * ((w : ℤ) : ℂ)) • x j L := by
    by_cases he : j = t
    · subst j
      simp only [x, ite_true]
      exact ⟨parityMap_nativeSourceUnit D g w L t,
        nativeOrdinaryTranslate_nativeSourceUnit D g w L t (T L),
        nativeChargeMap_sourceUnit D g w L t, quarterTurn_sourceUnit D g w hL t⟩
    · simp only [x, ite_eq_right he]
      have h := hBirthEven i g (hnorm.trans_le (by dsimp [d]; simp)) w L hL hTL (T L) t j
      exact ⟨h.1, h.2, nativeChargeMap_birthIterate D g w L j t,
        hBirthQuarter i g (hnorm.trans_le (by dsimp [d]; simp)) w L hL hTL j t⟩
  let base := nativePositionOrdinaryTrackSeedLabels
  have hOrdinaryMass (k : ℕ) :
      nativeJetPlaneFamilyMass ((label k).degree 0) κ ρ (R (t+k)) (R (t+k))
        ((label k).directions 0) (Y k 0) ≤ ENNReal.ofReal (B * ‖g‖) := by
    dsimp only [Y]
    rw [nativePositionPlaneBirthTrack_ordinary]
    exact (hOrd i gO (t+k)).2.2.2.2
  have hDirs (k : ℕ) : ∀ m l q, ((label k).directions m l q).length ≤ 2 := by
    induction k with
    | zero =>
      exact nativeSeedLabels_directions_length_le _ _
        (nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) t 0)
    | succ k ih =>
      refine Fin.cases ?_ (fun m => ?_)
      · exact nativePositionTrackLabels_directions_length_le_two base
          (fun _ _ _ => Nat.zero_le _) (t+(k+1)) 0
      · obtain rfl : m = 0 := Fin.eq_zero m
        exact nativePositionShellWordLabels_directions_length_le_two _ _ ih
          nativePositionLocalWordLabels_directions_length_le_two 1
  let rep (k : ℕ) := ∃ u : ℝ → ∀ l, VectorMeasure ((Fin ((label k).degree 1 l) ⊕ Fin (1 : Fin 2).val) → ℝ × ℝ) ℂ,
    nativeJetPlaneFamilyMass ((label k).degree 1) κ ρ (R (t+k)) (R (t+k))
      ((label k).directions 1) (Y k 1) < ⊤ ∧
    Tendsto (fun L => nativeJetFamilyMassAt ((label k).degree 1) (T L) κ ρ (R (t+k)) (R (t+k))
      ((label k).directions 1) (u L - Y k 1)) atTop (𝓝 0) ∧
    ∀ᶠ L in atTop, ∀ hL : 0 < L,
      haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
      let Q := nativeReceivingLowModeProjection c L (t+k)
      (∀ l, ¬ NativePositionIrrelevantLabel (label k) 1 l → ∃ γ, u L l = VectorMeasure.dirac 0 γ) ∧
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
          ((label k).colors 1 l) ((label k).directions 1 l) (u L l))) (read (Q (x (t+k) L)))
  have hSeed : rep 0 := by
    let : Unique ((nativePositionPlaneBirthLabels χ t 0).1 1) := inferInstanceAs (Unique PUnit)
    refine ⟨fun _ => Y 0 1, ?_, ?_, ?_⟩
    · exact nativePositionContactAtoms_plane_mass_lt_top (label 0)
        (fun _ _ => nativeSourceUnitAtomAmplitude D g t) 1 κ ρ (R t)
    · have hz (L : ℝ) : nativeJetFamilyMassAt ((label 0).degree 1) (T L) κ ρ (R t) (R t)
          ((label 0).directions 1) (Y 0 1 - Y 0 1) = 0 := by
        rw [sub_self]
        unfold nativeJetFamilyMassAt
        split <;> simp [nativeJetFamilyMass, nativeJetMass]
      simpa only [Nat.add_zero, hz] using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · refine Eventually.of_forall fun L hp => ?_
      let : Fact (0 < c/2*L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hp⟩
      refine ⟨fun _ _ => ⟨nativeSourceUnitAtomAmplitude D g t, rfl⟩, fun read hread => ?_⟩
      rw [hread]
      have hUnit := nativeSourceUnitAtomWord_eq D g w hp t
      have hVal : (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
          ((label 0).colors 1 l) ((label 0).directions 1 l) (Y 0 1 l))) default = read (x t L) := by
        change read _ = read (if t = t then nativeSourceUnit D g w L t else nativeBirthIterate D g w L t t)
        rw [ite_eq_left rfl, ← hUnit]
        rfl
      change HasSum _ (read (x t L))
      rw [← hVal]
      exact hasSum_unique _
  have hStep (k : ℕ) (hk : rep k) : rep (k+1) := by
    obtain ⟨u, hMass₁, hCmp₁, hRead₁⟩ := hk
    let j := t+k
    let ord := (nativePositionTrackLabels base j).2
    let U₀ L := nativePositionTorusTrack base D g 0 (ordT i gO) j L 0
    let U (L : ℝ) : NativePositionWords (label k) :=
      nativeColumnWords ord (nativePositionPlaneBirthMarkedLabels χ t k).2 (U₀ L) (u L)
    obtain ⟨hz, hLog, hRead₀, hCmp₀, _⟩ := hOrd i gO j
    have hz' := (hOrd i gO (j+1)).1
    have hMass (m : Fin 2) :
        nativeJetPlaneFamilyMass ((label k).degree m) κ ρ (R j) (R j) ((label k).directions m)
          (Y k m) < ⊤ := by
      fin_cases m
      · exact (hOrdinaryMass k).trans_lt ENNReal.ofReal_lt_top
      · exact hMass₁
    let V : NativePositionPlaneWords (label k) κ ρ (R j) := fun m => ⟨Y k m, hMass m⟩
    have hCmp (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt ((label k).degree m) (T L)
        κ ρ (R j) (R j) ((label k).directions m) (U L m - (V m).val)) atTop (𝓝 0) := by
      fin_cases m
      · have hOrdY : Y k 0 = nativePositionPlaneTrack base D g 1 0 (ordP i gO) j 0 :=
          nativePositionPlaneBirthTrack_ordinary D g w t k (ordP i gO)
        change Tendsto (fun L => nativeJetFamilyMassAt ((label k).degree 0) (T L)
            κ ρ (R j) (R j) ((label k).directions 0) (U L 0 - Y k 0)) atTop (𝓝 0)
        simp_rw [hOrdY]
        exact hCmp₀
      · exact hCmp₁
    have hAct : B * ‖g‖ < 1/(8*θ) := by
      rw [mul_comm, ← lt_div_iff₀ hB]
      exact hnorm.trans_le (by dsimp [d]; simp)
    have hOrdSmall : (nativeJetPlaneFamilyMass ((label k).degree 0) κ ρ (R j) (R j)
        ((label k).directions 0) (V 0).val).toReal < 1/(4*θ) :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (hOrdinaryMass k)).trans_lt
        (hAct.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith only [hθ])))
    have hT : Tendsto T atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (half_pos (packet7InitialRadius_pos D))).mpr tendsto_id
    have hSide : ∀ᶠ L in atTop, 1 ≤ T L := hT.eventually_ge_atTop 1
    have hStart : t ≤ j := Nat.le_add_right _ _
    have e := hSuccessor i g w j (hnorm.trans_le (by dsimp [d]; simp)) hz hz'
      κ ρ hκ (hκcap.trans (min_le_left ..)) (hWeight (le_max_left ..))
      (label k) U V (x j) (hDirs k) hOrdSmall hCmp
    have hLocal := e (by
      filter_upwards [hSide, hLog, hRead₀, hRead₁] with L hTL hLogL hR₀ hR₁
      intro hL
      let : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
      let Q := nativeReceivingLowModeProjection c L j
      have hQ (Z : Alg (irDim c L)) : Q (Q Z) = Q Z := by
        simp only [Q, nativeReceivingLowModeProjection_eq]
        apply torus_apply_idempotent
        intro q
        split_ifs <;> norm_num
      have hEvenL := hSym L hL hTL j
      have hNextSym := hSym L hL hTL (j+1)
      refine ⟨Or.inr (hR₁ hL).1, hEvenL.1, hEvenL.2.1, ?_, ?_, hLogL.1,
        fun q hq => hLogL.2.2 q (hq.trans (Nat.lt_succ_self _)), hLogL.2.1, ?_⟩
      · rw [← hNext j L hStart]
        exact hNextSym.2.2.1
      · rw [← hNext j L hStart]
        exact hNextSym.2.2.2
      · intro m r
        let read := (basis _).coord r ∘ₗ Q.toLinearMap
        have hMask Z : read (Q Z) = read Z := congrArg ((basis _).coord r) (hQ Z)
        fin_cases m
        · have h := hR₀ Fact.out read hMask
          simp only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
          change HasSum _ ((basis _).coord r (Q (Q (nativePositionTorusTrackTarget D g 1 0 j L 0)))) at h
          rw [hQ] at h
          change HasSum (fun l => (basis _).coord r (Q (nativeSuccessorPairedJetWord c L (T L) a
            (ord.colors 0 l) (ord.directions 0 l) (U₀ L l))))
            ((basis _).coord r (Q (nativePositionTorusTrackTarget D g 1 0 j L 0))) at h
          exact h
        · have h := (hR₁ hL).2 read hMask
          simp only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
          change HasSum _ ((basis _).coord r (Q (Q (x j L)))) at h
          rw [hQ] at h
          exact h)
    obtain ⟨_, u', hPlane, hCmpNext, hRowsNext⟩ := hLocal
    have hRNext : R (t+(k+1)) = R j / 2 := by
      change R (j+1) = R j/2
      simp only [R, pow_succ, mul_inv_rev]
      ring
    have hYNext : Y (k+1) 1 = nativePositionShellRowsP (label k) nativePositionLocalWordLabels
        D g j (fun m => (V m).val) (fun _ _ => 0) 1 :=
      nativePositionPlaneBirthTrack_marked_succ D g w t k (ordP i gO)
    refine ⟨u', ?_, ?_, ?_⟩
    · rw [hRNext, hYNext]
      exact hPlane
    · simp_rw [hRNext, hYNext]
      exact hCmpNext
    · filter_upwards [hRowsNext] with L hL
      intro hp
      refine ⟨(hL hp).1, fun read hread => ?_⟩
      change HasSum _ (read (nativeReceivingLowModeProjection c L (j+1) (x (j+1) L)))
      rw [hNext j L hStart]
      exact (hL hp).2 read hread
  have hRep (k : ℕ) : rep k := Nat.rec hSeed hStep k
  obtain ⟨u, hMass₁, hCmp₁, hRead₁⟩ := hRep n
  let ord := (nativePositionTrackLabels base j).2
  let U₀ L := nativePositionTorusTrack base D g 0 (ordT i gO) j L 0
  let U (L : ℝ) : NativePositionWords labels :=
    nativeColumnWords ord (nativePositionPlaneBirthMarkedLabels χ t n).2 (U₀ L) (u L)
  obtain ⟨hz, hLog, hRead₀, hCmp₀, _⟩ := hOrd i gO j
  refine ⟨hz, hDirs n, hOrdinaryMass n, hMass₁, ?_, U, ?_, ?_⟩
  · simpa only [X, ite_eq_left rfl] using hLog
  · intro m
    fin_cases m
    · have hOrdY : Yj 0 = nativePositionPlaneTrack base D g 1 0 (ordP i gO) j 0 :=
        nativePositionPlaneBirthTrack_ordinary D g w t n (ordP i gO)
      change Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L)
          κ ρ Rj Rj (labels.directions 0) (U L 0 - Yj 0)) atTop (𝓝 0)
      simp_rw [hOrdY]
      exact hCmp₀
    · exact hCmp₁
  · filter_upwards [hRead₀, hRead₁] with L h₀ h₁
    intro hL m read Q hMask
    have hT : 0 < T L := mul_pos (half_pos (packet7InitialRadius_pos D)) hL
    letI : Fact (0 < T L) := ⟨hT⟩
    fin_cases m
    · change HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors 0 l) (labels.directions 0 l) (U L 0 l))) (read (Q (X L 0)))
      have hx : X L 0 = nativePositionTorusTrackTarget D g 1 0 j L 0 := by
        simp only [X, ite_eq_left rfl, g]
      rw [hx]
      exact h₀ hT read hMask
    · have hx : X L 1 = x j L := by
        by_cases hn : n = 0
        · subst n
          simp [X, x, j, g]
        · have hj : j ≠ t := by dsimp [j]; omega
          simp [X, x, hn, hj, g]
      change HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors 1 l) (labels.directions 1 l) (U L 1 l))) (read (Q (X L 1)))
      rw [hx]
      exact (h₁ hL).2 read hMask

end TiltedIsing.Impl.Reference.Packet7R1
