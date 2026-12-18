-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.DensityShortLagBirthColumnSuccessor

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
public import TiltedIsing.Impl.Reference.PlaneBirthTrack
import TiltedIsing.Impl.Reference.NativeBirthTransport
import TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
import Mathlib.Tactic

/-! # Native birth limits on supplied ordinary receiving words -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual birth column has its signed plane contact limit on the
caller's ordinary receiving track. The same track has zero Taylor
contact in the opposite output chirality. -/
theorem shortLag_nativeBirthColumn_and_passiveContact_of_ordinaryTrack
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap d : ℝ, 0 < θ ∧ 0 < cap ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ ρ B : ℝ),
        ‖g‖ < d → 0 < κ → κ ≤ cap → 20 * Real.sqrt Γ ≤ ρ → 0 < B →
        B * ‖g‖ < 1/(8*θ) →
        let D := packet7C3SelectedChart P i
        ∀ (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
          (ordP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
          (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B ordT ordP j) →
          ∀ (w : ℤˣ) (t n : ℕ),
            let L := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
            let U := nativePositionPlaneBirthTrack D g w t ordP n
            let c := nativePositionPlaneMarkedTaylorContact L D g (t+n) U
              (nativePositionLocalPairColors (decide (w = 1)))
            let R := ((2 : ℝ)^(t+n))⁻¹
            (∀ m l q, (L.directions m l q).length ≤ 2) ∧
            (∀ m, nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m) (U m) < ⊤) ∧
            (∀ v : ℤˣ, v ≠ w →
              nativePositionPlaneMarkedTaylorContact L D g (t+n) U
                (nativePositionLocalPairColors (decide (v = 1))) = 0) ∧
            Tendsto (fun L : ℝ => nativeBirthColumn D g w L (t+n) t) atTop
              (𝓝 (c / nativeSourceUnitAtomAmplitude D g (t+n+1) -
                if n = 0 then nativeCarry D t g else 0)) := by
  obtain ⟨θ, Γ, cap, δ, hθ, _, hcap, hδ, hSuccessor⟩ := shortLag_selectedPositionColumn_successor_with_passiveContact P
  obtain ⟨dB, hdB, hBirthEven⟩ := selectedBirthIterate_even_translate P
  obtain ⟨dR, hdR, hBirthQuarter⟩ := selectedBirthIterate_quarterTurn P
  refine ⟨θ, Γ, cap, min dB (min dR δ), hθ, hcap, lt_min hdB (lt_min hdR hδ), ?_⟩
  intro i g κ ρ B hg hκ hκcap hρΓ _ hAct D ordT ordP hOrd w t n
  obtain ⟨hgB, hgR, hgS⟩ := lt_min_iff.mp hg |>.imp_right lt_min_iff.mp
  let c := packet7InitialRadius D
  let T (L : ℝ) := c/2*L
  let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let χ := decide (w = 1)
  let label k := (nativePositionPlaneBirthLabels χ t k).2
  let Y (k : ℕ) : NativePositionWords (label k) := nativePositionPlaneBirthTrack D g w t (ordP) k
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
      have h := hBirthEven i g hgB w L hL hTL (T L) t j
      exact ⟨h.1, h.2, nativeChargeMap_birthIterate D g w L j t,
        hBirthQuarter i g hgR w L hL hTL j t⟩
  let base := nativePositionOrdinaryTrackSeedLabels
  have hOrdinaryMass (k : ℕ) :
      nativeJetPlaneFamilyMass ((label k).degree 0) κ ρ (R (t+k)) (R (t+k))
        ((label k).directions 0) (Y k 0) ≤ ENNReal.ofReal (B * ‖g‖) := by
    dsimp only [Y]
    rw [nativePositionPlaneBirthTrack_ordinary]
    exact (hOrd (t+k)).2.1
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
  have hStep (k : ℕ) (hk : rep k) :
      rep (k+1) ∧
      (∀ v : ℤˣ, v ≠ w →
        nativePositionPlaneMarkedTaylorContact (label k) D g (t+k) (Y k)
          (nativePositionLocalPairColors (decide (v = 1))) = 0) ∧
      Tendsto (fun L => nativeOutgoingProbe D g w L (t+k+1)
        (nativeReceivingTransfer D g L (t+k) (x (t+k) L))) atTop
          (𝓝 (nativePositionPlaneMarkedTaylorContact (label k) D g (t+k) (Y k)
            (nativePositionLocalPairColors χ) / nativeSourceUnitAtomAmplitude D g (t+k+1))) := by
    obtain ⟨u, hMass₁, hCmp₁, hRead₁⟩ := hk
    let j := t+k
    let ord := (nativePositionTrackLabels base j).2
    let U₀ L := nativePositionTorusTrack base D g 0 (ordT) j L 0
    let U (L : ℝ) : NativePositionWords (label k) :=
      nativeColumnWords ord (nativePositionPlaneBirthMarkedLabels χ t k).2 (U₀ L) (u L)
    obtain ⟨hz, _, hCmp₀, hLog, hRead₀⟩ := hOrd j
    have hz' := (hOrd (j+1)).1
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
      · have hOrdY : Y k 0 = nativePositionPlaneTrack base D g 1 0 (ordP) j 0 :=
          nativePositionPlaneBirthTrack_ordinary D g w t k (ordP)
        change Tendsto (fun L => nativeJetFamilyMassAt ((label k).degree 0) (T L)
            κ ρ (R j) (R j) ((label k).directions 0) (U L 0 - Y k 0)) atTop (𝓝 0)
        simp_rw [hOrdY]
        exact hCmp₀
      · exact hCmp₁
    have hOrdSmall : (nativeJetPlaneFamilyMass ((label k).degree 0) κ ρ (R j) (R j)
        ((label k).directions 0) (V 0).val).toReal < 1/(4*θ) :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (hOrdinaryMass k)).trans_lt
        (hAct.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith only [hθ])))
    have hT : Tendsto T atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (half_pos (packet7InitialRadius_pos D))).mpr tendsto_id
    have hSide : ∀ᶠ L in atTop, 1 ≤ T L := hT.eventually_ge_atTop 1
    have hStart : t ≤ j := Nat.le_add_right _ _
    have e := hSuccessor i g w j hgS hz hz'
      κ ρ hκ hκcap hρΓ
      (label k) U V (x j) (hDirs k) hOrdSmall hCmp
    have hLocal := e (by
      filter_upwards [hSide, hLog, hRead₀, hRead₁] with L hTL hLogL hR₀ hR₁
      intro hL
      let : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
      have hEvenL := hSym L hL hTL j
      have hNextSym := hSym L hL hTL (j+1)
      refine ⟨Or.inr (hR₁ hL).1, hEvenL.1, hEvenL.2.1, ?_, ?_, hLogL.1,
        fun q hq => hLogL.2.2 q (hq.trans (Nat.lt_succ_self _)), hLogL.2.1, ?_⟩
      · rw [← hNext j L hStart]
        exact hNextSym.2.2.1
      · rw [← hNext j L hStart]
        exact hNextSym.2.2.2
      · intro m
        fin_cases m
        · exact maskedNativeCoordinates_of_reads c L j
            (nativePositionTorusTrackRow base D j L Fact.out 0
              (nativePositionTorusTrack base D g 0 ordT j L)) _ (hR₀ Fact.out)
        · exact maskedNativeCoordinates_of_reads c L j _ _ (hR₁ hL).2)
    obtain ⟨hv, hPassive, u', hPlane, hCmpNext, hRowsNext⟩ := hLocal
    have hRNext : R (t+(k+1)) = R j / 2 := by
      change R (j+1) = R j/2
      simp only [R, pow_succ, mul_inv_rev]
      ring
    have hYNext : Y (k+1) 1 = nativePositionShellRowsP (label k) nativePositionLocalWordLabels
        D g j (fun m => (V m).val) (fun _ _ => 0) 1 :=
      nativePositionPlaneBirthTrack_marked_succ D g w t k (ordP)
    refine ⟨⟨u', ?_, ?_, ?_⟩, hPassive, hv⟩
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
  have hRep (k : ℕ) : rep k := Nat.rec hSeed (fun k hk => (hStep k hk).1) k
  obtain ⟨_, hPassive, hv⟩ := hStep n (hRep n)
  refine ⟨hDirs n, ?_, hPassive, ?_⟩
  · intro m
    fin_cases m
    · exact (hOrdinaryMass n).trans_lt ENNReal.ofReal_lt_top
    · obtain ⟨_, hMarked, _, _⟩ := hRep n
      exact hMarked
  cases n with
  | zero =>
    simpa only [Nat.add_zero, x, ite_true, nativeBirthColumn] using hv.sub tendsto_const_nhds
  | succ n =>
    have he : t+(n+1) ≠ t := by omega
    have he' := Ne.symm he
    simp only [Nat.succ_ne_zero, ite_false, sub_zero]
    refine hv.congr fun L => ?_
    simpa only [x, ite_eq_right he] using
      (nativeBirthColumn_eq_read_iterate D g w L he').symm

end TiltedIsing.Impl.Reference.Packet7R1
