-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedColumnOrdinaryPrefix
public import TiltedIsing.Impl.Reference.NativeColumnInitialBase
import TiltedIsing.Impl.Reference.NativeColumnSuccessor
import TiltedIsing.Impl.Reference.NativeBirthTransport
import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import Mathlib.Tactic

/-! # Signed columns along the selected receiving run -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual calibrated initial column and every local birth column
have signed large-period limits on one disc of the member selected using the GMT17 input. -/
theorem selectedNativeColumns_tendsto_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) w g,
        g ∈ ball (0 : ℂ) d →
        let D := packet7C3SelectedChart P i
        (∀ j, ∃ v : ℂ, Tendsto (fun L : ℝ => nativeInitialColumn D g w L j) atTop (𝓝 v)) ∧
        (∀ j t, t ≤ j → ∃ v : ℂ,
          Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t) atTop (𝓝 v)) := by
  obtain ⟨S, hS, hOrdinary⟩ := selectedNativeColumnOrdinaryPrefix_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨θ, Γ, cap, δ, hθ, hΓ, hcap, hδ, hSuccessor⟩ := selectedPositionColumn_successor_of_incoming P
  obtain ⟨dO, A, B, κO, ρ, hdO, hA, hB, hκO, hκcap, hρpos, hρΓ, ordT, ordP, hCarry, hOrd⟩ :=
    hOrdinary P hs Γ cap hcap
  have hρ : 1 ≤ ρ := by
    have hRoot : 1 ≤ Real.sqrt Γ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hΓ
    linarith
  obtain ⟨κU, dU, AU, hκU, hdU, hAU, hBase⟩ := selectedNativeInitialColumn_base P ρ hρ
  obtain ⟨dE, hdE, hEven⟩ := selectedInitialIterate_even_translate P
  obtain ⟨dQ, hdQ, hQuarter⟩ := selectedInitialIterate_quarterTurn P
  obtain ⟨dB, hdB, hBirthEven⟩ := selectedBirthIterate_even_translate P
  obtain ⟨dR, hdR, hBirthQuarter⟩ := selectedBirthIterate_quarterTurn P
  let κ := min κO κU
  have hκ : 0 < κ := lt_min hκO hκU
  have hκ' : κ ≤ κO := min_le_left ..
  let d := min dO (min dU (min dE (min dQ (min dB (min dR (min δ ((1/(8*θ))/B)))))))
  refine ⟨d, lt_min hdO (lt_min hdU (lt_min hdE (lt_min hdQ
    (lt_min hdB (lt_min hdR (lt_min hδ (by positivity))))))), ?_⟩
  intro i w g hg
  have hnorm := mem_ball_zero_iff.mp hg
  let gO : ball (0 : ℂ) dO := ⟨g, ball_subset_ball (min_le_left ..) hg⟩
  let D := packet7C3SelectedChart P i
  let c := packet7InitialRadius D
  let T (L : ℝ) := c/2*L
  let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let column (birth : Option ℕ) (j : ℕ) (L : ℝ) : Alg (irDim c L) :=
    match birth with
    | none => nativeInitialIterate D g w L j
    | some t => if j = t then nativeSourceUnit D g w L t else nativeBirthIterate D g w L j t
  have hColumn (birth : Option ℕ) (j : ℕ) (hj : birth.getD 0 ≤ j) : ∃ v : ℂ,
      Tendsto (fun L => nativeOutgoingProbe D g w L (j+1)
        (nativeReceivingTransfer D g L j (column birth j L))) atTop (𝓝 v) := by
    let start := birth.getD 0
    let x := column birth
    have hNext (j L) (hj : start ≤ j) :
        x (j+1) L = nativeReceivingRemainder D g w L j (x j L) := by
      cases birth with
      | none =>
        simp only [x, column, nativeInitialIterate, sourceRemainderEvolution,
          ite_eq_left (Nat.zero_le j), LinearMap.comp_apply]
      | some t =>
        change t ≤ j at hj
        have hne : j+1 ≠ t := by omega
        simp only [x, column, if_neg hne]
        by_cases hjt : j = t
        · subst j
          simp only [ite_true, nativeBirthIterate, sourceRemainderEvolution_self, LinearMap.id_apply]
        · have hlt : t+1 ≤ j := by omega
          simp only [if_neg hjt, nativeBirthIterate, sourceRemainderEvolution, ite_eq_left hlt,
            LinearMap.comp_apply]
    have hSym : ∀ᶠ L in atTop, ∀ hL : 0 < L, 1 ≤ T L → ∀ j : ℕ,
        parityMap _ (x j L) = x j L ∧
        (∀ z, nativeOrdinaryTranslate c L (T L) z (x j L) = x j L) ∧
        nativeChargeMap c L (x j L) = x j L ∧
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (x j L) =
          (Complex.I * ((w : ℤ) : ℂ)) • x j L := by
      cases birth with
      | none =>
        refine (hQuarter i g (hnorm.trans_le (by dsimp [d]; simp)) w).mono ?_
        intro L hTurn hL hTL j
        exact ⟨(hEven i g (hnorm.trans_le (by dsimp [d]; simp)) w L hL hTL (T L) j).1,
          (hEven i g (hnorm.trans_le (by dsimp [d]; simp)) w L hL hTL (T L) j).2,
          nativeChargeMap_initialIterate D g w L j, hTurn hL hTL j⟩
      | some t =>
        refine Eventually.of_forall fun L hL hTL j => ?_
        by_cases he : j = t
        · subst j
          simp only [x, column, ite_true]
          exact ⟨parityMap_nativeSourceUnit D g w L t,
            nativeOrdinaryTranslate_nativeSourceUnit D g w L t (T L),
            nativeChargeMap_sourceUnit D g w L t, quarterTurn_sourceUnit D g w hL t⟩
        · simp only [x, column, if_neg he]
          have h := hBirthEven i g (hnorm.trans_le (by dsimp [d]; simp)) w L hL hTL (T L) t j
          exact ⟨h.1, h.2, nativeChargeMap_birthIterate D g w L j t,
            hBirthQuarter i g (hnorm.trans_le (by dsimp [d]; simp)) w L hL hTL j t⟩
    let rep (j : ℕ) := ∃ (I : Fin 2 → Type) (labels : NativePositionWordLabels I)
        (u : ℝ → ∀ l : I 1, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (v : ∀ l : I 1, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ),
      (∀ l k, (labels.directions 1 l k).length ≤ 2) ∧
      nativeJetPlaneFamilyMass (labels.degree 1) κ ρ (R j) (R j) (labels.directions 1) v < ⊤ ∧
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ (R j) (R j)
        (labels.directions 1) (u L - v)) atTop (𝓝 0) ∧
      ∀ᶠ L in atTop, ∀ hL : 0 < L,
        haveI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
        let Q := nativeReceivingLowModeProjection c L j
        (j = 0 ∨ ∀ l, ¬ NativePositionIrrelevantLabel labels 1 l →
          ∃ γ, u L l = VectorMeasure.dirac 0 γ) ∧
        ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q z) = read z) →
          HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
            (labels.colors 1 l) (labels.directions 1 l) (u L l))) (read (Q (x j L)))
    have hSeed : rep start := by
      cases birth with
      | none =>
        change rep 0
        obtain ⟨u,v,hMass,hCmp,hRows⟩ := hBase i g (mem_ball_zero_iff.mpr
          (hnorm.trans_le (by dsimp [d]; simp))) w κ (min_le_right ..)
        refine ⟨_, nativeInitialColumnLabels (decide (w = 1)), u, v, fun _ _ => Nat.zero_le _,
          ?_, ?_, ?_⟩
        · simpa only [R, pow_zero, inv_one] using hMass
        · rw [show R 0 = 1 by simp [R]]
          exact hCmp
        · filter_upwards [hRows] with L hL
          intro hp
          let : Fact (0 < c/2*L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hp⟩
          refine ⟨Or.inl rfl, fun read hread => ?_⟩
          rw [hread]
          exact (hL).2 read
      | some t =>
        let base := nativePositionOrdinaryTrackSeedLabels.2
        let χ := decide (w = 1)
        let labels := nativeSeedLabels base χ
        let u := nativeSourceUnitAtomAmplitude D g t
        let v := nativeSeedWords base χ 0 u 1
        let : Unique (nativeSeedIndex (nativePositionOrdinaryTrackSeedLabels.1 0) 1) := inferInstanceAs (Unique PUnit)
        change rep t
        refine ⟨_, labels, fun _ => v, v, fun _ _ => Nat.zero_le _, ?_, ?_, ?_⟩
        · exact nativePositionContactAtoms_plane_mass_lt_top labels (fun _ _ => u) 1 κ ρ (R t)
        · have hz (L : ℝ) : nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ (R t) (R t)
              (labels.directions 1) (v - v) = 0 := by
            rw [sub_self]
            unfold nativeJetFamilyMassAt
            split <;> simp [nativeJetFamilyMass, nativeJetMass]
          simpa only [hz] using (tendsto_const_nhds :
            Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0))
        · refine Eventually.of_forall fun L hp => ?_
          let : Fact (0 < c/2*L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hp⟩
          refine ⟨Or.inr (fun _ _ => ⟨u, rfl⟩), fun read hread => ?_⟩
          rw [hread]
          have hUnit := nativeSourceUnitAtomWord_eq D g w hp t
          have hVal : (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
              (labels.colors 1 l) (labels.directions 1 l) (v l))) default = read (x t L) := by
            change read _ = read (if t = t then nativeSourceUnit D g w L t else nativeBirthIterate D g w L t t)
            rw [ite_eq_left rfl, ← hUnit]
            rfl
          rw [← hVal]
          exact hasSum_unique _
    have hStep (j : ℕ) (hj₀ : start ≤ j) (hj : rep j) : rep (j+1) ∧ ∃ v : ℂ,
        Tendsto (fun L => nativeOutgoingProbe D g w L (j+1)
          (nativeReceivingTransfer D g L j (x j L))) atTop (𝓝 v) := by
      obtain ⟨J, marked, U₁, V₁, hDirs₁, hMass₁, hCmp₁, hRead₁⟩ := hj
      let base := nativePositionOrdinaryTrackSeedLabels
      let ord := (nativePositionTrackLabels base j).2
      let U₀ (L : ℝ) := nativePositionTorusTrack base D g 0 (ordT i gO) j L 0
      let V₀ := nativePositionPlaneTrack base D g 1 0 (ordP i gO) j 0
      obtain ⟨hz, hLog, hRead₀, hCmp₀, hMass₀⟩ := hOrd i gO j
      have hz' := (hOrd i gO (j+1)).1
      let labels := nativeColumnLabels ord marked
      let U (L : ℝ) := nativeColumnWords ord marked (U₀ L) (U₁ L)
      let Y := nativeColumnWords ord marked V₀ V₁
      have hMass (m : Fin 2) :
          nativeJetPlaneFamilyMass (labels.degree m) κ ρ (R j) (R j) (labels.directions m) (Y m) < ⊤ := by
        fin_cases m
        · refine (nativeJetPlaneFamilyMass_mono_spatial _ (fun l => ⟨.inl ⟨0, ord.positive 0 l⟩⟩)
            hκ' ρ (R j) (R j) (ord.directions 0) V₀).trans_lt ?_
          exact hMass₀.trans_lt ENNReal.ofReal_lt_top
        · exact hMass₁
      let V : NativePositionPlaneWords labels κ ρ (R j) := fun m => ⟨Y m, hMass m⟩
      have hDirs₀ := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
      have hDirs m : ∀ l k, (labels.directions m l k).length ≤ 2 := by
        fin_cases m
        · exact hDirs₀
        · exact hDirs₁
      have hCmp (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L)
          κ ρ (R j) (R j) (labels.directions m) (U L m - (V m).val)) atTop (𝓝 0) := by
        fin_cases m
        · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCmp₀ (fun _ => bot_le) ?_
          intro L
          exact nativeJetFamilyMassAt_mono_spatial (ord.degree 0)
            (fun l => ⟨.inl ⟨0, ord.positive 0 l⟩⟩) (T L) hκ' ρ (R j) (R j)
            (ord.directions 0) (U₀ L - V₀)
        · exact hCmp₁
      have hAct : B * ‖g‖ < 1/(8*θ) := by
        rw [mul_comm, ← lt_div_iff₀ hB]
        exact hnorm.trans_le (by dsimp [d]; simp)
      have hOrdSmall : (nativeJetPlaneFamilyMass (labels.degree 0) κ ρ (R j) (R j)
          (labels.directions 0) (V 0).val).toReal < 1/(4*θ) := by
        refine (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_).trans_lt
          (hAct.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith only [hθ])))
        exact (nativeJetPlaneFamilyMass_mono_spatial (ord.degree 0)
          (fun l => ⟨.inl ⟨0, ord.positive 0 l⟩⟩) hκ' ρ (R j) (R j)
          (ord.directions 0) V₀).trans hMass₀
      have hT : Tendsto T atTop atTop :=
        (tendsto_const_mul_atTop_of_pos (half_pos (packet7InitialRadius_pos D))).mpr tendsto_id
      have hSide : ∀ᶠ L in atTop, 1 ≤ T L := hT.eventually_ge_atTop 1
      have e := hSuccessor i g w j (hnorm.trans_le (by dsimp [d]; simp)) hz hz' κ ρ hκ
        (hκ'.trans hκcap) hρΓ labels U V (x j) hDirs hOrdSmall hCmp
      have hLocal := e (by
        filter_upwards [hSide, hSym, hLog, hRead₀, hRead₁] with L hTL hSymL hLogL hR₀ hR₁
        intro hL
        let : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
        let Q := nativeReceivingLowModeProjection c L j
        have hQ (Z : Alg (irDim c L)) : Q (Q Z) = Q Z := by
          simp only [Q, nativeReceivingLowModeProjection_eq]
          apply torus_apply_idempotent
          intro k
          split_ifs <;> norm_num
        have hEvenL := hSymL hL hTL j
        have hNextSym := hSymL hL hTL (j+1)
        refine ⟨(hR₁ hL).1, hEvenL.1, hEvenL.2.1, ?_, ?_, hLogL.1, ?_, hLogL.2.1, ?_⟩
        · rw [← hNext j L hj₀]
          exact hNextSym.2.2.1
        · rw [← hNext j L hj₀]
          exact hNextSym.2.2.2
        · exact fun k hk => hLogL.2.2 k (hk.trans (Nat.lt_succ_self _))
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
              ((basis _).coord r (Q (nativePositionTorusTrackTarget D g 1 0 j L 0)))
            exact h
          · have h := (hR₁ hL).2 read hMask
            simp only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
            change HasSum _ ((basis _).coord r (Q (Q (x j L)))) at h
            rw [hQ] at h
            change HasSum (fun l => (basis _).coord r (Q (nativeSuccessorPairedJetWord c L (T L) a
              (marked.colors 1 l) (marked.directions 1 l) (U₁ L l))))
              ((basis _).coord r (Q (x j L)))
            exact h)
      obtain ⟨v, hv, u, hPlane, hCmpNext, hRowsNext⟩ := hLocal
      have hRNext : R (j+1) = R j / 2 := by simp only [R, pow_succ, mul_inv_rev]; ring
      refine ⟨?_, ⟨v, ?_⟩⟩
      · let plane := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j
          (fun m => (V m).val) (fun _ _ => 0) 1
        refine ⟨_, nativePositionShellWordLabels labels nativePositionLocalWordLabels, u, plane, ?_, ?_, ?_, ?_⟩
        · exact nativePositionShellWordLabels_directions_length_le_two labels nativePositionLocalWordLabels
            hDirs nativePositionLocalWordLabels_directions_length_le_two 1
        · simpa only [hRNext] using hPlane
        · simpa only [hRNext] using hCmpNext
        · exact hRowsNext.mono fun L hL hp => ⟨Or.inr (hL hp).1,
            fun read hread => by simpa only [hNext j L hj₀] using (hL hp).2 read hread⟩
      · exact hv
    have hRep (k : ℕ) (hk : start ≤ k) : rep k := by
      induction k, hk using Nat.le_induction with
      | base => exact hSeed
      | succ k hk ih => exact (hStep k hk ih).1
    exact (hStep j hj (hRep j hj)).2
  constructor
  · intro j
    obtain ⟨v, hv⟩ := hColumn none j (Nat.zero_le j)
    exact ⟨v, by simpa only [column, nativeInitialColumn_eq_read_iterate] using hv⟩
  · intro j t ht
    obtain ⟨v, hv⟩ := hColumn (some t) j ht
    by_cases he : j = t
    · subst j
      exact ⟨v - nativeCarry D t g, by
        simpa only [column, ite_true, nativeBirthColumn] using hv.sub tendsto_const_nhds⟩
    · simp only [column, ite_eq_right he] at hv
      exact ⟨v, hv.congr fun L => (nativeBirthColumn_eq_read_iterate D g w L (Ne.symm he)).symm⟩

/-- The initial column limit on the common selected disc. -/
theorem selectedNativeInitialColumn_tendsto_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) w g,
        g ∈ ball (0 : ℂ) d → ∀ j, ∃ v : ℂ,
          Tendsto (fun L : ℝ => nativeInitialColumn (packet7C3SelectedChart P i) g w L j)
            atTop (𝓝 v) := by
  obtain ⟨S, hS, h⟩ := selectedNativeColumns_tendsto_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, fun P hs => ?_⟩
  obtain ⟨d, hd, hDisc⟩ := h P hs
  exact ⟨d, hd, fun i w g hg => (hDisc i w g hg).1⟩

end TiltedIsing.Impl.Reference.Packet7R1
