-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedLagHolomorphy
import TiltedIsing.Impl.Reference.NativeColumnBoundedStep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.SelectedColumnSeeds
import TiltedIsing.Impl.Reference.NativeBirthTransport
import TiltedIsing.Impl.Reference.NativeColumnUniformReadout
import TiltedIsing.Impl.Reference.NativeColumnEvolution
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.PositionShellStepReads
import Mathlib.Tactic

/-! # Uniform fixed-lag bounds on the native receiving run -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On a common coupling disc, each signed finite-period lag has a finite
bound after a period threshold chosen before the coupling. -/
theorem selectedNativeFiniteLag_uniformBound_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d > 0, ∀ i (w : ℤˣ) (j l : ℕ), l ≤ j → ∃ M ≥ 0,
        ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
          ‖nativeBirthColumn (D i) g w L j (j-l) +
            if l = j then nativeInitialColumn (D i) g w L j else 0‖ ≤ M := by
  obtain ⟨S, hS, hOrdinary⟩ :=
    selectedNativeOrdinaryUniformReceivingRows_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs D
  obtain ⟨θs, Γs, cap, δ, hθs, hΓs, hcap, hδ, hShell⟩ :=
    selectedPositionColumn_boundedStep_of_finiteMass P
  obtain ⟨θv, Γv, dv, hθv, hΓv, hdv, hVacLog⟩ :=
    selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  obtain ⟨r, κo, ρ, e, hr, hκo, hκcap, hρ, hρΓ, he, hθe, hOrd⟩ :=
    hOrdinary P hs (max θs θv) (max Γs Γv) cap (lt_of_lt_of_le hθs (le_max_left ..)) hcap
  obtain ⟨κu, du, Au, hκu, hdu, hAu, hInitial⟩ := selectedNativeInitialInput_labelledSeed_uniform P ρ hρ
  obtain ⟨dq, hdq, hQuarter⟩ := selectedInitialIterate_quarterTurn_uniform P
  obtain ⟨de, hde, hEven⟩ := selectedInitialIterate_even_translate P
  obtain ⟨db, hdb, hBirthEven⟩ := selectedBirthIterate_even_translate P
  obtain ⟨dt, hdt, hBirthTurn⟩ := selectedBirthIterate_quarterTurn P
  let κ := min κo κu
  have hκ : 0 < κ := lt_min hκo hκu
  have hΓs' : 20 * Real.sqrt Γs ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γs Γv)) (by norm_num)).trans hρΓ
  have hΓv' : 20 * Real.sqrt Γv ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γs Γv)) (by norm_num)).trans hρΓ
  have hSmallS := (mul_le_mul_of_nonneg_right (le_max_left θs θv) he.le).trans hθe
  have hSmallV := (mul_le_mul_of_nonneg_right (le_max_right θs θv) he.le).trans hθe
  obtain ⟨C, B, hC, hB, hStep⟩ := hShell κ ρ e hκ ((min_le_left ..).trans hκcap)
    hρ hΓs' he.le hSmallS
  let d := min r (min δ (min dv (min du (min dq (min de (min db dt))))))
  have hd : 0 < d := lt_min hr (lt_min hδ (lt_min hdv
    (lt_min hdu (lt_min hdq (lt_min hde (lt_min hdb hdt))))))
  refine ⟨d, hd, ?_⟩
  intro i w j l hl
  let c := packet7InitialRadius (D i)
  let T (L : ℝ) := c/2*L
  let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
  let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters (D i)).sqrtDisc) : ℂ)⁻¹
  let base := nativePositionOrdinaryTrackSeedLabels
  let ord k := (nativePositionTrackLabels base k).2
  obtain ⟨hz₀, hVac₀, u, hOrdRows₀⟩ := hOrd i
  have hSub : ball (0 : ℂ) d ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hz (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) := hz₀ g (hSub hg)
  have hVac (k : ℕ) := (hVac₀ k).mono fun L hL g hg => hL g (hSub hg)
  have hOrdRows : SelectedOrdinaryUniformReceivingRows (D i) d κo ρ e u :=
    fun k => (hOrdRows₀ k).mono fun L hL g hg => hL g (hSub hg)
  have hLog := hVacLog i d κo ρ e (by dsimp [d]; simp) hκo.le hΓv' hSmallV u hOrdRows hz hVac
  have hR (k : ℕ) : 0 < R k := inv_pos.mpr (pow_pos zero_lt_two _)
  have hT (L : ℝ) (hL : 0 < L) : 0 < T L := mul_pos (packet7InitialRadius_half_pos (D i)) hL
  have hSide : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ T L := by
    have h := (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos (D i))).mpr tendsto_id
    exact (eventually_gt_atTop (0 : ℝ)).and (h.eventually_ge_atTop 1)
  let x (birth : Option ℕ) (g : ℂ) (k : ℕ) (L : ℝ) : Alg (irDim c L) :=
    match birth with
    | none => nativeInitialIterate (D i) g w L k
    | some t => if k = t then nativeSourceUnit (D i) g w L t else nativeBirthIterate (D i) g w L k t
  have hNext (birth : Option ℕ) g k L (hk : birth.getD 0 ≤ k) :
      x birth g (k+1) L = nativeReceivingRemainder (D i) g w L k (x birth g k L) := by
    cases birth with
    | none =>
      simp only [x, nativeInitialIterate, sourceRemainderEvolution,
        ite_eq_left (Nat.zero_le k), LinearMap.comp_apply]
    | some t =>
      change t ≤ k at hk
      have hne : k+1 ≠ t := by omega
      simp only [x, if_neg hne]
      by_cases heq : k = t
      · subst k
        simp only [ite_true, nativeBirthIterate, sourceRemainderEvolution_self, LinearMap.id_apply]
      · have hlt : t+1 ≤ k := by omega
        simp only [if_neg heq, nativeBirthIterate, sourceRemainderEvolution, ite_eq_left hlt,
          LinearMap.comp_apply]
  have hSym (birth : Option ℕ) :
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ∀ (hL : 0 < L), 1 ≤ T L → ∀ k,
        parityMap _ (x birth g k L) = x birth g k L ∧
        (∀ z, nativeOrdinaryTranslate c L (T L) z (x birth g k L) = x birth g k L) ∧
        nativeChargeMap c L (x birth g k L) = x birth g k L ∧
        packet7C3QuarterTurnMap (packet7InitialRadius_pos (D i)) hL (x birth g k L) =
          (Complex.I * ((w : ℤ) : ℂ)) • x birth g k L := by
    cases birth with
    | none =>
      refine (hQuarter i).mono fun L hQ g hg hL hTL k => ?_
      have hE := hEven i g ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) w L hL hTL (T L) k
      exact ⟨hE.1, hE.2, nativeChargeMap_initialIterate (D i) g w L k,
        hQ g (ball_subset_ball (by dsimp [d]; simp) hg) w hL hTL k⟩
    | some t =>
      refine Eventually.of_forall fun L g hg hL hTL k => ?_
      by_cases heq : k = t
      · subst k
        simp only [x, ite_true]
        exact ⟨parityMap_nativeSourceUnit (D i) g w L t,
          nativeOrdinaryTranslate_nativeSourceUnit (D i) g w L t (T L),
          nativeChargeMap_sourceUnit (D i) g w L t, quarterTurn_sourceUnit (D i) g w hL t⟩
      · simp only [x, if_neg heq]
        have hE := hBirthEven i g ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) w L hL hTL (T L) t k
        exact ⟨hE.1, hE.2, nativeChargeMap_birthIterate (D i) g w L k t,
          hBirthTurn i g ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) w L hL hTL k t⟩
  let rep (birth : Option ℕ) (k : ℕ) (L : ℝ) (g : ℂ) (m : ℝ≥0∞) :=
    ∃ (J : Fin 2 → Type) (marked : NativePositionWordLabels J)
      (U : ∀ v : J 1, VectorMeasure ((Fin (marked.degree 1 v) ⊕ Fin 1) → ℝ × ℝ) ℂ),
      (∀ v q, (marked.directions 1 v q).length ≤ 2) ∧
      (k = 0 ∨ ∀ v, ¬ NativePositionIrrelevantLabel marked 1 v →
        ∃ γ, U v = VectorMeasure.dirac 0 γ) ∧
      nativeJetFamilyMassAt (marked.degree 1) (T L) κ ρ (R k) (R k) (marked.directions 1) U ≤ m ∧
      ∀ (h : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        haveI : Fact (0 < T L) := ⟨h⟩
        let Q := nativeReceivingLowModeProjection c L k
        (∀ z, read (Q z) = read z) →
        HasSum (fun v => read (nativeSuccessorPairedJetWord c L (T L) a
          (marked.colors 1 v) (marked.directions 1 v) (U v))) (read (Q (x birth g k L)))
  have hSeed (birth : Option ℕ) : ∃ m : ℝ≥0∞, m < ⊤ ∧
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, rep birth (birth.getD 0) L g m := by
    cases birth with
    | none =>
      refine ⟨ENNReal.ofReal (Au*d), ENNReal.ofReal_lt_top, ?_⟩
      filter_upwards [hInitial i, hSide] with L hI hTL g hg
      let : Fact (0 < T L) := ⟨hT L hTL.1⟩
      let : Fact (0 < (1 : ℝ)*T L) := ⟨by simpa using hT L hTL.1⟩
      obtain ⟨U, hRead, hMass⟩ := hI g (ball_subset_ball (by dsimp [d]; simp) hg) w
      let marked := nativeInitialColumnLabels (decide (w = 1))
      refine ⟨_, marked, U, fun _ _ => Nat.zero_le _, Or.inl rfl, ?_, ?_⟩
      · rw [show R ((none : Option ℕ).getD 0) = 1 by simp [R],
          nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (1 : ℝ)*T L)]
        exact (nativeJetFamilyMass_le_of_spatial_le (marked.degree 1)
          (fun _ => ⟨.inr 0⟩) (T L) (min_le_right κo κu) ρ 1 1 (marked.directions 1) U).trans
          (hMass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hAu.le)))
      · intro h read
        dsimp only
        intro hmask
        rw [hmask]
        simpa only [x, nativeInitialIterate, Option.getD_none, sourceRemainderEvolution_self, LinearMap.id_apply]
          using hRead read
    | some t =>
      let χ := decide (w = 1)
      let marked := nativeSeedLabels base.2 χ
      let p : ℝ := (201/200) * (((c/2)^3*(packet7C3Parameters (D i)).sqrtDisc)⁻¹) * (c/2)^2
      refine ⟨ENNReal.ofReal (ρ^2*p), ENNReal.ofReal_lt_top, ?_⟩
      filter_upwards [hSide] with L hTL g hg
      let u := nativeSourceUnitAtomAmplitude (D i) g t
      let U := nativeSeedWords base.2 χ 0 u 1
      let : Unique (nativeSeedIndex (base.1 0) 1) := inferInstanceAs (Unique PUnit)
      let : Fact (0 < T L) := ⟨hT L hTL.1⟩
      let : Fact (0 < R t*T L) := ⟨mul_pos (hR t) (hT L hTL.1)⟩
      refine ⟨_, marked, U, fun _ _ => Nat.zero_le _, Or.inr (fun _ _ => ⟨u, rfl⟩), ?_, ?_⟩
      · simp only [Option.getD_some]
        rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R t*T L)]
        unfold nativeJetFamilyMass
        rw [tsum_eq_single default (fun v hv => (hv (Subsingleton.elim v default)).elim)]
        change nativeJetMass (T L) κ ρ (R t) (R t) (fun _ : Fin 2 => [])
          (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) u) ≤ _
        rw [nativeJetMass_markedPairAtom _ _ _ _ _ (hR t), ← ofReal_norm,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        gcongr
        have hp : 0 < c / 2 := packet7InitialRadius_half_pos (D i)
        have hDisc := (packet7C3Parameters (D i)).sqrtDisc_pos
        have hDiv : ‖nativeDivisor (D i) g t‖ ≤ 201/200 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one]
          change 1 + ‖nativeStepRatio (D i) g t‖ ≤ 201/200
          linarith only [hz g hg t]
        simp only [p, u, nativeSourceUnitAtomAmplitude, norm_mul, norm_pow, norm_inv, Complex.norm_real]
        rw [Real.norm_of_nonneg (packet7InitialRadius_half_pos (D i)).le,
          Real.norm_of_nonneg hDisc.le]
        have hNorm : ‖(c/2 : ℂ)‖ = c/2 := by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
        rw [hNorm]
        gcongr
      · intro h read
        dsimp only
        intro hmask
        rw [hmask]
        have hUnit := nativeSourceUnitAtomWord_eq (D i) g w hTL.1 t
        change HasSum _ (read (x (some t) g t L))
        rw [show x (some t) g t L = nativeSourceUnit (D i) g w L t by simp only [x, ite_true]]
        rw [← hUnit]
        exact hasSum_unique _
  have hReadStep (birth : Option ℕ) k (hk : birth.getD 0 ≤ k) (m : ℝ≥0∞) (hm : m < ⊤) :
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, rep birth k L g m →
        rep birth (k+1) L g (C*m) ∧
        ‖nativeOutgoingProbe (D i) g w L (k+1) (nativeReceivingTransfer (D i) g L k (x birth g k L))‖ₑ
          ≤ B*m := by
    as_aux_lemma =>
    filter_upwards [hSym birth, hOrdRows k, hLog k, hSide,
      eventually_nativeColumn_cornerGuards (D i) k (by norm_num : (0 : ℝ) < 1/1000)] with
      L hSymL hOrdL hLogL hSideL hChart g hg hRep
    obtain ⟨J, marked, U₁, hDirs₁, hAtom, hM₁, hRows₁⟩ := hRep
    obtain ⟨hUV, hVacL, hLogL'⟩ := hLogL g hg
    have hL := hSideL.1
    let : Fact (0 < T L) := ⟨hT L hL⟩
    let : Fact (0 < R k*T L) := ⟨mul_pos (hR k) (hT L hL)⟩
    let : Fact (0 < (R k/2)*T L) := ⟨mul_pos (half_pos (hR k)) (hT L hL)⟩
    let U₀ := nativePositionTorusTrack base (D i) g 0 (u g) k L 0
    let labels := nativeColumnLabels (ord k) marked
    let U := nativeColumnWords (ord k) marked U₀ U₁
    have hDirs₀ := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) k 0
    have hDirs (m : Fin 2) : ∀ l q, (labels.directions m l q).length ≤ 2 := by
      fin_cases m
      · exact hDirs₀
      · exact hDirs₁
    have hM₀ := (hOrdL g hg).1
    rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R k*T L)] at hM₀ hM₁
    have hOrdMass : nativeJetFamilyMass (labels.degree 0) (T L) κ ρ (R k) (R k)
        (labels.directions 0) (U 0) ≤ ENNReal.ofReal e := by
      refine (nativeJetFamilyMass_le_of_spatial_le (labels.degree 0)
        (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩) (T L) (min_le_left κo κu)
        ρ (R k) (R k) (labels.directions 0) (U 0)).trans ?_
      exact hM₀
    let Q := nativeReceivingLowModeProjection c L k
    have hCoords (m : Fin 2) v : HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord
          c L (T L) a (labels.colors m l) (labels.directions m l) (U m l))))
        ((basis _).coord v (Q (if m = 0 then nativePositionTorusTrackTarget (D i) g 1 0 k L 0
          else x birth g k L))) := by
      fin_cases m
      · exact hasSum_maskedCoord_of_maskedReads c L k _ _ ((hOrdL g hg).2 (hT L hL)) v
      · exact hasSum_maskedCoord_of_maskedReads c L k _ _ (hRows₁ (hT L hL)) v
    have hx := hSymL g hg hL hSideL.2 k
    have hy := hSymL g hg hL hSideL.2 (k+1)
    rw [hNext birth g k L hk] at hy
    obtain ⟨hRows, hMass, hProbe, _, _, _⟩ := @hStep i g w k
      ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) (hz g hg k) (hz g hg (k+1))
      L hL inferInstance inferInstance inferInstance hSideL.2 hChart.2.1 hChart.2.2.1 hChart.2.2.2
      _ labels U (x birth g k L) hDirs hAtom hOrdMass (hM₁.trans_lt hm) hx.1 hx.2.1
      hUV hVacL hLogL' hCoords hy.2.2.1 hy.2.2.2
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionColumnRowsT labels (D i) g w k L U (x birth g k L)
    have hRNext : R (k+1) = R k / 2 := by
      simp only [R, pow_succ, mul_inv_rev]
      ring
    refine ⟨⟨_, new, rows 1, ?_, Or.inr ?_, ?_, ?_⟩, hProbe.trans (mul_le_mul' le_rfl hM₁)⟩
    · exact nativePositionShellWordLabels_directions_length_le_two labels nativePositionLocalWordLabels
        hDirs nativePositionLocalWordLabels_directions_length_le_two 1
    · exact nativePositionColumnRowsT_dirac_of_relevant labels (D i) g w k L U (x birth g k L)
    · rw [hRNext, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R k/2)*T L)]
      exact hMass.trans (mul_le_mul' le_rfl hM₁)
    · intro h read
      dsimp only
      intro hmask
      rw [hNext birth g k L hk]
      exact hRows read hmask
  have hRead (birth : Option ℕ) (k : ℕ) (hk : birth.getD 0 ≤ k) :
      ∃ b : ℝ≥0∞, b < ⊤ ∧ ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
        ‖nativeOutgoingProbe (D i) g w L (k+1) (nativeReceivingTransfer (D i) g L k (x birth g k L))‖ₑ ≤ b := by
    have hRep (n : ℕ) (hn : birth.getD 0 ≤ n) : ∃ m : ℝ≥0∞, m < ⊤ ∧
        ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, rep birth n L g m := by
      induction n, hn using Nat.le_induction with
      | base => exact hSeed birth
      | succ n hn ih =>
        obtain ⟨m, hm, hM⟩ := ih
        refine ⟨C*m, ENNReal.mul_lt_top hC hm, ?_⟩
        filter_upwards [hM, hReadStep birth n hn m hm] with L hL hS g hg
        exact (hS g hg (hL g hg)).1
    obtain ⟨m, hm, hM⟩ := hRep k hk
    refine ⟨B*m, ENNReal.mul_lt_top hB hm, ?_⟩
    filter_upwards [hM, hReadStep birth k hk m hm] with L hL hS g hg
    exact (hS g hg (hL g hg)).2
  obtain ⟨aB, haB, hAB⟩ := hRead (some (j-l)) j (Nat.sub_le _ _)
  obtain ⟨aU, haU, hAU⟩ := hRead none j (Nat.zero_le _)
  refine ⟨aB.toReal + (201/200) + aU.toReal, by positivity, ?_⟩
  filter_upwards [hAB, hAU] with L hBL hUL g hg
  have hb := hBL g hg
  have hu := hUL g hg
  have hb' : ‖nativeOutgoingProbe (D i) g w L (j+1)
      (nativeReceivingTransfer (D i) g L j (x (some (j-l)) g j L))‖ ≤ aB.toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal haB.ne]
    exact hb
  have hu' : ‖nativeInitialColumn (D i) g w L j‖ ≤ aU.toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal haU.ne]
    exact hu
  have hBirth : ‖nativeBirthColumn (D i) g w L j (j-l)‖ ≤ aB.toReal + 201/200 := by
    by_cases h : j-l = j
    · have hbᵤ : ‖nativeOutgoingProbe (D i) g w L (j+1)
          (nativeReceivingTransfer (D i) g L j (nativeSourceUnit (D i) g w L j))‖ ≤ aB.toReal := by
        simpa only [h, x, ite_true] using hb'
      rw [h, nativeBirthColumn, if_pos rfl]
      exact (norm_sub_le _ _).trans (add_le_add hbᵤ
        (nativeDivisor_inv_norm_le_of_smallStepRatio (D i) g (j+1) (hz g hg (j+1))))
    · rw [nativeBirthColumn, if_neg h]
      exact (by simpa only [x, if_neg (Ne.symm h), nativeBirthIterate] using hb' :
        ‖_‖ ≤ aB.toReal).trans (le_add_of_nonneg_right (by norm_num))
  have hInitial' : ‖if l = j then nativeInitialColumn (D i) g w L j else 0‖ ≤ aU.toReal := by
    split <;> first | exact hu' | simpa using ENNReal.toReal_nonneg (a := aU)
  exact (norm_add_le _ _).trans (add_le_add hBirth hInitial')

end TiltedIsing.Impl.Reference.Packet7R1
