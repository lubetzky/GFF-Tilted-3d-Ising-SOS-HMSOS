-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedVolumeLagHolomorphy
import TiltedIsing.Impl.Reference.SelectedSharpReceivingRows
import TiltedIsing.Impl.Reference.NativeUVCalibratedDegreeReserve
import TiltedIsing.Impl.Reference.NativeColumnPropagation
import TiltedIsing.Impl.Reference.NativeBirthPreparedRows
import TiltedIsing.Impl.Reference.NativeColumnPrice
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.NativeMarkedReceivingRep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.SelectedColumnSeeds
import TiltedIsing.Impl.Reference.NativeBirthTransport
import TiltedIsing.Impl.Reference.NativeColumnUniformReadout
import TiltedIsing.Impl.Reference.NativeColumnEvolution
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.PositionShellStepReads
import Mathlib.Tactic

/-! # Source-path bounds on the selected native receiving run -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite-volume signed lag pays the source-path decay on one
coupling disc, with constants uniform over the selected charts. -/
theorem selectedNativeFiniteLag_path_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d →
      ∀ (j l : ℕ), l ≤ j → ∀ᶠ L : ℝ in atTop,
        ‖nativeBirthColumn (D i) g w L j (j-l) +
          if l = j then nativeInitialColumn (D i) g w L j else 0‖
          ≤ A * ‖g‖ * decay (3/4)^l := by
  obtain ⟨S, hS, hOrdinary⟩ :=
    selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs D
  obtain ⟨θs, Γs, κs, δ, hθs, hΓs, hκs, hδ, hShell⟩ :=
    selectedNativeMarkedReceivingRep_step_of_finiteMass P
  obtain ⟨θv, Γv, dv, hθv, hΓv, hdv, hVacLog⟩ :=
    selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  obtain ⟨θb, Γb, κb, dBorn, hθb, hΓb, hκb, hdBorn, hBirth⟩ :=
    selectedNativeUnitBirth_preparedRows_of_finiteMass P
  obtain ⟨κu, hκu, hInitialDegree⟩ := selectedNativeUVCalibratedColumnSeed_with_degreeReserve P
  let θ := max θs (max θv θb)
  let Γ := max Γs (max Γv Γb)
  let cap := min κs (min κb κu)
  have hθ : 0 < θ := hθs.trans_le (le_max_left ..)
  have hΓ : 1 ≤ Γ := le_trans hΓs (le_max_left ..)
  obtain ⟨r, κ, ρ, e, O, hr, hκ, hκcap, hρ, hρΓ, he, hθe, hO, hUnary, hConnected, hOrd⟩ :=
    hOrdinary P hs θ Γ cap hθ hΓ (lt_min hκs (lt_min hκb hκu))
  have hρ₁ : 1 ≤ ρ := by
    have hh : 1 ≤ Real.sqrt Γ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hΓ
    linarith only [hh, hρΓ]
  obtain ⟨du, Au, hdu, hAu, hInitial⟩ := hInitialDegree ρ hρ₁
  obtain ⟨dq, hdq, hQuarter⟩ := selectedInitialIterate_quarterTurn_uniform P
  obtain ⟨de, hde, hEven⟩ := selectedInitialIterate_even_translate P
  obtain ⟨db, hdb, hBirthEven⟩ := selectedBirthIterate_even_translate P
  obtain ⟨dt, hdt, hBirthTurn⟩ := selectedBirthIterate_quarterTurn P
  have hWeight (G : ℝ) (hG : G ≤ Γ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
  have hSmall (t : ℝ) (ht : t ≤ θ) := (mul_le_mul_of_nonneg_right ht he.le).trans hθe
  have hTs : θs ≤ θ := le_max_left ..
  have hTv : θv ≤ θ := (le_max_left ..).trans (le_max_right ..)
  have hTb : θb ≤ θ := (le_max_right ..).trans (le_max_right ..)
  have hGs : Γs ≤ Γ := le_max_left ..
  have hGv : Γv ≤ Γ := (le_max_left ..).trans (le_max_right ..)
  have hGb : Γb ≤ Γ := (le_max_right ..).trans (le_max_right ..)
  have hκs' : κ ≤ κs := hκcap.trans (min_le_left ..)
  have hκb' : κ ≤ κb := hκcap.trans ((min_le_right ..).trans (min_le_left ..))
  have hκu' : κ ≤ κu := hκcap.trans ((min_le_right ..).trans (min_le_right ..))
  have hCost : 0 ≤ nativePositionTorusTrimCost κ := by
    unfold nativePositionTorusTrimCost
    positivity
  have hUnary' : 512*Γs / (((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hGs (by norm_num)) (sq_nonneg _)) hCost).trans hUnary
  have hConn' : 64*nativePositionTorusTrimCost κ*θs*e ≤ 3/100 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTs
      (mul_nonneg (by norm_num) hCost)) he.le).trans hConnected
  obtain ⟨C, B, hC, hB, hStep⟩ :=
    hShell κ ρ e hκ hκs' hρ (hWeight Γs hGs) he.le (hSmall θs hTs) hUnary' hConn'
  obtain ⟨M, hM, hBirthStep⟩ := hBirth κ ρ e hκ hκb' hρ (hWeight Γb hGb) he.le (hSmall θb hTb)
  let A := M*O
  let gain := decay (3/4)
  let Av := max A (B.toReal*A/gain) +
    max (B.toReal*Au) (B.toReal*(C.toReal*Au)/gain)
  have hgain : 0 < gain := decay_pos _
  have hA : 0 ≤ A := mul_nonneg hM hO.le
  have hAv : 0 ≤ Av := by dsimp [Av]; positivity
  let d := min r (min δ (min dBorn (min dv (min du (min dq (min de (min db dt)))))))
  have hd : 0 < d := lt_min hr (lt_min hδ (lt_min hdBorn (lt_min hdv
    (lt_min hdu (lt_min hdq (lt_min hde (lt_min hdb hdt)))))))
  refine ⟨d, Av+1, hd, by positivity, ?_⟩
  intro i w g hg
  by_cases hg₀ : g = 0
  · subst g
    intro j l hl
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem (D i)] with L hL hn
    rw [nativeBirthColumn_zero_coupling (D i) w hL hn,
      nativeInitialColumn_zero_coupling (D i) w hL hn]
    simp
  let c := packet7InitialRadius (D i)
  let T (L : ℝ) := c/2*L
  let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
  let a : ℂ := (Real.sqrt ((c/2)^3*(packet7C3Parameters (D i)).sqrtDisc) : ℂ)⁻¹
  let base := nativePositionOrdinaryTrackSeedLabels
  let ord k := (nativePositionTrackLabels base k).2
  obtain ⟨hz₀, hVac₀, u, hOrdRows₀, hLinear⟩ := hOrd i
  have hSub : ball (0 : ℂ) d ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hz := hz₀ g (hSub hg)
  have hVac (k : ℕ) := (hVac₀ k).mono fun L hL g hg => hL g (hSub hg)
  have hOrdRows : SelectedOrdinaryUniformReceivingRows (D i) d κ ρ e u :=
    fun k => (hOrdRows₀ k).mono fun L hL g hg => hL g (hSub hg)
  have hLog := hVacLog i d κ ρ e (by dsimp [d]; simp) hκ.le (hWeight Γv hGv) (hSmall θv hTv) u hOrdRows
    (fun z hz => hz₀ z (hSub hz)) hVac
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
  have hSym :
      ∀ᶠ L : ℝ in atTop, ∀ (birth : Option ℕ), ∀ (hL : 0 < L), 1 ≤ T L → ∀ k,
        parityMap _ (x birth g k L) = x birth g k L ∧
        (∀ z, nativeOrdinaryTranslate c L (T L) z (x birth g k L) = x birth g k L) ∧
        nativeChargeMap c L (x birth g k L) = x birth g k L ∧
        packet7C3QuarterTurnMap (packet7InitialRadius_pos (D i)) hL (x birth g k L) =
          (Complex.I * ((w : ℤ) : ℂ)) • x birth g k L := by
    filter_upwards [hQuarter i] with L hQ birth hL hTL k
    cases birth with
    | none =>
      have hE := hEven i g ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) w L hL hTL (T L) k
      exact ⟨hE.1, hE.2, nativeChargeMap_initialIterate (D i) g w L k,
        hQ g (ball_subset_ball (by dsimp [d]; simp) hg) w hL hTL k⟩
    | some t =>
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
  let rep (L : ℝ) (k : ℕ) (z : Alg (irDim c L)) (m : ℝ≥0∞) :=
    ∃ birth : Option ℕ, birth.getD 0 ≤ k ∧ z = x birth g k L ∧
      NativeMarkedReceivingRep (D i) κ ρ k L z m
  have hSeed : ∀ᶠ L : ℝ in atTop, rep L 0 (nativeInitialInput (D i) g w L) (ENNReal.ofReal (Au*‖g‖)) := by
    filter_upwards [hInitial i, hSide] with L hI hTL
    let : Fact (0 < T L) := ⟨hT L hTL.1⟩
    let : Fact (0 < (1 : ℝ)*T L) := ⟨by simpa using hT L hTL.1⟩
    obtain ⟨μ, γ, hRead, hMass⟩ := hI g (ball_subset_ball (by dsimp [d]; simp) hg) w
    let marked := nativeInitialColumnLabels (decide (w = 1))
    let U := nativeInitialColumnWords (decide (w = 1)) μ γ
    have hV : nativeJetFamilyMass (marked.degree 1) (T L) κu ρ 1 1 (marked.directions 1) U
        ≤ ENNReal.ofReal (Au*‖g‖) := by
      let mass (l : NativeUVMarkedIndex ⊕ Unit) :=
        nativeJetMass (T L) κu ρ 1 1 (marked.directions 1 l) (U l)
      change (∑' l, mass l) ≤ _
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
        tsum_eq_single () (fun v hv => (hv (Subsingleton.elim v ())).elim)]
      exact hMass
    have hV' : nativeJetFamilyMassAt (marked.degree 1) (T L) κ ρ (R 0) (R 0) (marked.directions 1) U
        ≤ ENNReal.ofReal (Au*‖g‖) := by
      simp only [nativeJetFamilyMassAt, R, pow_zero, inv_one,
        dite_eq_left (Fact.out : 0 < (1 : ℝ)*T L)]
      exact (nativeJetFamilyMass_le_of_spatial_le (marked.degree 1) (fun _ => ⟨.inr 0⟩)
        (T L) hκu' ρ 1 1 (marked.directions 1) U).trans hV
    refine ⟨none, Nat.zero_le _, ?_, _, marked, U, fun _ _ => Nat.zero_le _, Or.inl rfl,
      hV'.trans_lt ENNReal.ofReal_lt_top, hV', ?_⟩
    · simp only [x, nativeInitialIterate, sourceRemainderEvolution_self, LinearMap.id_apply]
    · intro h read
      dsimp only
      intro hmask
      rw [hmask]
      refine (hRead read).congr_fun ?_
      intro l
      cases l <;> rfl
  have hPull (k : ℕ) := ((hOrdRows k).and (hLog k)).and
    (hSide.and (eventually_nativeColumn_cornerGuards (D i) k (by norm_num : (0 : ℝ) < 1/1000)))
  have hBorn (k : ℕ) : ∀ᶠ L : ℝ in atTop,
      rep L (k+1) (nativeReceivingRemainder (D i) g w L k (nativeSourceUnit (D i) g w L k))
        (ENNReal.ofReal (A*‖g‖)) ∧ ‖nativeBirthColumn (D i) g w L k k‖ ≤ A*‖g‖ := by
    as_aux_lemma =>
      filter_upwards [hPull k, hLinear g (hSub hg) hg₀ k] with L hData hLinearL
      obtain ⟨⟨hOrdL, hLogL⟩, hSideL, hChart⟩ := hData
      obtain ⟨hUV, hVacL, hLogL'⟩ := hLogL g hg
      have hL := hSideL.1
      let : Fact (0 < T L) := ⟨hT L hL⟩
      let : Fact (0 < R k*T L) := ⟨mul_pos (hR k) (hT L hL)⟩
      let : Fact (0 < (R k/2)*T L) := ⟨mul_pos (half_pos (hR k)) (hT L hL)⟩
      let U₀ := nativePositionTorusTrack base (D i) g 0 (u g) k L 0
      let labels := nativeSeedLabels (ord k) (decide (w = 1))
      let U := nativeSeedWords (ord k) (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude (D i) g k)
      let unit := nativeSourceUnit (D i) g w L k
      have hDirs₀ := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) k 0
      have hDirs := nativeSeedLabels_directions_length_le (ord k) (decide (w = 1)) hDirs₀
      have hM₀ := (hOrdL g hg).1
      rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R k*T L)] at hM₀
      change nativeJetFamilyMassAt ((ord k).degree 0) (T L) κ ρ (R k) (R k)
        ((ord k).directions 0) U₀ ≤ ENNReal.ofReal (O*‖g‖) at hLinearL
      rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R k*T L)] at hLinearL
      obtain ⟨hRows, hMass, hDiagonal⟩ := @hBirthStep i g w k
        ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) (hz k) (hz (k+1)) L hL
        inferInstance inferInstance inferInstance hSideL.2 hChart.2.1 hChart.2.2.1 hChart.2.2.2
        _ (ord k) U₀ hDirs₀ hM₀ hUV hVacL hLogL' ((hOrdL g hg).2 (hT L hL))
      have hUnitEq : x (some k) g k L = unit := by simp only [x, ite_true, unit]
      have hScale : ENNReal.ofReal M * nativeJetFamilyMass ((ord k).degree 0) (T L)
          κ ρ (R k) (R k) ((ord k).directions 0) U₀ ≤ ENNReal.ofReal (A*‖g‖) := by
        refine (mul_le_mul' le_rfl hLinearL).trans_eq ?_
        rw [← ENNReal.ofReal_mul hM]
        exact congrArg ENNReal.ofReal (mul_assoc M O ‖g‖).symm
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionColumnRowsT labels (D i) g w k L U unit
      have hRNext : R (k+1) = R k / 2 := by simp only [R, pow_succ, mul_inv_rev]; ring
      have hMass' : nativeJetFamilyMassAt (new.degree 1) (T L) κ ρ (R (k+1)) (R (k+1))
          (new.directions 1) (rows 1) ≤ ENNReal.ofReal (A*‖g‖) := by
        rw [hRNext, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R k/2)*T L)]
        exact hMass.trans hScale
      refine ⟨⟨some k, Nat.le_succ _, ?_, _, new, rows 1,
        nativePositionShellWordLabels_directions_length_le_two labels nativePositionLocalWordLabels
          hDirs nativePositionLocalWordLabels_directions_length_le_two 1,
        Or.inr (nativePositionColumnRowsT_dirac_of_relevant labels (D i) g w k L U unit),
        hMass'.trans_lt ENNReal.ofReal_lt_top, hMass', ?_⟩, ?_⟩
      · rw [hNext (some k) g k L (Nat.le_refl k), hUnitEq]
      · intro h read Q hmask
        exact hRows read hmask
      · rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (norm_nonneg _)), ofReal_norm]
        exact hDiagonal.trans hScale
  have hReadStep (k : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ z m, rep L k z m →
      rep L (k+1) (nativeReceivingRemainder (D i) g w L k z)
        ((if k = 0 then C else ENNReal.ofReal gain)*m) ∧
      ‖nativeOutgoingProbe (D i) g w L (k+1) (nativeReceivingTransfer (D i) g L k z)‖ₑ ≤ B*m := by
    as_aux_lemma =>
      filter_upwards [hSym, hPull k] with L hSymL hData z m hRep
      obtain ⟨⟨hOrdL, hLogL⟩, hSideL, hChart⟩ := hData
      obtain ⟨birth, hk, rfl, hRep⟩ := hRep
      obtain ⟨hUV, hVacL, hLogL'⟩ := hLogL g hg
      have hL := hSideL.1
      let : Fact (0 < T L) := ⟨hT L hL⟩
      let : Fact (0 < R k*T L) := ⟨mul_pos (hR k) (hT L hL)⟩
      let : Fact (0 < (R k/2)*T L) := ⟨mul_pos (half_pos (hR k)) (hT L hL)⟩
      let U₀ := nativePositionTorusTrack base (D i) g 0 (u g) k L 0
      have hDirs₀ := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) k 0
      have hM₀ := (hOrdL g hg).1
      rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R k*T L)] at hM₀
      have hx := hSymL birth hL hSideL.2 k
      have hy := hSymL birth hL hSideL.2 (k+1)
      rw [hNext birth g k L hk] at hy
      obtain ⟨hRows, hProbe⟩ := @hStep i g w k
        ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) (hz k) (hz (k+1))
        L hL inferInstance inferInstance inferInstance hSideL.2 hChart.2.1 hChart.2.2.1 hChart.2.2.2
        _ (ord k) U₀ hDirs₀ hM₀ hUV hVacL hLogL' ((hOrdL g hg).2 (hT L hL))
        (x birth g k L) m hRep hx.1 hx.2.1 hy.2.2.1 hy.2.2.2
      exact ⟨⟨birth, hk.trans (Nat.le_succ _), (hNext birth g k L hk).symm, hRows⟩, hProbe⟩
  intro j l hl
  have hFirst := (hReadStep 0).mono fun L hL z m hr => by
    simpa only [ite_true, ENNReal.ofReal_toReal hC.ne] using (hL z m hr).1
  have hLater (k : ℕ) (hk : 1 ≤ k) := (hReadStep k).mono fun L hL z m hr => by
    simpa only [ite_eq_right (Nat.ne_of_gt hk)] using (hL z m hr).1
  have hRead (k : ℕ) := (hReadStep k).mono fun L hL z m hr => by
    simpa only [ENNReal.ofReal_toReal hB.ne] using (hL z m hr).2
  have hPath := nativeColumns_eventually_norm_le_of_rowSteps (D i) g w rep A B.toReal Au C.toReal
    hA ENNReal.toReal_nonneg hAu.le ENNReal.toReal_nonneg
    (fun t => (hBorn t).mono fun _ ht => ht.1) hSeed
    (by simpa only [ENNReal.ofReal_toReal hC.ne] using hFirst) hLater
    (fun k => by simpa only [ENNReal.ofReal_toReal hB.ne] using hRead k)
    (fun k => (hBorn k).mono fun _ hk => hk.2) j (j-l) (Nat.sub_le ..)
  filter_upwards [hPath] with L hL
  have hL' : ‖nativeBirthColumn (D i) g w L j (j-l) +
      if l = j then nativeInitialColumn (D i) g w L j else 0‖ ≤ Av * ‖g‖ * gain^l := by
    by_cases hlj : l = j
    · subst l
      simpa only [Nat.sub_self, Nat.sub_zero, ite_true] using hL
    · have hpos : j-l ≠ 0 := by omega
      simpa only [ite_eq_right hlj, ite_eq_right hpos, show j-(j-l) = l by omega] using hL
  exact hL'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    (pow_nonneg hgain.le _))

end TiltedIsing.Impl.Reference.Packet7R1
