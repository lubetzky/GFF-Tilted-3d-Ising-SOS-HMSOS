-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedVolumeLagHolomorphy
import TiltedIsing.Impl.Reference.SelectedSharpReceivingRows
import TiltedIsing.Impl.Reference.NativeUVCalibratedDegreeReserve
import TiltedIsing.Impl.Reference.NativeColumnPropagation
import TiltedIsing.Impl.Reference.NativeColumnPrice
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.NativeMarkedReceivingRep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.SelectedColumnSeeds
import TiltedIsing.Impl.Reference.NativeColumnUniformReadout
import TiltedIsing.Impl.Reference.NativeColumnEvolution
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.PositionShellStepReads
import Mathlib.Tactic

/-! # Initial forcing on the selected native receiving run -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Price the calibrated initial remainder separately on a common
coupling disc for the member, with the source-path decay at each fixed receiving depth. -/
theorem selectedNativeInitialColumn_path_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ i (w : ℤˣ) g, g ∈ ball (0 : ℂ) d →
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
        ‖nativeInitialColumn (D i) g w L j‖ ≤ A * ‖g‖ * decay (3/4)^j := by
  obtain ⟨S, hS, hOrdinary⟩ :=
    selectedNativeSharpReceivingRows_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs D
  obtain ⟨θs, Γs, κs, δ, hθs, hΓs, hκs, hδ, hShell⟩ :=
    selectedNativeMarkedReceivingRep_step_of_finiteMass P
  obtain ⟨θv, Γv, dv, hθv, hΓv, hdv, hVacLog⟩ :=
    selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  obtain ⟨κu, hκu, hInitialDegree⟩ := selectedNativeUVCalibratedColumnSeed_with_degreeReserve P
  let θ := max θs θv
  let Γ := max Γs Γv
  let cap := min κs κu
  have hθ : 0 < θ := hθs.trans_le (le_max_left ..)
  have hΓ : 1 ≤ Γ := le_trans hΓs (le_max_left ..)
  obtain ⟨r, κ, ρ, e, O, hr, hκ, hκcap, hρ, hρΓ, he, hθe, _hO, hUnary, hConnected, hOrd⟩ :=
    hOrdinary P hs θ Γ cap hθ hΓ (lt_min hκs hκu)
  have hρ₁ : 1 ≤ ρ := by
    have hh : 1 ≤ Real.sqrt Γ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hΓ
    linarith only [hh, hρΓ]
  obtain ⟨du, Au, hdu, hAu, hInitial⟩ := hInitialDegree ρ hρ₁
  obtain ⟨dq, hdq, hQuarter⟩ := selectedInitialIterate_quarterTurn_uniform P
  obtain ⟨de, hde, hEven⟩ := selectedInitialIterate_even_translate P
  have hWeight (G : ℝ) (hG : G ≤ Γ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
  have hSmall (t : ℝ) (ht : t ≤ θ) := (mul_le_mul_of_nonneg_right ht he.le).trans hθe
  have hTs : θs ≤ θ := le_max_left ..
  have hTv : θv ≤ θ := le_max_right ..
  have hGs : Γs ≤ Γ := le_max_left ..
  have hGv : Γv ≤ Γ := le_max_right ..
  have hκs' : κ ≤ κs := hκcap.trans (min_le_left ..)
  have hκu' : κ ≤ κu := hκcap.trans (min_le_right ..)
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
  let gain := decay (3/4)
  let A := max (B.toReal*Au) (B.toReal*(C.toReal*Au)/gain)
  let d := min r (min δ (min dv (min du (min dq de))))
  have hd : 0 < d := lt_min hr (lt_min hδ (lt_min hdv (lt_min hdu (lt_min hdq hde))))
  refine ⟨d, A+1, hd, by dsimp [A, gain]; positivity, ?_⟩
  intro i w g hg j
  by_cases hg₀ : g = 0
  · subst g
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem (D i)] with L hL hn
    simp [nativeInitialColumn_zero_coupling (D i) w hL hn]
  let c := packet7InitialRadius (D i)
  let T (L : ℝ) := c/2*L
  let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
  let base := nativePositionOrdinaryTrackSeedLabels
  let ord k := (nativePositionTrackLabels base k).2
  obtain ⟨hz₀, hVac₀, u, hOrdRows₀, _hLinear⟩ := hOrd i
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
  let x (k : ℕ) (L : ℝ) : Alg (irDim c L) := nativeInitialIterate (D i) g w L k
  have hNext (k : ℕ) (L : ℝ) :
      x (k+1) L = nativeReceivingRemainder (D i) g w L k (x k L) := by
    simp only [x, nativeInitialIterate, sourceRemainderEvolution,
      ite_eq_left (Nat.zero_le k), LinearMap.comp_apply]
  have hSym :
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L), 1 ≤ T L → ∀ k,
        parityMap _ (x k L) = x k L ∧
        (∀ z, nativeOrdinaryTranslate c L (T L) z (x k L) = x k L) ∧
        nativeChargeMap c L (x k L) = x k L ∧
        packet7C3QuarterTurnMap (packet7InitialRadius_pos (D i)) hL (x k L) =
          (Complex.I * ((w : ℤ) : ℂ)) • x k L := by
    filter_upwards [hQuarter i] with L hQ hL hTL k
    have hE := hEven i g ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) w L hL hTL (T L) k
    exact ⟨hE.1, hE.2, nativeChargeMap_initialIterate (D i) g w L k,
      hQ g (ball_subset_ball (by dsimp [d]; simp) hg) w hL hTL k⟩
  let rep (L : ℝ) (k : ℕ) (z : Alg (irDim c L)) (m : ℝ≥0∞) :=
    z = x k L ∧ NativeMarkedReceivingRep (D i) κ ρ k L z m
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
    refine ⟨?_, _, marked, U, fun _ _ => Nat.zero_le _, Or.inl rfl,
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
  have hReadStep (k : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ z m, rep L k z m →
      rep L (k+1) (nativeReceivingRemainder (D i) g w L k z)
        ((if k = 0 then C else ENNReal.ofReal gain)*m) ∧
      ‖nativeOutgoingProbe (D i) g w L (k+1) (nativeReceivingTransfer (D i) g L k z)‖ₑ ≤ B*m := by
    as_aux_lemma =>
      filter_upwards [hSym, hPull k] with L hSymL hData z m hRep
      obtain ⟨⟨hOrdL, hLogL⟩, hSideL, hChart⟩ := hData
      obtain ⟨rfl, hRep⟩ := hRep
      obtain ⟨hUV, hVacL, hLogL'⟩ := hLogL g hg
      have hL := hSideL.1
      let : Fact (0 < T L) := ⟨hT L hL⟩
      let : Fact (0 < R k*T L) := ⟨mul_pos (hR k) (hT L hL)⟩
      let : Fact (0 < (R k/2)*T L) := ⟨mul_pos (half_pos (hR k)) (hT L hL)⟩
      let U₀ := nativePositionTorusTrack base (D i) g 0 (u g) k L 0
      have hDirs₀ := nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) k 0
      have hM₀ := (hOrdL g hg).1
      rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R k*T L)] at hM₀
      have hx := hSymL hL hSideL.2 k
      have hy := hSymL hL hSideL.2 (k+1)
      rw [hNext k L] at hy
      obtain ⟨hRows, hProbe⟩ := @hStep i g w k
        ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)) (hz k) (hz (k+1))
        L hL inferInstance inferInstance inferInstance hSideL.2 hChart.2.1 hChart.2.2.1 hChart.2.2.2
        _ (ord k) U₀ hDirs₀ hM₀ hUV hVacL hLogL' ((hOrdL g hg).2 (hT L hL))
        (x k L) m hRep hx.1 hx.2.1 hy.2.2.1 hy.2.2.2
      exact ⟨⟨(hNext k L).symm, hRows⟩, hProbe⟩
  have hFirst := (hReadStep 0).mono fun L hL z m hr => by
    simpa only [ite_true] using (hL z m hr).1
  have hLater (k : ℕ) (hk : 1 ≤ k) := (hReadStep k).mono fun L hL z m hr => by
    simpa only [ite_eq_right (Nat.ne_of_gt hk)] using (hL z m hr).1
  have hRead := (hReadStep j).mono fun L hL z m hr => (hL z m hr).2
  have hBound := nativeInitialColumn_eventually_enorm_le_of_rowStep (D i) g w j rep
    (ENNReal.ofReal gain) C B (ENNReal.ofReal (Au * ‖g‖)) hSeed
    hFirst hLater hRead
  have hGain : 0 < gain := decay_pos _
  have hAuG : 0 ≤ Au * ‖g‖ := mul_nonneg hAu.le (norm_nonneg _)
  filter_upwards [hBound] with L hL
  calc
    _ ≤ A * ‖g‖ * gain ^ j := by
      dsimp only [A]
      cases j with
      | zero =>
        simp only [ite_true, pow_zero, mul_one] at hL ⊢
        rw [← ENNReal.ofReal_toReal hB.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hAuG)] at hL
        rw [← mul_assoc] at hL
        exact hL.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hL
        rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_toReal hB.ne,
          ← ENNReal.ofReal_pow hGain.le, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (pow_nonneg hGain.le _),
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at hL
        calc
          _ ≤ B.toReal * (gain^k * (C.toReal * (Au * ‖g‖))) := hL
          _ = (B.toReal*(C.toReal*Au)/gain) * ‖g‖ * gain^(k+1) := by
            rw [pow_succ]
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) (pow_nonneg hGain.le _)
    _ ≤ (A+1) * ‖g‖ * gain ^ j := by gcongr; linarith

end TiltedIsing.Impl.Reference.Packet7R1
