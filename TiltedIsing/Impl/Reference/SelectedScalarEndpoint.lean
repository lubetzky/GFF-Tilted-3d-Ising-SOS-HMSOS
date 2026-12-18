-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneScalarEndpoint
public import TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.PositionPlaneMarkedFinite
import TiltedIsing.Impl.Reference.PlaneSelectedPureKinetic
import TiltedIsing.Impl.Reference.PositionPlaneCarrySeries
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The scalar endpoint estimate on a compared native receiving prefix -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- With the receiving comparison on the prepared plane track, the native
kinetic limit and the canonical pure symbol give the two signed readouts
in the three-quarter rate endpoint estimate. -/
theorem selectedPositionTorusRun_scalarEndpoint_le_of_prefixComparison
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ ρ : ℝ, 20 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 →
      ∀ Q B : ℝ, 0 ≤ Q → 0 < B → ∃ δ F H : ℝ, 0 < δ ∧ 0 < F ∧ 0 < H ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
        let D := packet7C3SelectedChart P i
        let T (L : ℝ) := packet7InitialRadius D / 2 * L
        let base := nativePositionOrdinaryTrackSeedLabels
        let labels (j : ℕ) := (nativePositionTrackLabels base j).2
        let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
        let Y := nativePositionPlaneTrack base D g w 0 seed
        let V := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
        let mass (j : ℕ) (Z : NativePositionWords (labels j)) :=
          nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
            ((labels j).directions 0) (Z 0)
        ‖g‖ < δ → (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
        (∀ j, ‖packet7C3ComplexQuartic D j g‖ ≤ Q * ‖g‖) →
        (∀ j, mass j (Y j) + mass j (V j) ≤ ENNReal.ofReal (B * ‖g‖)) →
        (∀ j, ∃ U : ℝ → NativePositionWords (labels j),
          (∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ),
            let mask := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
            (∀ X, read (mask X) = read X) →
            HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U L) l))
              (read (mask (nativePositionTorusTrackTarget D g w 0 j L 0)))) ∧
          (∀ᶠ L : ℝ in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
          Tendsto (fun L => nativeJetFamilyMassAt ((labels j).degree 0) (T L)
            κ ρ (R j) (R j) ((labels j).directions 0) (U L 0 - Y j 0)) atTop (𝓝 0)) →
        ∀ j, ‖nativeStepRatio D g (j+1) - criticalComplexPrefixScalar D j
          (fun k => packet7C3ComplexQuartic D k.val g, fun k => nativeStepRatio D g k.val)‖ ≤
          F * ‖g‖ * decay (3/4)^j ∧ ‖nativeStepRatio D g (j+1)‖ ≤ H * ‖g‖ ∧
          ∃ z : ℂ, Tendsto (fun L : ℝ => nativeKineticTestTwo (packet7InitialRadius D) L
            (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
              (packet7InitialRadius D) packet7Gaussian g (j+1) L)) atTop (𝓝 z) := by
  classical
  obtain ⟨S, hS, hPure⟩ := selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_prefixGuards
    support hsupport
  refine ⟨S, hS, ?_⟩
  intro W b s P hcap
  obtain ⟨θe, Γe, Ne, κe, hθe, hΓe, hNe, hκe, hEnd⟩ :=
    selectedPositionPlaneTrack_scalarEndpoint_le_of_kineticReadouts P
  obtain ⟨θr, Γr, Nr, κr, δr, hθr, hΓr, hNr, hκr, hδr, hRatio⟩ :=
    selectedPositionTorusRun_kinetic_of_ordinaryComparison P
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hSeries⟩ :=
    selectedPositionPlaneKineticSeries_eq_shellTaylorContacts_of_activity P
  obtain ⟨θm, Γm, κm, hθm, hΓm, hκm, hMarked⟩ :=
    selectedPositionPlaneTrack_markedMass_lt_top_of_ordinaryActivity P
  let Γ := max Γe (max Γr (max Γs Γm))
  let κcap := min κe (min κr (min κs κm))
  refine ⟨Γ, κcap, hΓe.trans (le_max_left ..), lt_min hκe (lt_min hκr (lt_min hκs hκm)), ?_⟩
  intro κ hκ hc ρ hρΓ htrim Q B hQ hB
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (hΓe.trans (le_max_left ..))))).trans_le hρΓ
  obtain ⟨δp, hδp, hPure⟩ := hPure P hcap Q hQ
  let t := nativePositionPlaneTrimConstant κ
  have ht : 0 < t := by
    have h₁ : 0 ≤ nativePositionPlaneTrimCost κ 1 := by
      unfold nativePositionPlaneTrimCost
      positivity
    have h₂ : 0 ≤ nativePositionPlaneTrimCost κ 2 := by
      unfold nativePositionPlaneTrimCost
      positivity
    change 0 < 1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2
    linarith
  let M₀ := min (1/(8*θr))
    (min 1 ((ρ * Real.sqrt (1/2))^2 * (1/201) / (72 * (Nr + 8 * θr + 1))))
  have hM₀ : 0 < M₀ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let θsm := max θs θm
  have hθsm : 0 < θsm := hθs.trans_le (le_max_left ..)
  let μ := min M₀ (min (1/(2*θe)) (min (1/(2*θsm)) (1/(25*(320*t*θe)))))
  have hμ : 0 < μ := lt_min hM₀ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let δ := min δp (min δr (μ/B))
  let F := 72 * ((ρ/2)^2)⁻¹ * (Ne + 20) * B / decay (3/4)
  let a := ρ * Real.sqrt (1/2)
  let C := 72 * (Nr + 8 * θr + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let H := C * B / a^2
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨δ, F, H, lt_min hδp (lt_min hδr (div_pos hμ hB)),
    by dsimp [F]; positivity [decay_pos (3/4)], hH, ?_⟩
  intro i g w seed D T base labels R Y V mass hg hz hq hmass hPrefix j
  let M := ENNReal.ofReal (B * ‖g‖)
  have hM : B * ‖g‖ ≤ μ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp (hg.trans_le ((min_le_right ..).trans (min_le_right ..))) |>.le
  have hcost (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : μ ≤ 1/(b*a)) :
      ENNReal.ofReal a * M ≤ ENNReal.ofReal (1/b) := by
    dsimp only [M]
    rw [← ENNReal.ofReal_mul ha.le]
    apply ENNReal.ofReal_le_ofReal
    have hh := (le_div_iff₀ (mul_pos hb ha)).mp (hM.trans h)
    exact (le_div_iff₀ hb).mpr (by convert hh using 1; ring)
  have he : ENNReal.ofReal θe * M ≤ 1/2 := by
    simpa [ENNReal.ofReal_div_of_pos] using hcost θe 2 hθe (by norm_num)
      ((min_le_right ..).trans (min_le_left ..))
  have hs : ENNReal.ofReal θsm * M ≤ 1/2 := by
    simpa [ENNReal.ofReal_div_of_pos] using hcost θsm 2 hθsm (by norm_num)
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have het : 320 * ENNReal.ofReal t * ENNReal.ofReal θe * M ≤ 1/25 := by
    have h := hcost (320*t*θe) 25 (by positivity) (by norm_num)
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    simpa [ENNReal.ofReal_mul, ht.le, hθe.le, ENNReal.ofReal_div_of_pos] using h
  have hreserve (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρΓ
  have hBase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  have hSlots k m (l : (nativePositionTrackLabels base k).1 m) :
      Nonempty (Fin ((labels k).degree m l) ⊕ Fin m.val) :=
    ⟨.inl ⟨0, (labels k).positive m l⟩⟩
  have hRad k : 0 < R k := by dsimp [R]; positivity
  have hz₁ k : ‖nativeStepRatio D g k‖ ≤ 1/2 := (hz k).trans (by norm_num)
  have hY k : mass k (Y k) ≤ M := le_self_add.trans (hmass k)
  have hV k : mass k (V k) ≤ M := le_add_self.trans (hmass k)
  have hYf k : mass k (Y k) < ⊤ := (hY k).trans_lt ENNReal.ofReal_lt_top
  have hVf k : mass k (V k) < ⊤ := (hV k).trans_lt ENNReal.ofReal_lt_top
  have hactual k : nativeStepRatio D g (k+1) =
      -(Complex.I * nativePositionKineticContactSeriesP (labels k) D g k (Y k)) ∧
        ‖nativeStepRatio D g (k+1)‖ ≤ H * ‖g‖ ∧
        ∃ z : ℂ, Tendsto (fun L : ℝ => nativeKineticTestTwo (packet7InitialRadius D) L
          (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
            (packet7InitialRadius D) packet7Gaussian g (k+1) L)) atTop (𝓝 z) := by
    obtain ⟨U, hRows, hVac, hCmp⟩ := hPrefix k
    have hIn : ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L)
        (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection (packet7InitialRadius D) L k
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D k L hT 0 (U L) l))
          (read (mask (gmt20NativeShellInput (packet7C3Parameters D) (packet7InitialRadius D) L
            (nativeStepRatio D g k) (gmt20NativePotential (packet7C3Parameters D)
              packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g k L)))) := by
      filter_upwards [hRows] with L hL
      intro hT read mask hread
      simpa only [nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add] using hL hT read hread
    let η := H * ‖g‖ + if g = 0 then 1 else 0
    have hExtra : 0 ≤ η - H * ‖g‖ := by dsimp [η]; split_ifs <;> linarith
    have hη : 0 < η := by
      by_cases hg0 : g = 0
      · simp [η, hg0]
      · simpa [η, hg0] using mul_pos hH (norm_pos_iff.mpr hg0)
    have hM₀' : B * ‖g‖ ≤ M₀ := hM.trans (min_le_left ..)
    have hMassSmall : mass k (Y k) ≤ ENNReal.ofReal (1/(8*θr)) :=
      (hY k).trans (ENNReal.ofReal_le_ofReal (hM₀'.trans (min_le_left ..)))
    have hM' : mass k (Y k) ≤ ENNReal.ofReal (min 1 (a^2 * η / C)) := by
      refine (hY k).trans (ENNReal.ofReal_le_ofReal
        (le_min (hM₀'.trans ((min_le_right ..).trans (min_le_left ..))) ?_))
      apply (le_div_iff₀ hC).mpr
      have hEq : a^2 * (H * ‖g‖) = B * ‖g‖ * C := by
        dsimp [H]
        field_simp [ha.ne']
      rw [← hEq]
      exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hExtra) (sq_nonneg a)
    have h := hRatio i g k (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) (hz₁ k)
      κ ρ hκ (hc.trans ((min_le_right ..).trans (min_le_left ..)))
      (hreserve Γr ((le_max_left ..).trans (le_max_right ..)))
      (labels k) U (Y k) (hDirs k) hIn hVac hCmp hMassSmall
    obtain ⟨hLim, hId, hBnd⟩ := h
    have hBound := hBnd η hη hM'
    refine ⟨hId, ?_, ⟨_, hLim⟩⟩
    by_cases hg0 : g = 0
    · have hz₀ : nativeStepRatio D 0 (k+1) = 0 := by
        have h := nativeDivisor_eq_one_add_stepRatio D 0 (k+1)
        rw [nativeDivisor_zero_coupling] at h
        exact add_left_cancel (h.symm.trans (add_zero (1 : ℂ)).symm)
      simp [hg0, hz₀]
    · simpa [η, hg0] using hBound
  have hMarkedFinite (seed' : NativePositionWords base.2)
      (hAct : ∀ j, mass j (nativePositionPlaneTrack base D g w 0 seed' j) ≤ M) :
      ∀ j l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x)
        ∂(nativePositionPlaneTrack base D g w 0 seed' j 1 l).variation) < ⊤ := by
    have hSeed : nativeJetPlaneFamilyMass (base.2.degree 1) κ ρ 1 1
        (base.2.directions 1) (seed' 1) < ⊤ := by
      change (∑' l : PEmpty, _) < ⊤
      simp
    have hΓmρ := hreserve Γm ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have hAct' k : mass k (nativePositionPlaneTrack base D g w 0 seed' k) < ⊤ ∧
        ENNReal.ofReal θm * mass k (nativePositionPlaneTrack base D g w 0 seed' k) ≤ 1/2 :=
      ⟨(hAct k).trans_lt ENNReal.ofReal_lt_top,
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θs θm)) (hAct k)).trans hs⟩
    have hFin := hMarked κ hκ
      (hc.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))) ρ hρ
      (by linarith [Real.sqrt_nonneg Γm]) i g w base seed' hBase hz hAct' (by simpa only [R, pow_zero, inv_one, nativePositionTrackLabels, nativePositionPlaneTrack] using hSeed)
    intro k l
    apply nativePositionPlane_integral_lt_top_of_mass (labels k) κ ρ (R k) hρ (hRad k) 1
      (nativePositionPlaneTrack base D g w 0 seed' k)
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact hFin k
  have hYm := hMarkedFinite seed hY
  have hVm := hMarkedFinite (nativePositionPlanePureQuarticSeed D g) hV
  have hpure k : criticalComplexPrefixScalar D k
      (fun l => packet7C3ComplexQuartic D l.val g, fun l => nativeStepRatio D g l.val) =
        -(Complex.I * nativePositionKineticContactSeriesP (labels k) D g k (V k)) := by
    let (m) (l) : IsFiniteMeasure (V k m l).variation := by
      refine Fin.cases (motive := fun m => ∀ l, IsFiniteMeasure (V k m l).variation) ?_ ?_ m l
      · exact isFiniteMeasure_variation_of_planeFamilyMass_lt_top _ ((labels k).positive 0)
          κ ρ (R k) (R k) hκ.le hρ (hRad k) _ _ (hVf k)
      · intro n l
        have hn : n = 0 := Fin.eq_zero n
        subst n
        let := hSlots k 1 l
        constructor
        rw [← lintegral_one]
        exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R k • x)).trans_lt
          (hVm k l)
    have hres := hreserve Γs ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
    have hg₄ : Real.sqrt Γs ≤ ρ / 4 := by linarith [Real.sqrt_nonneg Γs]
    have hgram : Γs ≤ (ρ/4)^2 := by
      rw [← Real.sq_sqrt (zero_le_one.trans hΓs)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hg₄ 2
    have hEq := hSeries i g k (hz₁ k) κ hκ (hc.trans (((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)))
      (labels k) (hDirs k) (hSlots k) (V k) (ρ/2) ρ (half_pos hρ) hρ
      (by linarith) (by linarith) hgram (hVf k).ne
      ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θs θm)) (hV k)).trans hs)
    rw [hEq]
    exact (hPure i g w (hg.trans_le (min_le_left ..)) hz hq k).symm
  have htrim' : ENNReal.ofReal (512 * Γe / ρ^2 * t) ≤ 1/25 :=
    (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left ..)).trans htrim
  refine ⟨?_, (hactual j).2⟩
  exact hEnd κ hκ (hc.trans (min_le_left ..)) ρ hρ
    (by have := hreserve Γe (le_max_left ..); linarith [Real.sqrt_nonneg Γe])
    htrim' B hB.le i g w seed he het hz₁
    (fun k => nativeDivisor_inv_norm_le_of_smallStepRatio D g (k+1) (hz (k+1)))
    hmass hYm hVm (fun k => (hactual k).1) hpure j

end TiltedIsing.Impl.Reference.Packet7R1
