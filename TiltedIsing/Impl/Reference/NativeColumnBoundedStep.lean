-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnFiniteStep
import TiltedIsing.Impl.Reference.NativeColumnNoncontact
import TiltedIsing.Impl.Reference.NativeColumnShellBudget
import TiltedIsing.Impl.Reference.NativeColumnContraction
import TiltedIsing.Impl.Reference.NativeColumnUniformReadout
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # A finite mass and readout bound for the marked shell -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The incoming masses control the actual centered successor and the
outgoing probe at a finite period. The constants can be fixed before
the coupling, period and depth. -/
theorem selectedPositionColumn_boundedStep_of_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ κ ρ e : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
      0 ≤ e → θ * e ≤ 1/2 →
    ∃ C B : ℝ≥0∞, C < ⊤ ∧ B < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := c/2*L
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ (L : ℝ) (hL : 0 < L),
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)],
      1 ≤ T L → 1 < R*T L →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi / T L ≤ (1/1000)*(R/2) →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (x : Alg (irDim c L)),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (j = 0 ∨ ∀ l, ¬ NativePositionIrrelevantLabel labels 1 l → ∃ z, U 1 l = VectorMeasure.dirac 0 z) →
      let M (m : Fin 2) := nativeJetFamilyMass (labels.degree m) (T L) κ ρ R R (labels.directions m) (U m)
      M 0 ≤ ENNReal.ofReal e → M 1 < ⊤ →
      parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L (T L) z x = x) →
      let X := nativePositionTorusTrackTarget D g 1 0 j L 0
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let Q := nativeReceivingLowModeProjection c L j
      (∀ (m : Fin 2) v, HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors m l) (labels.directions m l) (U m l))))
        ((basis _).coord v (Q (if m = 0 then X else x)))) →
      let y := nativeReceivingRemainder D g w L j x
      nativeChargeMap c L y = y →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL y = (Complex.I * ((w : ℤ) : ℂ)) • y →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionColumnRowsT labels D g w j L U x
      let Q' := nativeReceivingLowModeProjection c L (j+1)
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q' z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
          (new.colors 1 l) (new.directions 1 l) (rows 1 l))) (read (Q' y))) ∧
      nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2) (new.directions 1) (rows 1)
        ≤ C * M 1 ∧
      ‖nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)‖ₑ ≤ B * M 1 ∧
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ z, read (Q' z) = read z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
          (new.colors 1 l) (new.directions 1 l)
          (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
          (read (Q' (nativeReceivingTransfer D g L j x)))) ∧
      (nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2) (new.directions 1) (rows 1) ≤
        (1 + ENNReal.ofReal (12 * (Real.pi / (T L * (R/2))))) *
          ∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
            ∀ b : NativePositionLocalLabel 1, l ≠ .contact b},
            nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l.val) (rows 1 l.val)) ∧
      (0 < j → 512*Γ/(((24/25 : ℝ)*ρ)^2) * nativePositionTorusTrimCost κ ≤ 3/100 →
        64*nativePositionTorusTrimCost κ*θ*e ≤ 3/100 →
        nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2) (new.directions 1) (rows 1)
          ≤ ENNReal.ofReal (decay (3/4)) * M 1) := by
  obtain ⟨θn, Γn, κn, hθn, hΓn, hκn, hNoncontact⟩ :=
    selectedPositionTorusColumn_noncontact_mass_le_of_inputs P
  obtain ⟨θs, Γs, κs, δ, hθs, hΓs, hκs, hδ, hStep⟩ :=
    selectedPositionColumn_centeredReads_and_cornerMass_of_noncontact P
  obtain ⟨θp, Γp, κp, hθp, hΓp, hκp, hProbe⟩ :=
    selectedPositionTorusColumn_readout_enorm_le_of_activity P
  let θ := max θn (max θs θp)
  let Γ := max Γn (max Γs Γp)
  let κ₀ := min κn (min κs κp)
  have hθ : 0 < θ := hθn.trans_le (le_max_left ..)
  refine ⟨θ, Γ, κ₀, δ, hθ, le_trans hΓn (le_max_left ..), lt_min hκn (lt_min hκs hκp), hδ, ?_⟩
  intro κ ρ e hκ hcap hρ hρΓ he hSmall
  have hBudget (t : ℝ) (ht : t ≤ θ) := (mul_le_mul_of_nonneg_right ht he).trans hSmall
  have hWeight (G : ℝ) (hG : G ≤ Γ) :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num : (0 : ℝ) ≤ 20)).trans hρΓ
  let A := (24/25 : ℝ)*ρ
  let cost := nativePositionTorusTrimCost κ
  let q := 13 * (32*cost + 1 + 512*Γn / A^2 * cost + 64*cost*θn*e)
  have hcost : 0 ≤ cost := by dsimp [cost, nativePositionTorusTrimCost]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  obtain ⟨B, hB, hP⟩ := hProbe κ ρ e q hκ (hcap.trans (by dsimp [κ₀]; simp)) hρ
    (hWeight Γp (by dsimp [Γ]; simp)) he hq (hBudget θp (by dsimp [θ]; simp))
  refine ⟨ENNReal.ofReal q, B, ENNReal.ofReal_lt_top, hB, ?_⟩
  intro i g w j D c R T hg hz hz' L hL _ _ _ hSide hRT hModes hπ I labels U x hDirs hAtom
    M hE hM hx hTrans X hUV hVac hLog a Q hReads y hCharge hTurn new rows Q'
  have hR : 0 < R := by dsimp [R]; positivity
  have hMFin (m : Fin 2) : M m < ⊤ := by
    fin_cases m
    · exact hE.trans_lt ENNReal.ofReal_lt_top
    · exact hM
  have hWin (m l) := lintegral_torusSteinerWeight_lt_top_of_familyMass (labels.degree m)
    (T L) κ ρ R hρ hR (labels.directions m) (U m) (hMFin m) l
  have hWork : nativeJetFamilyMass (labels.degree 0) (T L) κ A R R (labels.directions 0) (U 0)
      ≤ ENNReal.ofReal e := by
    refine le_trans ?_ hE
    have hReserve : A * Real.sqrt ‖(1 : ℂ)‖ ≤ ρ := by
      simp only [norm_one, Real.sqrt_one, mul_one, A]
      linarith only [hρ]
    simpa only [one_pow, one_smul] using nativePosition_scaledInputFamilyMass_le_of_degreeReserve
      (labels.degree 0) (labels.even 0) (labels.directions 0) (T L) κ R A ρ
      (by dsimp [A]; positivity) 1 hReserve (U 0)
  have hAct (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ θ) :
      ENNReal.ofReal t * ENNReal.ofReal e ≤ 1/2 := by
    rw [← ENNReal.ofReal_mul ht]
    exact (ENNReal.ofReal_le_ofReal (hBudget t hle)).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; simp)
  let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
    (nativePositionTrimGeometryT (T L) R hR) (nativeDivisor D g j) (nativeDivisor D g (j+1)) U
  let N := ∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
    ∀ b : NativePositionLocalLabel 1, l ≠ .contact b},
    nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l.val) (rows 1 l.val)
  let k := 32*cost + 1 + 512*Γn/A^2*cost + 64*cost*θn*e
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  let rate : ℝ≥0∞ := if j = 0 then 32 * ENNReal.ofReal cost else 51/100
  let E := nativeJetFamilyMass (labels.degree 0) (T L) κ A R R (labels.directions 0) (U 0)
  have hNRate : N ≤ (rate + ENNReal.ofReal (512*Γn/A^2*cost) +
      ENNReal.ofReal (64*cost*θn) * E) * M 1 := by
    have h := @hNoncontact i g j hz L hL inferInstance inferInstance inferInstance κ ρ hκ
      (hcap.trans (min_le_left ..)) hρ (hWeight Γn (le_max_left ..)) hRT
      I NativePositionLocalLabel labels nativePositionLocalWordLabels U α hDirs hAtom hWin
      ((mul_le_mul' le_rfl hWork).trans (hAct θn hθn.le (le_max_left ..)))
    convert h using 1
    dsimp only [N]
    apply tsum_congr
    intro l
    exact congrArg _ (nativePositionColumnRowsT_eq_shellRowsT_of_noncontact labels D g w j L U x α l.val l.property)
  have hN : N ≤ ENNReal.ofReal k * M 1 := by
    refine hNRate.trans (mul_le_mul' ?_ le_rfl)
    have hRate : (if j = 0 then 32 * ENNReal.ofReal cost else (51/100 : ℝ≥0∞)) ≤
          ENNReal.ofReal (32*cost + 1) := by
      split
      · rw [show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · calc
            _ ≤ (1 : ℝ≥0∞) := (ENNReal.div_le_iff (by norm_num) (by norm_num)).2 (by norm_num)
            _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    refine (add_le_add (add_le_add hRate le_rfl) (mul_le_mul' le_rfl hWork)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 64*cost*θn),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 32*cost+1) (by positivity : 0 ≤ 512*Γn/A^2*cost),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ 32*cost+1+512*Γn/A^2*cost) (by positivity)]
  have hMesh : Real.pi / (T L * (R/2)) ≤ 1 := by
    rw [div_mul_eq_div_div, div_le_iff₀ (half_pos hR), one_mul]
    exact hπ.trans (by linarith)
  have hNF := hN.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM)
  obtain ⟨hRaw, hRows, hOut⟩ := @hStep i g w j hg hz hz' L hL inferInstance inferInstance inferInstance
    κ ρ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..))) hρ
    (hWeight Γs ((le_max_left ..).trans (le_max_right ..))) hSide I labels U x
    hDirs hMFin ((mul_le_mul' le_rfl hE).trans (hAct θs hθs.le ((le_max_left ..).trans (le_max_right ..))))
    hx hTrans hUV hVac hLog hReads hNF hModes hMesh hCharge hTurn
  have hOut' : nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2)
      (new.directions 1) (rows 1) ≤ ENNReal.ofReal q * M 1 := by
    have hFactor : 1 + ENNReal.ofReal (12 * (Real.pi / (T L * (R/2)))) ≤ (13 : ℝ≥0∞) := by
      have h : ENNReal.ofReal (12 * (Real.pi / (T L * (R/2)))) ≤ 12 := by
        rw [← ENNReal.ofReal_ofNat (12 : ℕ)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hMesh (by norm_num : (0 : ℝ) ≤ 12)
      calc
        1 + ENNReal.ofReal (12 * (Real.pi / (T L * (R/2)))) ≤ (1 : ℝ≥0∞) + 12 :=
          add_le_add_right h 1
        _ = (13 : ℝ≥0∞) := by norm_num
    change _ ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T L * (R/2))))) * N at hOut
    calc
      _ ≤ (1 + ENNReal.ofReal (12 * (Real.pi / (T L * (R/2))))) * N := hOut
      _ ≤ (13 : ℝ≥0∞) * (ENNReal.ofReal k * M 1) := mul_le_mul' hFactor hN
      _ = _ := by
        rw [← mul_assoc, show (13 : ℝ≥0∞) = ENNReal.ofReal 13 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 13)]
  refine ⟨hRows, hOut', @hP i g w j hz hz' L hL inferInstance inferInstance inferInstance
    I labels U x hDirs hWin hWork hM hOut', hRaw, hOut, ?_⟩
  intro hj hUnary hConn
  have hη : 0 ≤ Real.pi / (T L * (R/2)) := div_nonneg Real.pi_pos.le (mul_nonneg (Fact.out : 0 < T L).le (half_pos hR).le)
  have hη' : Real.pi / (T L * (R/2)) ≤ 1/1000 := by
    rw [div_mul_eq_div_div, div_le_iff₀ (half_pos hR)]
    exact hπ
  have hUnary' : 512*Γn/A^2*cost ≤ 3/100 := by
    refine le_trans ?_ hUnary
    gcongr
    exact le_max_left ..
  have hConn' : 64*cost*θn * e ≤ 3/100 := by
    refine le_trans ?_ hConn
    gcongr
    exact le_max_left ..
  simp only [rate, if_neg (Nat.ne_of_gt hj)] at hNRate
  exact nativeColumnMass_le_decay_of_rowBudgets hη hη' (by positivity) hUnary'
    (by positivity) he hWork hConn' hNRate hOut

end TiltedIsing.Impl.Reference.Packet7R1
