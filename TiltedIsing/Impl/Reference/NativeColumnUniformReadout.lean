-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnReadout
public import TiltedIsing.Impl.Reference.NativeColumnConnectedRead
public import TiltedIsing.Impl.Reference.NativeColumnUnaryRead
import TiltedIsing.Impl.Reference.NativeSeedStepMass
import TiltedIsing.Impl.Reference.PositionConnectedContactGrouping
import TiltedIsing.Impl.Reference.PositionShellContactDecomposition
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.NativeColumnPrice
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Uniform bare contact bounds for the uncentred transfer -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Sum the signed carried, unary and connected pieces of a marked
Taylor contact using only engineering weights and ordinary activity. -/
theorem selectedPositionTorusMarkedTaylorContact_enorm_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels), (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ∀ (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
      (∀ m l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U m l).variation) < ⊤) →
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let e (m : Fin 2) (l : I m) :=
        nativeJetMass (T L) κ A R R (labels.directions m l)
          (d m ^ (labels.degree m l/2) • U m l)
      let E := ∑' l, e 0 l
      let M := ∑' l, e 1 l
      E < ⊤ → M < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
      ∀ l : NativePositionLocalLabel 1,
      ‖nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 l‖ₑ ≤
        ENNReal.ofReal ((A^2)⁻¹) * M + ENNReal.ofReal ((a^2)⁻¹ * (16*Γ/A^2)) * M +
          ENNReal.ofReal ((a^2)⁻¹) * (8 * ENNReal.ofReal θ * M * E) := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionTorusMarkedUnaryContact_enorm_le_of_inputMass P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConn⟩ :=
    selectedPositionTorusMarkedConnectedContact_enorm_le_of_activity P
  let Γ := max Γu Γc
  refine ⟨θ, Γ, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j D R T hz L hL hT hRT hHalf κ hκ hcap I labels U hDirs a A ha hA hRes hGram hRes' hWin
    d e E M hE hM hsmall l
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let geom := nativePositionTrimGeometryT (T L) R hR
  let carry (k : I 1) := nativePositionContactAmplitude (nativePositionCarryTrim labels k)
    geom (labels.colors 1 k) 1 (d 1 ^ (labels.degree 1 k/2) • U 1 k) l
  let unary (k : I 1) := ∑' K, nativePositionUnaryContactRowT labels D g j L l U k K
  let connected (n : ℕ) := ∑' p : NativePositionShellTuple I 1 (n+1), ∑' K,
    nativePositionConnectedContactRowT labels D g j L l U p K
  have hCoeff := hConn i g j hz hL κ hκ (hcap.trans (min_le_right ..))
    labels U hDirs a A ha ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γu Γc))
        (by norm_num : (0 : ℝ) ≤ 4))).trans hRes') hWin hsmall l
  have hCoeffFin := hCoeff.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
      ENNReal.ofReal_lt_top) hM) hE))
  have hZero (n : ℕ) (h : I 1) (p : Fin (n+1) → I 0) (K) :
      nativePositionConnectedContactRowT labels D g j L l (0 : NativePositionWords labels)
        (nativePositionRootedTuple h p) K = 0 := nativePositionConnectedContactRowT_zero labels D g j hL l _ _
  have hZ :
      (∑' n : ℕ, ∑' h : I 1, ∑' p : Fin (n+1) → I 0, ∑' K,
        ‖nativePositionConnectedContactRowT labels D g j L l (0 : NativePositionWords labels)
          (nativePositionRootedTuple h p) K‖ₑ) < ⊤ := by
    simp only [hZero, enorm_zero, tsum_zero, ENNReal.zero_lt_top]
  obtain ⟨hOrders, _, hDifference⟩ :=
    nativePositionConnectedTaylorContacts_difference_enorm_le_of_summable labels D g j L l U 0 hCoeffFin hZ
  have hC : ‖∑' n, connected n‖ₑ ≤ ENNReal.ofReal ((a^2)⁻¹) * (8 * ENNReal.ofReal θ * M * E) := by
    simp only [hZero, sub_zero] at hDifference
    simpa only [connected, nativePositionConnectedContactRowT_zero labels D g j hL, tsum_zero,
      sub_zero, E, M, e, d, eq_self, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      using hDifference.trans hCoeff
  have hCarry : ‖∑' k, carry k‖ₑ ≤ ENNReal.ofReal ((A^2)⁻¹) * M :=
    enorm_tsum_le_tsum_enorm.trans (nativePositionMarkedCarryContact_tsum_enorm_le labels
      (T L) κ R A hR hκ hA U (d 1) l)
  have hU : ‖∑' k, unary k‖ₑ ≤ ENNReal.ofReal ((a^2)⁻¹ * (16*Γ/A^2)) * M := by
    refine enorm_tsum_le_tsum_enorm.trans ?_
    dsimp only [M]
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    haveI : Nonempty (Fin (labels.degree 1 k) ⊕ Fin 1) := ⟨.inr 0⟩
    have hFinite : IsFiniteMeasure (U 1 k).variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono (fun y : (Fin (labels.degree 1 k) ⊕ Fin 1) → ℝ × ℝ =>
        referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le (R • y))).trans_lt (hWin 1 k)
    have hrow := @hUnary i g j hz L hL hT hRT hHalf κ hκ (hcap.trans (min_le_left ..)) (labels.degree 1 k)
      (labels.even 1 k) (labels.colors 1 k) (labels.directions 1 k) (hDirs 1 k) (U 1 k)
      hFinite (d 1) a A ha hA hRes ((le_max_left Γu Γc).trans hGram) l
    have hΓle : Γu ≤ Γ := le_max_left Γu Γc
    have hcoef : (a^2)⁻¹ * (16*Γu/A^2) ≤ (a^2)⁻¹ * (16*Γ/A^2) := by gcongr
    exact (enorm_tsum_le_tsum_enorm.trans hrow).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
  rw [nativePositionShellTaylorContacts_eq_of_summable labels D g j L l U hOrders]
  change ‖(∑' k, carry k) + (∑' k, unary k) + (∑' n, connected n)‖ₑ ≤ _
  exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add hCarry hU)) hC)

/-- The chart factor in the final probe is the fixed inner scale. -/
theorem nativeColumn_selected_scale
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    (packet7InitialRadius D/2) * (packet7C3Parameters D).sqrtDisc = s.val/2 := by
  intro D
  have hD : D.shell.dStar.val = s.val / 2 :=
    congrArg (fun a => a.val / 2) (show (P.O i.1 i.2).shell.dStar = s from (P.chart i.1 i.2).1)
  have hdet := referenceLatticeOriented_det_pos D
  unfold packet7InitialRadius GMT20Parameters.sqrtDisc
  rw [packet7C3_discriminant_eq, hD]
  field_simp

/-- On the selected chart, the actual uncentred readout has a constant
depending only on the common weights, activity ceiling and centred
shell budget. This applies to the UV shell with its own finite budget
as well as to the contractive shells. -/
theorem selectedPositionTorusColumn_readout_enorm_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ e Q : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 20*Real.sqrt Γ ≤ ρ → 0 ≤ e → 0 ≤ Q →
      θ*e ≤ 1/2 →
      ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
      let T := c/2*L
      let A := (24/25 : ℝ)*ρ
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (x : Alg (irDim c L)),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U n l).variation) < ⊤) →
      nativeJetFamilyMass (labels.degree 0) T κ A R R (labels.directions 0) (U 0) ≤ ENNReal.ofReal e →
      let M := nativeJetFamilyMass (labels.degree 1) T κ ρ R R (labels.directions 1) (U 1)
      M < ⊤ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1)
        (nativePositionColumnRowsT labels D g w j L U x 1) ≤ ENNReal.ofReal Q * M →
      ‖nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)‖ₑ ≤ B * M := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTaylor⟩ := selectedPositionTorusMarkedTaylorContact_enorm_le_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ e Q hκ hcap hρ hρΓ he hQ hsmall
  let A := (24/25 : ℝ)*ρ
  let a := A/2
  let C := ENNReal.ofReal ((A^2)⁻¹) + ENNReal.ofReal ((a^2)⁻¹ * (16*Γ/A^2)) +
    ENNReal.ofReal ((a^2)⁻¹) * (8 * ENNReal.ofReal θ * ENNReal.ofReal e)
  let B := ENNReal.ofReal ((201/200) * (s.val/2)) * (C + ENNReal.ofReal ((ρ^2)⁻¹) * ENNReal.ofReal Q)
  refine ⟨B, by dsimp only [B, C]; finiteness, ?_⟩
  intro i g w j D c R hz hz' L hL hT hRT hHalf T A' I labels U x hDirs hWin hE M hM new hOut
  have hA : 0 < A := by dsimp only [A]; positivity
  have ha : 0 < a := half_pos hA
  have hres : a + A/4 ≤ A := by dsimp only [a]; linarith
  have hres' : a + 4*Real.sqrt Γ ≤ A := by
    have := Real.sqrt_nonneg Γ
    dsimp only [a, A]
    linarith
  let d := (nativeDivisor D g j)⁻¹
  have hd := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hGram : Γ ≤ (A/4)^2 := (nativeColumn_workingWeight_reserves hρ.le
    (zero_le_one.trans hΓ) hρΓ).2.2
  let E := nativeJetFamilyMass (labels.degree 0) T κ A R R (labels.directions 0) (U 0)
  let M' := nativeJetFamilyMass (labels.degree 1) T κ A R R (labels.directions 1)
    (fun l => d^(labels.degree 1 l/2) • U 1 l)
  have hM' : M' ≤ M := nativePosition_scaledInputFamilyMass_le_of_degreeReserve
    (labels.degree 1) (labels.even 1) (labels.directions 1) T κ R A ρ hA.le d
    (nativeColumn_workingWeight_mul_sqrt_divisor_le hρ.le hd) (U 1)
  have hEp : ENNReal.ofReal θ * E ≤ 1/2 := by
    refine (mul_le_mul' le_rfl hE).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    exact (ENNReal.ofReal_le_ofReal hsmall).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos])
  have hBare := @hTaylor i g j (hz.trans (by norm_num)) L hL hT hRT hHalf κ hκ hcap I labels U
    hDirs a A ha hA hres hGram hres' hWin
    (by simpa only [nativeJetFamilyMass, A', ite_true, one_pow, one_smul] using hE.trans_lt ENNReal.ofReal_lt_top)
    (by simpa only [M', d, nativeJetFamilyMass, show (1 : Fin 2) ≠ 0 by decide, ite_false] using hM'.trans_lt hM)
    (by simpa only [E, nativeJetFamilyMass, ite_true, one_pow, one_smul] using hEp)
    (nativePositionLocalPairColors (decide (w = 1)))
  have hCap : ENNReal.ofReal ((A^2)⁻¹) * M' + ENNReal.ofReal ((a^2)⁻¹ * (16*Γ/A^2)) * M' +
      ENNReal.ofReal ((a^2)⁻¹) * (8 * ENNReal.ofReal θ * M' * E) ≤ C * M := by
    calc
      _ ≤ ENNReal.ofReal ((A^2)⁻¹) * M + ENNReal.ofReal ((a^2)⁻¹ * (16*Γ/A^2)) * M +
          ENNReal.ofReal ((a^2)⁻¹) * (8 * ENNReal.ofReal θ * M * ENNReal.ofReal e) := by
        exact add_le_add (add_le_add (mul_le_mul' le_rfl hM') (mul_le_mul' le_rfl hM'))
          (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hM') hE))
      _ = _ := by dsimp only [C]; rw [add_mul, add_mul]; ac_rfl
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true, one_pow, one_smul] at hBare
  dsimp only [E, M', nativeJetFamilyMass, d] at hCap
  have hRead := @nativeOutgoingProbe_enorm_le_of_bareContact_and_columnMass I labels D g w j L hT hRT
    hHalf κ ρ hρ U x hz' (C * M) (ENNReal.ofReal Q * M) (hBare.trans hCap) hOut
  have hs : (c/2) * (packet7C3Parameters D).sqrtDisc = s.val/2 := nativeColumn_selected_scale P i
  rw [hs] at hRead
  refine hRead.trans_eq ?_
  dsimp only [B]
  rw [mul_assoc (ENNReal.ofReal ((201/200) * (s.val/2))), add_mul C,
    mul_assoc (ENNReal.ofReal ((ρ^2)⁻¹))]

end TiltedIsing.Impl.Reference.Packet7R1
