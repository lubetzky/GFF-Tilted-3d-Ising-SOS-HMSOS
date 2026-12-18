-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticTaylorError
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import Mathlib.Tactic

/-! # The quadratic contact limit from bounded ordinary receiving rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The ordinary quadratic mesh error tends to zero when the finite receiving
rows have bounded activity and the signed logarithm and row readouts hold. -/
theorem selectedPositionOrdinaryQuadraticTaylor_error_tendsto_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U : ℝ → NativePositionWords labels),
      let E (L : ℝ) := nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U L 0)
      let Ain L := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let Pr L := nativeReceivingLowModeProjection c L j
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      (∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < T L)] [Fact (0 < R*T L)],
        ENNReal.ofReal θ * E L ≤ 1/2 ∧
        (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y)
          ∂(U L n l).variation) < ⊤) ∧
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
          packet7Gaussian g L N) ≠ 0) ∧
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute (Ain L)) n)‖) ∧
        (∀ v, Summable fun l => ‖(basis _).coord v (Pr L (nativeSuccessorPairedJetWord c L
          (T L) a (labels.colors 0 l) (labels.directions 0 l) (U L 0 l)))‖) ∧
        (∀ v, HasSum (fun l => (basis _).coord v (Pr L (nativeSuccessorPairedJetWord c L
          (T L) a (labels.colors 0 l) (labels.directions 0 l) (U L 0 l))))
          ((basis _).coord v (Pr L (Ain L))))) →
      ∀ (w : ℤˣ) (axis : Option (Fin 2)),
      let S := {L : ℝ // 0 < L}
      let ζ := nativeDivisor D g (j+1)
      let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
        else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
      let b (L : S) :=
        haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R*T L.val) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (T L.val) R (inv_pos.mpr (pow_pos zero_lt_two _)))
          (nativeDivisor D g j) ζ (U L.val) 0 (.inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun i => (1,i)))
      Tendsto (fun L : S => ζ⁻¹ * nativePositionQuadraticMeshRead c L.val w axis (V (j+1) L.val) -
        J * b L) (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, herr⟩ :=
    selectedPositionOrdinaryQuadraticTaylor_error_le_of_receivingRows P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R c T Q V hz κ ρ hκ hc hρΓ I labels hd U E Ain Pr a hEv w axis S ζ J b
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hroot : Real.sqrt (1/2 : ℝ) ≤ 3/4 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hres : ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ ρ := by
    nlinarith only [mul_le_mul_of_nonneg_left hroot hρ.le, hρΓ, Real.sqrt_nonneg Γ]
  have hres' : ρ * Real.sqrt (1/2) + ρ / 4 ≤ ρ := by
    linarith [mul_le_mul_of_nonneg_left hroot hρ.le]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg Γ]) 2
  let l := comap Subtype.val atTop (α := S)
  have hIndex : Tendsto (Subtype.val : S → ℝ) l atTop := tendsto_comap
  have hc₂ : 0 < c/2 := packet7InitialRadius_half_pos D
  have hT : Tendsto (fun L : S => T L.val) l atTop := hIndex.const_mul_atTop hc₂
  have hFine := (tendsto_const_nhds (x := Real.pi)).div_atTop hT
  let E₀ : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * θ))
  let B₀ := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E₀ + 8 * ENNReal.ofReal θ * E₀ * E₀)
  let K := Q.sqrtDisc * (2 * Real.pi) / ((R/2)*ρ^2)
  let H := 8 * ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let C (L : S) := ENNReal.ofReal (K / T L.val) * H
  let F := ENNReal.ofReal (4/R^2) * B₀
  have hC : Tendsto C l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := K)).div_atTop hT)
    simpa only [C, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const h (b := H) (Or.inr (by dsimp only [H]; finiteness))
  have hF : F + (F + 4 * E₀) ≠ ⊤ := by dsimp [F, B₀, E₀]; finiteness
  have hBound := ENNReal.Tendsto.mul_const hC (Or.inr hF)
  rw [zero_mul] at hBound
  have hBound := ENNReal.Tendsto.const_mul hBound (Or.inr (enorm_ne_top (x := ζ⁻¹)))
  rw [mul_zero] at hBound
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hIndex.eventually hEv, hFine.eventually (Iic_mem_nhds (half_pos (half_pos hR))),
    hIndex.eventually (eventually_ge_atTop ((2 * Real.pi / c) * 2^j)),
    hIndex.eventually (eventually_ge_atTop Real.pi)] with L hL hMesh hSize hPeriod
  let : Fact (0 < T L.val) := ⟨mul_pos hc₂ L.property⟩
  let : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
  let : Fact (0 < (R/2)*T L.val) := ⟨mul_pos (half_pos hR) Fact.out⟩
  obtain ⟨hSmall, hStein, hUV, hIR, hLog, hSum, hRead⟩ := hL
  have hEeq : E L.val = nativeJetFamilyMass (labels.degree 0) (T L.val) κ ρ R R
      (labels.directions 0) (U L.val 0) := by
    simp only [E, nativeJetFamilyMassAt, dite_eq_left ((inferInstance : Fact (0 < R*T L.val)).out)]
  have hE₀ : E L.val ≤ E₀ := by
    have hprod : ENNReal.ofReal θ * E₀ = (1/2 : ℝ≥0∞) := by
      dsimp only [E₀]
      rw [show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by norm_num [ENNReal.ofReal_div_of_pos],
        ← ENNReal.ofReal_mul hθ.le]
      congr 1
      field_simp
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hθ).ne'
      ENNReal.ofReal_ne_top).mp (hSmall.trans_eq hprod.symm)
  have hMode (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset _)) :
      ∃ hm : n ∈ irModes c L.val, irEquiv c L.val (⟨n, hm⟩, w) ∈ lowShellModes c L.val j := by
    obtain ⟨hm, h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
      (by linarith only [hc₂]) L.property j hSize n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hm, h w⟩
  rw [hEeq] at hSmall
  let (n : Fin 2) (l : I n) : IsFiniteMeasure (U L.val n l).variation := by
    have : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) :=
      ⟨.inl ⟨0, labels.positive n l⟩⟩
    constructor
    rw [← lintegral_one]
    have hle :
        (∫⁻ _, (1 : ℝ≥0∞) ∂(U L.val n l).variation) ≤
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T L.val) κ (R • y) ∂(U L.val n l).variation :=
      lintegral_mono (fun y => referenceUV_torusSteinerWeight_one_le (R*T L.val) κ hκ.le (R • y))
    exact hle.trans_lt (hStein n l)
  have h := herr i g j hz L.property κ hκ hc hMesh hPeriod labels hd (U L.val) hStein hUV hIR
    w axis hMode ρ ρ hρ hρ hres hres' hGram hSmall hLog hSum hRead
  have hCeq : C L = ENNReal.ofReal (Q.sqrtDisc * (2 * Real.pi / (T L.val*(R/2)*ρ^2))) * H := by
    dsimp [C, K]
    congr 2
    ring
  let B := ENNReal.ofReal (R^2) *
    (ENNReal.ofReal N * E L.val + 8 * ENNReal.ofReal θ * E L.val * E L.val)
  let M := ENNReal.ofReal (4/R^2) * B
  have hErr : ‖ζ⁻¹ * nativePositionQuadraticMeshRead c L.val w axis (V (j+1) L.val) -
      J * b L‖ₑ ≤
      ‖ζ⁻¹‖ₑ * (C L * M + C L * (M + 4 * E L.val)) := by
    rw [hCeq]
    dsimp only [M, B]
    rw [hEeq]
    simpa only [b, D, c, V, Q, R, T, ζ, J, H, nativeJetFamilyMass, nativeJetMass, Fin.val_zero,
      add_zero, Pi.smul_def, mul_assoc] using h
  have hM : M ≤ F := by
    dsimp only [M, F, B, B₀]
    gcongr
  rw [← mul_add] at hErr
  exact hErr.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (add_le_add hM (add_le_add hM (mul_le_mul' le_rfl hE₀)))))

end TiltedIsing.Impl.Reference.Packet7R1
