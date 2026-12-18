-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticBranchSum
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
public import TiltedIsing.Impl.Reference.PositionFiniteQuarticSeriesBound
import TiltedIsing.Impl.Reference.PositionQuarticTaylorError
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import Mathlib.Tactic

/-! # Uniform finite-period quartic bounds from receiving rows -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  GMT20Parameters TwoBlock

/-- At each fixed depth the signed native quartic is uniformly bounded
in the period and the coupling whenever the incoming rows obey the
finite receiving budget. -/
theorem selectedPositionOrdinaryQuarticTest_le_of_finiteReceivingBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ ρ A : ℝ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := (c / 2) * L
      0 < κ → κ ≤ κ₀ → 0 < ρ → 0 < A →
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A → ρ * Real.sqrt (1/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 →
      ∃ M ≥ 0, ∃ L₀ : ℝ, ∀ (g : ℂ) {L : ℝ}, L₀ ≤ L →
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)],
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n i, IsFiniteMeasure (U n i).variation],
      (∀ n i, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l)
          ∂(U n i).variation) < ⊤) →
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let Ain := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let Pr := nativeReceivingLowModeProjection c L j
      let bs := basis (irDim c L)
      let a' : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (T L) a'
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      let e (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • y l) ∂(U 0 l).variation
      ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute Ain) n)‖) →
      (∀ v, Summable fun i => ‖bs.coord v (Pr (Y i))‖) →
      (∀ v, HasSum (fun i => bs.coord v (Pr (Y i))) (bs.coord v (Pr Ain))) →
      ‖quarticKernel c L (V (j+1) L)‖ ≤ M := by
  obtain ⟨κf, hκf, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  obtain ⟨θ, Γ, N, κb, hθ, hΓ, hN, hκb, hBudget⟩ :=
    selectedPositionUndividedRows_engineeringBudget P
  refine ⟨θ, Γ, N, min κf κb, hθ, hΓ, hN, lt_min hκf hκb, ?_⟩
  intro i j κ ρ A D R c T hκ hcap hρ hA hRes hRes' hGram
  have hc : 0 < c / 2 := packet7InitialRadius_half_pos D
  have hR : 0 < R := by dsimp [R]; positivity
  let Q := packet7C3Parameters D
  let E₀ := ENNReal.ofReal (1 / (2*θ))
  let B₀ := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E₀ + 8 * ENNReal.ofReal θ * E₀ * E₀)
  let ρ' := ρ * Real.sqrt (1/2)
  let C₀ : ℝ≥0∞ := 24 * (1 + 2 * ENNReal.ofReal (1/R)) *
    ENNReal.ofReal (min ((ρ' * Real.sqrt R)^2) ((ρ' * Real.sqrt R)^4) * min 1 R)⁻¹
  let F := Q.sqrtDisc^2 * (8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) + 2 * Real.pi)
  let C := (ENNReal.ofReal (F/(R*ρ^4)) * ENNReal.ofReal (4/R^2) +
    ENNReal.ofReal (Q.sqrtDisc^2) * C₀) * B₀
  have hC : C ≠ ⊤ := by dsimp [C, C₀, B₀, E₀]; finiteness
  let L₀ := max ((2 * Real.pi / c) * 2^j) (max (1 / (c/2)) ((Real.pi / (R/2)) / (c/2)))
  refine ⟨C.toReal, ENNReal.toReal_nonneg, L₀, ?_⟩
  intro g L hL₀ hz _ _ _ I labels hDirs U _ hSpatial hUV hIR Q' V Ain Pr bs a' Y e hSmall hVac hYs hY
  have hTL : 1 ≤ T L := by
    have hh : 1/(c/2) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL₀)
    exact ((div_le_iff₀ hc).mp hh).trans_eq (mul_comm _ _)
  have hL : 0 < L := (mul_pos_iff_of_pos_left hc).mp (zero_lt_one.trans_le hTL)
  have hFine : Real.pi / T L ≤ R/2 := by
    have hh : (Real.pi / (R/2)) / (c/2) ≤ L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hL₀)
    have hh' : Real.pi / (R/2) ≤ T L :=
      ((div_le_iff₀ hc).mp hh).trans_eq (mul_comm _ _)
    have hh'' := (div_le_iff₀ (half_pos hR)).mp hh'
    rw [mul_comm (T L) (R/2)] at hh''
    exact (div_le_iff₀ (zero_lt_one.trans_le hTL)).mpr hh''
  obtain ⟨hMode, hLow⟩ := minimalModes_mem_lowShellModes_of_dyadic_size c
    (by linarith only [hc]) hL j ((le_max_left ..).trans hL₀) (0,0) (by simp)
  have hθE : ENNReal.ofReal θ * E₀ = 1/2 := by
    rw [← ENNReal.ofReal_mul hθ.le,
      show θ * (1 / (2 * θ)) = 1/2 by field_simp,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hE : (∑' l, e l) ≤ E₀ := by
    rw [← hθE] at hSmall
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hθ).ne'
      ENNReal.ofReal_ne_top).mp hSmall
  let B := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, e l) +
    8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, e l))
  have hB : B ≤ B₀ := by dsimp only [B, B₀]; gcongr
  have hB₀ : B₀ < ⊤ := by dsimp [B₀, E₀]; finiteness
  have hEngineering := hBudget i g j hz hL κ hκ.le (hcap.trans (min_le_right _ _))
    labels hDirs U (ρ * Real.sqrt (1/2)) A (by positivity) hA hRes hRes' hGram hSmall
  have hFinite {r : ℕ} (p : NativePositionShellTuple I 0 r) (k :
      {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}) :
      IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L U p k).variation := by
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l)) k
    exact (hFin i g j hz hL κ hκ.le (hcap.trans (min_le_left _ _)) K 0
      (fun l => labels.directions _ (p l)) (fun l t => hDirs _ _ t)
      (fun l => labels.even _ (p l))
      (Fin.elim0 : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val)
      (fun _ => 1) 1 (fun l => U _ (p l)) (fun l => hSpatial _ (p l))).1
  let q := packet7C3QuarticLogReadout c L (V (j+1) L)
  have hq := selectedPositionOrdinaryQuarticTest_hasSum_untrimmedRows P i g j hz hL
    labels hDirs U hUV hIR hMode hLow hVac hYs hY
  have hq' := nativePositionUndividedQuartic_enorm_le_of_engineeringMass
    labels D g j hL κ ρ hκ hρ hFine hMode hLow U (fun x => hFinite x.2.1 x.2.2)
    (hEngineering.trans_lt (hB.trans_lt hB₀)) q hq
  have hMesh : ENNReal.ofReal (Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
      2 * Real.pi) / (T L * R * ρ^4))) ≤ ENNReal.ofReal (F/(R*ρ^4)) := by
    rw [← mul_div_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTL hR.le) (pow_nonneg hρ.le 4)
  have hNorm : ‖q‖ₑ ≤ C :=
    hq'.trans (mul_le_mul' (add_le_add (mul_le_mul' hMesh le_rfl) le_rfl)
      (hEngineering.trans hB))
  rw [show q = quarticKernel c L (V (j+1) L) from
    selectedOrdinaryQuarticLogReadout_eq_quarticKernel c L hL hMode _] at hNorm
  simpa only [toReal_enorm] using ENNReal.toReal_mono hC hNorm

end TiltedIsing.Impl.Reference.Packet7R1
