-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticWickContact
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # The quartic mesh comparison on the selected native run -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The signed quartic Taylor series before applying the outgoing divisor.
This is the same untrimmed tuple series as in the ordinary quartic
mesh expansion. -/
@[expose] noncomputable def nativePositionUndividedQuarticContacts
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) : ℂ :=
  let T := packet7InitialRadius D / 2 * L
  let R := ((2 : ℝ)^j)⁻¹
  ∑' x : (Σ r, Σ p : NativePositionShellTuple I 0 r,
      {k : ∀ l, Finset (Fin (labels.degree _ (p l))) //
        0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced (fun l => labels.colors _ (p l)) k}),
    let K := nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (x.2.1 l))
      (fun l => labels.colors _ (x.2.1 l)) x.2.2
    ((x.1+1 : ℕ) : ℂ)⁻¹ * nativePositionContactAmplitude (m := 0)
      (K.trim (fun l => labels.directions _ (x.2.1 l)) (by decide))
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))) K.colors 1
      (nativePositionUndividedTupleRow labels D g j L U x.2.1 x.2.2)
      (.inr nativePositionLocalQuarticColors)

/-- On the guarded native run the actual ordinary quartic mesh is within
the period error of the undivided signed contact series. The engineering
sum uses the same activity price as the kinetic mesh. -/
theorem selectedPositionOrdinaryQuarticTest_meshError_of_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      Real.pi / T L ≤ R/2 →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation],
      (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y)
        ∂(U n l).variation) < ⊤) →
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      ∀ (hMode : ((0,0) : ℤ × ℤ) ∈ irModes c L),
      (∀ w : ℤˣ, irEquiv c L (⟨(0,0),hMode⟩,w) ∈ lowShellModes c L j) →
      ∀ (ρ A : ℝ), 0 < ρ → 0 < A →
      ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A → ρ * Real.sqrt (1/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 →
      let Ain := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let Pr := nativeReceivingLowModeProjection c L j
      let bs := basis (irDim c L)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let Y := fun l : I 0 => nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors 0 l) (labels.directions 0 l) (U 0 l)
      let E := ∑' l : I 0, ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y) ∂(U 0 l).variation
      ENNReal.ofReal θ * E ≤ 1/2 →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute Ain) n)‖) →
      (∀ v, Summable fun l => ‖bs.coord v (Pr (Y l))‖) →
      (∀ v, HasSum (fun l => bs.coord v (Pr (Y l))) (bs.coord v (Pr Ain))) →
      ‖(finiteLocalValues c L (V (j+1) L)).quartic -
        (Q.sqrtDisc : ℂ)^2 * nativePositionUndividedQuarticContacts labels D g j L U‖ₑ ≤
        ENNReal.ofReal (Q.sqrtDisc^2 * ((8 * Real.pi * (Real.exp (2*κ)/(2*κ^2)) +
          2 * Real.pi) / (T L*R*ρ^4))) * ENNReal.ofReal (4/R^2) *
        (ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E + 8 * ENNReal.ofReal θ * E * E)) := by
  obtain ⟨κf, hκf, hFin⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  obtain ⟨θ, Γ, N, κb, hθ, hΓ, hN, hκb, hBudget⟩ :=
    selectedPositionUndividedRows_engineeringBudget P
  refine ⟨θ, Γ, N, min κf κb, hθ, hΓ, hN, lt_min hκf hκb, ?_⟩
  intro i g j D R c T Q V hz L hL _ _ _ κ hκ hcap hFine I labels hDirs U _ hU hUV hIR hMode
    hLow ρ A hρ hA hTree hRes hGram Ain Pr bs a Y E hsmall hVac hYs hY
  let B := ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E + 8 * ENNReal.ofReal θ * E * E)
  have hE : E < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right (hsmall.trans_lt (by norm_num)).ne
      (ENNReal.ofReal_pos.mpr hθ).ne'
  have hB : B < ⊤ := by
    have := hE.ne
    dsimp only [B]
    finiteness
  have hM := hBudget i g j hz hL κ hκ.le (hcap.trans (min_le_right _ _)) labels hDirs U
    (ρ * Real.sqrt (1/2)) A (by positivity) hA hTree hRes hGram hsmall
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
      (fun _ => 1) 1 (fun l => U _ (p l)) (fun l => hU _ (p l))).1
  let q := packet7C3QuarticLogReadout c L (V (j+1) L)
  have hq := selectedPositionOrdinaryQuarticTest_hasSum_untrimmedRows P i g j hz hL
    labels hDirs U hUV hIR hMode hLow hVac hYs hY
  have hErr := (nativePositionUndividedQuartic_meshError_of_engineeringMass labels D g j hL κ ρ hκ hρ
    hFine hMode hLow U (fun x => hFinite x.2.1 x.2.2) (hM.trans_lt hB) q hq).2
  rw [show (finiteLocalValues c L (V (j+1) L)).quartic = q from
    (selectedOrdinaryQuarticLogReadout_eq_quarticKernel c L hL hMode _).symm]
  exact hErr.trans (mul_le_mul' le_rfl hM)

end TiltedIsing.Impl.Reference.Packet7R1
