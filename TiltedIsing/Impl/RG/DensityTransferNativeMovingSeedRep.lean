-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingRep
public import TiltedIsing.Impl.RG.DensityTransferFullSeed
public import TiltedIsing.Impl.RG.DensityTransferLocalMass
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import TiltedIsing.Impl.Reference.NativeSeedTransfer

/-! # The pinned full and trimmed moving UV representations -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A coordinate read on the full basis gives its masked counterpart
without changing the coefficient labels. -/
private theorem movingSeed_masked_hasSum {I : Type*} (c L : ℝ) (j : ℕ)
    (F : I → Alg (irDim c L)) (x : Alg (irDim c L))
    (h : ∀ u, HasSum (fun l => (basis _).coord u (F l)) ((basis _).coord u x))
    (u : Finset (Fin (4*irDim c L))) :
    let Q := nativeReceivingLowModeProjection c L j
    HasSum (fun l => (basis _).coord u (Q (F l))) ((basis _).coord u (Q x)) := by
  intro Q
  obtain ⟨a, -, ha⟩ := coord_receivingProjection c L j u
  simpa only [Q, ha] using (h u).mul_left a

/-- The full UV birth and the first trimmed row both enter the moving
representation at depth zero. The full insertion is fixed by the
calibrated cutoff limits at every transfer. -/
theorem selectedNativeUVTransfer_movingReps_of_fullWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L), ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := c/2*L
      let window : Window := ⟨D, L, hL, 0⟩
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ X₀ : (ℤ × ℤ) → Alg (irDim c L),
        NativeMovingMarkedReceivingRep window κ ρ 0 X₀ (ENNReal.ofReal C) ∧
        NativeMovingMarkedReceivingRep window κ ρ 0
          (fun n => X₀ n - nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n)
          (ENNReal.ofReal C) ∧
        X₀ 0 = nativeCalibratedInsertion D g w L 0 ∧
        ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))),
          Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n))
            atTop (𝓝 ((basis _).coord u (X₀ n))) := by
  obtain ⟨κ, hκ, hSeed⟩ := selectedNativeUVTransfer_fullWords_mass_and_limit P
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨d, C, hd, hC, hSeed⟩ := hSeed ρ hρ
  refine ⟨d, C, hd, hC, ?_⟩
  intro i D c
  filter_upwards [hSeed i] with L h
  intro hL g hg w T window _ _
  obtain ⟨μ, X₀, hMass, hTrim, hZero, hReads⟩ := h hL g hg w
  let labels := nativeInitialColumnLabels (decide (w = 1))
  have hRep (U : ∀ v : NativeUVMarkedIndex ⊕ Unit,
      VectorMeasure ((Fin (labels.degree 1 v) ⊕ Fin 1) → ℝ × ℝ) ℂ)
      (x : (ℤ × ℤ) → Alg (irDim c L))
      (hB : nativeJetFamilyMass (labels.degree 1) T κ ρ 1 1 (labels.directions 1) U ≤ ENNReal.ofReal C)
      (hRead : ∀ n u, HasSum (fun l => (basis _).coord u (finiteWindowTransferWord window
        (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (U l))) ((basis _).coord u (x n))) :
      NativeMovingMarkedReceivingRep window κ ρ 0 x (ENNReal.ofReal C) := by
    have hB₀ : nativeJetFamilyMassAt (labels.degree 1) T κ ρ ((2:ℝ)^0)⁻¹ ((2:ℝ)^0)⁻¹
        (labels.directions 1) U ≤ ENNReal.ofReal C := by
      simpa only [pow_zero, inv_one, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (1:ℝ)*T)]
        using hB
    exact ⟨_, labels, U, fun _ _ => Nat.zero_le _, Or.inl rfl, hB₀.trans_lt ENNReal.ofReal_lt_top,
      hB₀, fun n u => movingSeed_masked_hasSum c L 0 _ _ (hRead n) u⟩
  exact ⟨X₀, hRep _ _ hMass (fun n u => (hReads n u).2.1),
    hRep _ _ hTrim (fun n u => (hReads n u).2.2), hZero, fun n u => (hReads n u).1⟩

/-- A local moving birth has one relevant atom and a uniform incoming
mass. The bound converts the existing divided unit by its native divisor. -/
theorem selectedNativeTransfer_unitMovingRep
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) (κ ρ : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D/2*L
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ [Fact (0 < R*T)],
      let window : Window := ⟨D, L, hL, 0⟩
      NativeMovingMarkedReceivingRep window κ ρ j (nativeSourceUnitAtTransfer D g w L j) B := by
  obtain ⟨C, hC, hUnit⟩ := selectedNativeTransferUnit_rescaledWord_mass P κ ρ
  refine ⟨ENNReal.ofReal (3/2) * C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ?_⟩
  intro i g w j L hL D T R hz _ window
  let labels : NativePositionWordLabels (fun _ => Unit) :=
    ⟨fun _ _ => 2, fun _ _ => nativePositionLocalPairColors (decide (w = 1)),
      fun _ _ _ => [], fun _ _ => by decide, fun _ _ => by decide⟩
  let μ := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (nativeSourceUnitAtomAmplitude D g j)
  let ζ := nativeDivisor D g j
  have hζ : ζ ≠ 0 := nativeDivisor_ne_zero_of_stepRatio_le D g j (hz.trans (by norm_num))
  have hNorm : ‖ζ‖ ≤ 3/2 := by
    change ‖(1 : ℂ) + nativeStepRatio D g j‖ ≤ 3/2
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hScale : μ = ζ • (ζ⁻¹ ^ (2/2 : ℕ) • μ) := by
    rw [smul_smul, show (2/2 : ℕ) = 1 by decide, pow_one, mul_inv_cancel₀ hζ, one_smul]
  have hM : nativeJetMass T κ ρ R R (fun _ => []) μ ≤ ENNReal.ofReal (3/2) * C := by
    calc
      _ = nativeJetMass T κ ρ R R (fun _ => []) (ζ • (ζ⁻¹ ^ (2/2 : ℕ) • μ)) :=
        congrArg (nativeJetMass T κ ρ R R (fun _ => [])) hScale
      _ = ‖ζ‖ₑ * nativeJetMass T κ ρ R R (fun _ => []) (ζ⁻¹ ^ (2/2 : ℕ) • μ) :=
        nativeJetMass_smul_eq T κ ρ R R (fun _ => []) ζ (ζ⁻¹ ^ (2/2 : ℕ) • μ)
      _ ≤ _ := mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hNorm)
        (hUnit i g w j L hL 0 hz).1
  have hMass : nativeJetFamilyMassAt (labels.degree 1) T κ ρ R R (labels.directions 1) (fun _ => μ)
      ≤ ENNReal.ofReal (3/2) * C := by
    rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T), nativeJetFamilyMass, tsum_eq_single () (fun v hv => (hv (Subsingleton.elim v ())).elim)]
    exact hM
  refine ⟨_, labels, fun _ => μ, fun _ _ => Nat.zero_le _, Or.inr (fun _ _ => ⟨_, rfl⟩),
    hMass.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC), hMass, ?_⟩
  intro n u
  have hW := finiteWindowTransferWord_nativeSourceUnitAtom window g w j n 1
  simp only [one_mul, one_smul] at hW
  let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
  change HasSum (fun _ : Unit => (basis _).coord u (Q (finiteWindowTransferWord window
    (nativePositionLocalPairColors (decide (w = 1))) (fun _ => []) (fun _ => n) μ)))
    ((basis _).coord u (Q (nativeSourceUnitAtTransfer D g w L j n)))
  rw [hW]
  exact hasSum_unique _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
