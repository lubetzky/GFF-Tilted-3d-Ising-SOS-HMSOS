-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingSeedRep
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingSymmetry
import TiltedIsing.Impl.Reference.SelectedColumnSeeds
import all TiltedIsing.Impl.Reference.PositionMaskedReads

/-! # Prepared moving UV rows on a common spatial weight -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Full and trimmed UV reads retain their exact parity and moving
character when the common spatial rate is restricted. -/
theorem selectedNativeUVTransfer_preparedMovingSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ κ ρ : ℝ, κ ≤ κ₀ → 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L), ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := c/2*L
      let window : Window := ⟨D, L, hL, 0⟩
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      (∀ {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
        (n : ℤ × ℤ) (μ : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (u : Finset (Fin (4*irDim c L))), (¬∀ l ∈ u, InPhiBlock l) →
        (basis _).coord u (finiteWindowTransferWord window β dirs (fun _ => n) μ) = 0) →
      ∃ X₀ : (ℤ × ℤ) → Alg (irDim c L),
        let x n := X₀ n - nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n
        X₀ 0 = nativeCalibratedInsertion D g w L 0 ∧
        (∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))),
          Tendsto (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n))
            atTop (𝓝 ((basis _).coord u (X₀ n)))) ∧
        NativeMovingMarkedReceivingRep window κ ρ 0 x (ENNReal.ofReal C) ∧
        (∀ n, parityMap _ (x n) = x n) ∧
        ∀ n z, nativeOrdinaryTranslate c L T z (x n) = finiteWindowTransferCharacter T z n • x n := by
  obtain ⟨κ₀, hκ₀, hSeed⟩ := selectedNativeUVTransfer_fullWords_mass_and_limit P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ ρ hκ hρ
  obtain ⟨d, C, hd, hC, hSeed⟩ := hSeed ρ hρ
  refine ⟨d, C, hd, hC, ?_⟩
  intro i D c
  filter_upwards [hSeed i] with L h
  intro hL g hg w T window _ _ hPhi
  obtain ⟨μ, X₀, -, hMass, hZero, hRead⟩ := h hL g hg w
  let a := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * (nativeDivisor D g 0)⁻¹
  let labels := nativeInitialColumnLabels (decide (w = 1))
  let U := nativeInitialColumnWords (decide (w = 1)) μ
    ((a - nativeFiniteDensity D g w L 0) * nativeSourceUnitAtomAmplitude D g 0)
  let x n := X₀ n - nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n
  let Q := nativeReceivingLowModeProjection c L 0
  have hRho : 0 < ρ := zero_lt_one.trans_le hρ
  have hMass' : nativeJetFamilyMass (labels.degree 1) T κ ρ 1 1 (labels.directions 1) U ≤
      ENNReal.ofReal C :=
    (nativeJetFamilyMass_le_of_spatial_le (labels.degree 1) (fun _ => ⟨.inr 0⟩)
      T hκ ρ 1 1 (labels.directions 1) U).trans hMass
  have hBound : nativeJetFamilyMassAt (labels.degree 1) T κ ρ ((2:ℝ)^0)⁻¹ ((2:ℝ)^0)⁻¹
      (labels.directions 1) U ≤ ENNReal.ofReal C := by
    simpa only [pow_zero, inv_one, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (1:ℝ)*T)]
      using hMass'
  let finiteRows (v : NativeUVMarkedIndex ⊕ Unit) : IsFiniteMeasure (U v).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ₀ ρ 1 1 hκ₀.le hRho zero_lt_one
      (labels.positive 1 v) (labels.directions 1 v) (U v)
      ((ENNReal.le_tsum v).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
  have hReads n u : HasSum (fun v => (basis _).coord u (finiteWindowTransferWord window
      (labels.colors 1 v) (labels.directions 1 v) (fun _ => n) (U v))) ((basis _).coord u (x n)) :=
    (hRead n u).2.2
  have hMask n u : HasSum (fun v => (basis _).coord u (Q (finiteWindowTransferWord window
      (labels.colors 1 v) (labels.directions 1 v) (fun _ => n) (U v)))) ((basis _).coord u (Q (x n))) := by
    obtain ⟨a, -, ha⟩ := coord_receivingProjection c L 0 u
    simpa only [Q, ha] using (hReads n u).mul_left a
  have hSym n := nativeMovingMarked_even_and_translate_of_fullReads window (I := NativeUVMarkedIndex ⊕ Unit) (labels.degree 1)
    (labels.even 1) (labels.colors 1) (labels.directions 1) U n (x n)
    (fun v u hu => hPhi _ _ _ _ u hu) (hReads n)
  exact ⟨X₀, hZero, fun n u => (hRead n u).1,
    ⟨_, labels, U, fun _ _ => Nat.zero_le _, Or.inl rfl, hBound.trans_lt ENNReal.ofReal_lt_top,
      hBound, hMask⟩, fun n => (hSym n).1, fun n => (hSym n).2⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
