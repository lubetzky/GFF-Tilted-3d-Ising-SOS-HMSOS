-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVWordRead
public import TiltedIsing.Impl.RG.DensityTransferUnitWord
public import TiltedIsing.Impl.RG.DensityTransferSeedTrimMass
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.FreeRun

/-! # Activity-linear UV birth of the moving first column -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The moving initial column combines the positive UV orders with the
activity-linear atom left by the common zero-transfer subtraction. The
signed cutoff read and mass use the same measures for every transfer. -/
theorem selectedNativeUVTransfer_initialWords_mass_and_limit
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
      let α := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * (nativeDivisor D g 0)⁻¹ -
        nativeFiniteDensity D g w L 0
      let labels := nativeInitialColumnLabels (decide (w = 1))
      ∃ μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ,
        let U := nativeInitialColumnWords (decide (w = 1)) μ (α * nativeSourceUnitAtomAmplitude D g 0)
        nativeJetFamilyMass (labels.degree 1) T κ ρ 1 1 (labels.directions 1) U ≤ ENNReal.ofReal (C*‖g‖) ∧
        ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))), 2 ≤ u.card → Even u.card →
          let read (l : NativeUVMarkedIndex ⊕ Unit) := (basis _).coord u
            (finiteWindowTransferWord window (labels.colors 1 l) (labels.directions 1 l) (fun _ => n) (U l))
          let cutoff (N : ℤ) := (basis _).coord u
            (nativeUVCalibratedTransferInsertion D g w L N n -
              nativeFiniteDensity D g w L 0 • nativeSourceUnitAtTransfer D g w L 0 n)
          ∃ v, HasSum read v ∧ Tendsto cutoff atTop (𝓝 v) := by
  classical
  obtain ⟨κ, hκ, hUV⟩ := selectedNativeUVTransfer_positiveOrders_hasSum_words P
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨d₁, C₁, hd₁, hC₁, hRows⟩ := hUV ρ hρ
  obtain ⟨d₂, C₂, hd₂, hC₂, hAtom⟩ :=
    selectedNativeUVTransfer_trimAtom_mass P κ ρ (zero_lt_one.trans_le hρ)
  obtain ⟨d₃, hd₃, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  refine ⟨min d₁ (min d₂ d₃), C₁+C₂, lt_min hd₁ (lt_min hd₂ hd₃), add_pos hC₁ hC₂, ?_⟩
  intro i D c
  filter_upwards [hRows i, hAtom i] with L hRowsL hAtomL
  intro hL g hg w T window hT hRT α labels
  have hg₁ := ball_subset_ball (min_le_left ..) hg
  have hg₂ := ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg
  have hg₃ := ball_subset_ball ((min_le_right ..).trans (min_le_right ..)) hg
  obtain ⟨μ, hMass, hLim⟩ := hRowsL hL g hg₁ w
  refine ⟨μ, ?_⟩
  intro U
  constructor
  · let M (l : NativeUVMarkedIndex ⊕ Unit) :=
      nativeJetMass T κ ρ 1 1 (labels.directions 1 l) (U l)
    change (∑' l, M l) ≤ _
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      tsum_eq_single () (fun v hv => (hv (Subsingleton.elim v ())).elim), add_mul,
      ENNReal.ofReal_add (mul_nonneg hC₁.le (norm_nonneg _)) (mul_nonneg hC₂.le (norm_nonneg _))]
    exact add_le_add hMass (hAtomL g hg₂ w)
  · intro n u hu he read cutoff
    obtain ⟨v, hv, hV⟩ := hLim n u hu he
    let unit := nativeSourceUnitAtTransfer D g w L 0 n
    let atom := (basis _).coord u (α • unit)
    have hAtomRead : read (.inr ()) = atom :=
      congrArg ((basis _).coord u) (finiteWindowTransferWord_nativeSourceUnitAtom window g w 0 n α)
    have hSumAtom : HasSum (fun l : Unit => read (.inr l)) atom := by
      rw [← hAtomRead]
      exact hasSum_unique _
    refine ⟨v + atom, HasSum.sum hv hSumAtom, ?_⟩
    have hz : nativeDivisor D g 0 ≠ 0 := (hGuard i w g hg₃).1
    have hFree : nativeSourceUnitAtTransfer D 0 w L 0 n = (nativeDivisor D g 0)⁻¹ • unit := by
      simp only [unit, nativeSourceUnitAtTransfer, nativeDivisor_zero_coupling, one_mul,
        smul_smul, ← mul_assoc, inv_mul_cancel₀ hz]
    refine (hV.add tendsto_const_nhds).congr' (Eventually.of_forall fun N => ?_)
    change (basis (irDim c L)).coord u (nativeUVCalibratedTransferInsertion D g w L N n -
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ • nativeSourceUnitAtTransfer D 0 w L 0 n) +
      atom = cutoff N
    rw [hFree]
    simp only [cutoff, atom, unit, map_sub, map_smul, smul_eq_mul, α]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
