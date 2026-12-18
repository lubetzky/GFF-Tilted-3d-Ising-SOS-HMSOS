-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedUVTransferMass
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVWords
public import TiltedIsing.Impl.RG.DensityTransferUnit
import TiltedIsing.Impl.RG.DensityTransferFreeSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # Signed transfer words of the positive UV orders -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The selected UV correction after removing the local free unit has
the signed receiving word sum on the positive even coordinates. Both
the bound and the cutoff limit use the same transfer-independent measures. -/
theorem selectedNativeUVTransfer_positiveOrders_hasSum_words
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
      ∃ μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ,
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
          (fun _ _ => []) μ ≤ ENNReal.ofReal (C*‖g‖) ∧
        ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))), 2 ≤ u.card → Even u.card →
          let read (l : NativeUVMarkedIndex) := (basis _).coord u
            (finiteWindowTransferWord window l.2.2 (fun _ => []) (fun _ => n) (μ l))
          let cutoff (N : ℤ) := (basis _).coord u
            (nativeUVCalibratedTransferInsertion D g w L N n -
              (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ • nativeSourceUnitAtTransfer D 0 w L 0 n)
          ∃ v, HasSum read v ∧ Tendsto cutoff atTop (𝓝 v) := by
  classical
  obtain ⟨κ, hκ, hUV⟩ := selectedNativeUVTransfer_positiveOrders_mass_and_limit P
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ
  obtain ⟨d, C, hd, hC, hRows⟩ := hUV ρ hρ
  refine ⟨d, C, hd, hC, ?_⟩
  intro i D c
  filter_upwards [hRows i] with L hRowsL
  intro hL g hg w T window hT hRT
  obtain ⟨μ, hMass, hLim⟩ := hRowsL g hg w
  refine ⟨μ, hMass, ?_⟩
  intro n u hu he read cutoff
  let f := (⟨u.card, hu, he⟩ : {f : ℕ // 2 ≤ f ∧ Even f})
  let hμ (l : NativeUVMarkedIndex) : IsFiniteMeasure (μ l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ 1 1 hκ.le
      (zero_lt_one.trans_le hρ) zero_lt_one (zero_lt_two.trans_le l.1.property.1) (fun _ => []) (μ l)
      ((ENNReal.le_tsum l).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
  have hU : u.Nonempty := Finset.card_pos.mp (zero_lt_two.trans_le hu)
  obtain ⟨E, hE, hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass window
    (fun l : NativeUVMarkedIndex => l.1.val) κ ρ 1 1 hκ.le (zero_lt_one.trans_le hρ) zero_lt_one
    u hU (fun l => l.2.2) (fun _ _ => []) (fun _ _ => Nat.zero_le _) μ
    (hMass.trans_lt ENNReal.ofReal_lt_top)
  have hAbs : Summable (fun l => ‖read l‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp
      ((ENNReal.tsum_le_tsum (hBound (fun _ => n))).trans_lt hE).ne
  have hTsum : (∑' l, read l) = ∑' r : ℕ, ∑ β : Fin u.card → Bool × Bool, read ⟨f,r,β⟩ := by
    rw [hAbs.of_norm.tsum_sigma, tsum_eq_single f]
    · rw [Summable.tsum_prod', tsum_congr]
      · intro r
        rw [tsum_fintype]
      · exact hAbs.of_norm.comp_injective (fun _ _ heq => (Sigma.mk.inj heq).2.eq)
      · intro _
        exact Summable.of_finite
    · intro f' hf'
      have hz (l : ℕ × (Fin f'.val → Bool × Bool)) : read ⟨f',l⟩ = 0 :=
        finiteWindowTransferWord_coord_eq_zero_of_card_ne window l.2 (fun _ => []) (fun _ => n)
          (μ ⟨f',l⟩) u (fun h => hf' (Subtype.ext h.symm))
      simp only [hz, tsum_zero]
  refine ⟨∑' l, read l, hAbs.of_norm.hasSum, ?_⟩
  rw [hTsum]
  have h := (hLim n u ⟨hu,he⟩).2
  dsimp only at h
  have hRead (r : ℕ) (β : Fin u.card → Bool × Bool) :
      (∫ᵛ y, packet7C3WardRetainedTest c L T
        (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹ u β
        (fun _ : Fin 1 => packet7C3WardSpatialProfile T {n} (fun p => if p = n then 1 else 0)) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ ⟨f,r,β⟩)]) =
          read ⟨f,r,β⟩ := by
    have hProfile : packet7C3WardSpatialProfile T {n} (fun p => if p = n then 1 else 0) =
        packet7C3WardSpatialProfile T {n} (fun _ => 1) := by
      funext x
      simp [packet7C3WardSpatialProfile]
    rw [hProfile]
    simpa only [Finset.prod_const_one, one_mul, read] using
      finiteWindowTransferUV_singletonPair_eq_word window u β (fun _ : Fin 1 => n) (fun _ => 1) (μ ⟨f,r,β⟩)
  have hN : ∀ᶠ N : ℤ in atTop, c ≤ (2 : ℝ)^N := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
    filter_upwards [eventually_ge_atTop (k : ℤ)] with N hN
    rw [← zpow_natCast] at hk
    exact hk.le.trans (zpow_le_zpow_right₀ (by norm_num) hN)
  have hCut : (fun N : ℤ => (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n) -
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
        nativeUVRawOrder D g L N 0 (fun _ : Fin 1 => w) (fun _ p => if p = n then 1 else 0) u)
      =ᶠ[atTop] cutoff := by
    filter_upwards [hN] with N hN
    rw [nativeUVRawOrder_zero_eq_transfer_unit D g w hL hN n u hU]
    simp only [cutoff, map_sub, map_smul, smul_eq_mul, c]
  convert h.congr' hCut using 1
  congr 1
  exact tsum_congr fun r => Finset.sum_congr rfl fun β _ => (hRead r β).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
