-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInitialSymmetry
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.Reference.SquareChartSourceDegree

/-! # Signed decomposition of the actual incoming marked word -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The actual incoming marked potential is the sum of the initial
remainder, the earlier signed birth remainders and the current local
source, all calibrated with the same initial density. -/
theorem routeB_nativeIncomingMarked_eq_signed_birth_rows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (hq : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0) :
    let P := packet7C3Parameters D
    let R := packet7InitialRadius D
    let q := nativeFiniteDensity D g w L
    gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g w w j L =
      (packet7C3ComplexOutgoingDensity D g 0 w) •
        ((nativeInitialIterate D g w L j +
          ∑ t ∈ Finset.range j, q t • nativeBirthIterate D g w L j t) +
          q j • nativeSourceUnit D g w L j) := by
  intro P R q
  let X := nativeCalibratedInsertion D g w L
  let T := nativeReceivingTransfer D g L
  have hStep (k : ℕ) : X (k+1) = T k (X k) := by
    dsimp only [X, T, nativeCalibratedInsertion, nativeReceivingTransfer]
    rw [nativeSourcePotential_succ_eq_transfer, map_smul]
  have hBirth := source_eq_signed_birth_rows T (nativeOutgoingProbe D g w L)
    (nativeSourceUnit D g w L) X hStep j
  change X j = (nativeInitialIterate D g w L j +
    ∑ t ∈ Finset.range j, q t • nativeBirthIterate D g w L j t) +
    q j • nativeSourceUnit D g w L j at hBirth
  rw [← hBirth]
  simp only [X, nativeCalibratedInsertion, smul_smul, mul_inv_cancel₀ hq, one_smul, P, R]

/-- The density at a birth scale may vary with the volume. Weighting a
marked column by this density preserves its incoming comparison with
the plane column weighted by the limiting density. -/
theorem routeB_nativeColumnMass_tendsto_of_amplitude_limit
    {ι I : Type*} {l : Filter ι} {m : ℕ}
    (f : I → ℕ) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (T : ι → ℝ) (κ ρ R : ℝ) (hκ : 0 ≤ κ)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
    (U : ι → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (a : ι → ℂ) (b : ℂ) (ha : Tendsto a l (𝓝 b))
    (hV : nativeJetPlaneFamilyMass f κ ρ R R dirs V < ⊤)
    (hUV : Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L - V)) l (𝓝 0)) :
    nativeJetPlaneFamilyMass f κ ρ R R dirs (b • V) < ⊤ ∧
      Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ R R dirs
        (a L • U L - b • V)) l (𝓝 0) := by
  let M (L : ι) (Y : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) := nativeJetFamilyMassAt f (T L) κ ρ R R dirs Y
  have hSmul (L : ι) (z : ℂ)
      (Y : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) : M L (z • Y) = ‖z‖ₑ * M L Y := by
    simp only [M, nativeJetFamilyMassAt]
    split
    · rename_i hp
      have : Fact (0 < R * T L) := ⟨hp⟩
      change (∑' i, nativeJetMass (T L) κ ρ R R (dirs i) (z • Y i)) =
        ‖z‖ₑ * ∑' i, nativeJetMass (T L) κ ρ R R (dirs i) (Y i)
      simp only [nativeJetMass_smul_eq, ENNReal.tsum_mul_left]
    · rw [mul_zero]
  have hSub (L : ι)
      (Y Z : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) : M L (Y-Z) ≤ M L Y + M L Z := by
    simp only [M, nativeJetFamilyMassAt]
    split
    · rename_i hp
      have : Fact (0 < R * T L) := ⟨hp⟩
      simpa only [sub_zero, zero_sub, nativeJetFamilyMass, nativeJetMass, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply,
        VectorMeasure.variation_neg] using
        nativeJetFamilyMass_sub_le f (T L) κ ρ R R dirs Y 0 Z
    · rw [zero_add]
  have hPlane : nativeJetPlaneFamilyMass f κ ρ R R dirs (b • V) =
      ‖b‖ₑ * nativeJetPlaneFamilyMass f κ ρ R R dirs V := by
    simp only [nativeJetPlaneFamilyMass, Pi.smul_apply, VectorMeasure.variation_smul,
      lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, enorm_eq_nnnorm, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    ac_rfl
  refine ⟨hPlane.trans_lt (ENNReal.mul_lt_top enorm_lt_top hV), ?_⟩
  have hOne := ENNReal.Tendsto.mul ha.enorm (Or.inr ENNReal.zero_ne_top) hUV
    (Or.inr (ne_of_lt (enorm_lt_top (x := b))))
  have hTwo := ENNReal.Tendsto.mul_const ((tendsto_const_nhds (x := b)).sub ha).enorm
    (Or.inr hV.ne)
  have hBound : Tendsto (fun L => ‖a L‖ₑ * M L (U L - V) +
      ‖b - a L‖ₑ * nativeJetPlaneFamilyMass f κ ρ R R dirs V) l (𝓝 0) := by
    simpa only [sub_self, enorm_zero, zero_mul, mul_zero, zero_add, M] using hOne.add hTwo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound
    (fun _ => bot_le) (fun L => ?_)
  change M L (a L • U L - b • V) ≤ _
  rw [show a L • U L - b • V = a L • (U L - V) - (b - a L) • V by
    rw [smul_sub, sub_smul, sub_sub_sub_cancel_right]]
  refine (hSub L _ _).trans ?_
  rw [hSmul, hSmul]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (nativeJetFamilyMassAt_le_plane
    f hSlots (T L) κ ρ R R hκ dirs V))

end TiltedIsing.Impl.Reference.Packet7R1
