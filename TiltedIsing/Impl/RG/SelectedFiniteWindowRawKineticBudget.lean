-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRawKineticMesh
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredContactBudget

/-! # Weight of an undivided kinetic read of a raw ordinary row -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The incoming weight pays for the undivided slope test of a raw row.
The same bound applies at an auxiliary period and is independent of
depth once the four stencil modes are on the receiving mask. -/
theorem NativePositionTrim.kinetic_enorm_le_of_rawMass
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (R κ : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1) (hκ : 0 < κ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < R * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (R/2) * (packet7InitialRadius D / 2 * L))]
    (hFine : Real.pi / (packet7InitialRadius D / 2 * L) ≤ R/2/2)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n,hn⟩,(1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : 0 < f) (he : Even f)
    (trim : NativePositionTrim f 0 dirs) (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] :
    let c := packet7InitialRadius D
    let T := c/2*L
    let Δ := (packet7C3Parameters D).sqrtDisc
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Δ))⁻¹ : ℝ)
    (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂U.variation) < ⊤ →
    ‖nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a β dirs U)‖ₑ ≤
      ENNReal.ofReal Δ * (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
        nativeJetMass T κ 1 R R dirs U := by
  intro c T Δ a hU
  let geom := nativePositionTrimGeometryT T R hR
  let l := nativePositionKineticLabel true 1
  let M := nativeJetMass T κ 1 R R dirs U
  let A := nativePositionContactAmplitude trim geom β 1 U l
  let K := nativeKineticTestTwo c L (nativeSuccessorPairedJetWord c L T a β dirs U)
  have hT : 0 < T := Fact.out
  have hΔ : 0 ≤ Δ := (packet7C3Parameters D).sqrtDisc_pos.le
  have hMesh : 2 * Real.pi / (T * (R/2)) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos hT (half_pos hR))).mpr
    have h := (div_le_iff₀ hT).mp (show Real.pi / T ≤ R/2/2 from hFine)
    linarith
  have hHalf : nativeJetMass T κ 1 (R/2) R dirs U ≤ 4 * M := by
    apply (nativeJetMass_pretrim_le_engineering he dirs T κ 1 R zero_le_one hR U).trans
    have hSqrt : Real.sqrt (1/2) ≤ 1 := (Real.sqrt_le_sqrt (by norm_num)).trans_eq Real.sqrt_one
    have hfBound : (1 * Real.sqrt (1/2) * Real.sqrt R)^f ≤ (Real.sqrt R)^f := by
      apply pow_le_pow_left₀ (by positivity)
      rw [one_mul]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg R) hSqrt
    refine (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hfBound (by positivity))) le_rfl)).trans_eq ?_
    let x := Real.sqrt R ^ f * R ^ ordinaryJetOrder dirs
    have hx : ENNReal.ofReal (4/R^2) * ENNReal.ofReal x =
        (4 : ℝ≥0∞) * ENNReal.ofReal (x/R^2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring
    simp only [M, nativeJetMass, one_pow, one_mul, add_zero, ← mul_assoc]
    rw [hx]
  have hErr : ‖K - (Δ : ℂ) * (Complex.I * A)‖ₑ ≤
      (ENNReal.ofReal Δ * (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ))) * M := by
    have h := trim.kinetic_sub_contact_enorm_le D hL j R κ hR hκ hFine hMode hf β U hU
    have hScale : ENNReal.ofReal (Δ * (2 * Real.pi / (T * (R/2)))) ≤ ENNReal.ofReal Δ :=
      ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hMesh hΔ).trans_eq (mul_one Δ))
    calc
      _ ≤ _ := h
      _ ≤ (ENNReal.ofReal Δ * (8 * ENNReal.ofReal (nativePositionTorusTrimCost κ))) * (4 * M) :=
        mul_le_mul' (mul_le_mul' hScale le_rfl) hHalf
      _ = _ := by ring
  have hAmp : ‖A‖ₑ ≤ 96 * M := by
    let w := nativeJetContactWeight 0 1 (R/2) (nativePositionLocalWordLabels.directions 0 l)
    have hw : 1 ≤ ENNReal.ofReal w := by
      have hOrder : ordinaryJetOrder (nativePositionLocalWordLabels.directions 0 l) = 1 := by
        change ordinaryJetOrder (nativePositionQuadraticContactDirs (some (1,1))) = 1
        simp [ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      unfold w nativeJetContactWeight
      rw [hOrder]
      change 1 ≤ max 0 (1^2 * Real.sqrt (R/2)^2 * (R/2)^(1+0 : ℕ) / (R/2)^2)
      rw [Real.sq_sqrt (half_pos hR).le]
      refine le_max_of_le_right ?_
      simp only [one_pow, one_mul, add_zero, pow_one]
      rw [← pow_two, div_self (pow_ne_zero _ (half_pos hR).ne')]
    have h := nativePositionOrdinaryContact_weighted_half_le trim T κ 1 R hR hR₁ hκ
      one_pos β 1 U l
    simp only [inv_one, enorm_one, one_pow, mul_one] at h
    have hRead : ‖A‖ₑ ≤ ENNReal.ofReal w * ‖A‖ₑ := by
      simpa only [one_mul] using mul_le_mul' hw (le_refl ‖A‖ₑ)
    exact (hRead.trans h).trans_eq (by
      simp only [M, nativeJetMass_zeroSources]
      norm_num)
  calc
    ‖K‖ₑ ≤ ‖K - (Δ : ℂ) * (Complex.I * A)‖ₑ + ‖(Δ : ℂ) * (Complex.I * A)‖ₑ := by
      conv_lhs => rw [← sub_add_cancel K ((Δ : ℂ) * (Complex.I * A))]
      exact enorm_add_le _ _
    _ ≤ (ENNReal.ofReal Δ * (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ))) * M +
        ENNReal.ofReal Δ * (96 * M) := by
      refine add_le_add hErr ?_
      have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
      rw [enorm_mul, enorm_mul, hI, one_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hΔ]
      exact mul_le_mul' le_rfl hAmp
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
