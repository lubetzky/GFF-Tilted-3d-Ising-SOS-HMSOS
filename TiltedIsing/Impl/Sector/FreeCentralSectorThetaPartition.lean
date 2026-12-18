-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaPhases
public import TiltedIsing.Impl.Sector.FreeCentralSectorFourTerms

import TiltedIsing.Impl.Sector.FreeCentralSectorThetaGaussian
import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianPeriod
import TiltedIsing.Impl.Sector.FreeCentralSectorNodePhases

/-! # The theta finite-size factor in winding coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped Matrix

noncomputable section

private def bitSign (i : Fin 2) : Circle := if i = 0 then 1 else -1

private theorem exp_bit (i : Fin 2) :
    Circle.exp (2 * Real.pi * ((i.1 : ℝ) / 2)) = bitSign i := by
  fin_cases i
  · norm_num [bitSign]
  · apply Circle.coe_injective
    norm_num [bitSign]
    rw [show (2 * (Real.pi : ℂ) * (1 / 2) * Complex.I) = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I

private theorem parityTwist_mul (q i : TorusParityClass) :
    freeSectorParityTwist (q + i) = freeSectorParityTwist q * freeSectorParityTwist i := by
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨i₁, i₂⟩ := i
  have h (x y : Fin 2) : bitSign (x + y) = bitSign x * bitSign y := by
    fin_cases x <;> fin_cases y <;>
      simp [bitSign, show ((1 : Fin 2) + 1) = 0 from rfl]
  exact Prod.ext (h q₁ i₁) (h q₂ i₂)

private theorem parityTwist_selfInv (i : TorusParityClass) :
    (freeSectorParityTwist i)⁻¹ = freeSectorParityTwist i := by
  have h (x : Fin 2) : (bitSign x)⁻¹ = bitSign x := by
    fin_cases x <;> simp [bitSign]
  exact Prod.ext (h i.1) (h i.2)

private theorem negativeTwist_in_parity (T : RGTorusShape) :
    ∃ q : TorusParityClass, freeSectorParityTwist q = freeSectorNegativeTwist T := by
  have h : (freeSectorNegativeTwist T)⁻¹ = freeSectorNegativeTwist T := by
    change (freeSectorPeriodCharacter T (freeSectorParityTwist (1, 1)))⁻¹ = _
    rw [← freeSectorPeriodHom_apply, ← map_inv, parityTwist_selfInv, freeSectorPeriodHom_apply]
    rfl
  rcases freeSectorCircle_inv_eq_self_cases _ (congrArg Prod.fst h) with h₁ | h₁ <;>
    rcases freeSectorCircle_inv_eq_self_cases _ (congrArg Prod.snd h) with h₂ | h₂
  · exact ⟨(0, 0), Prod.ext h₁.symm h₂.symm⟩
  · exact ⟨(0, 1), Prod.ext h₁.symm h₂.symm⟩
  · exact ⟨(1, 0), Prod.ext h₁.symm h₂.symm⟩
  · exact ⟨(1, 1), Prod.ext h₁.symm h₂.symm⟩

private theorem sum_thetaProducts_eq_realPhase (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    let σ := ((T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c) / freeSectorVolume T
    let m := freeSectorCenter T ρ
    (∑ i : TorusParityClass, freeSectorThetaProduct T ρ (freeSectorParityTwist i)) =
      ∑ i : TorusParityClass, freeSectorThetaRealPhase
        (-(σ * m.2) / 2 + (i.1.1 : ℝ) / 2) (σ * m.1 / 2 + (i.2.1 : ℝ) / 2)
          (freeSectorConformalShape T ρ) ^ 2 := by
  let σ := ((T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c) / freeSectorVolume T
  let m := freeSectorCenter T ρ
  let z := freeSectorMomentumCharacter T (freeFermiMomentum ρ)
  obtain ⟨q, hq⟩ := negativeTwist_in_parity T
  let e : TorusParityClass ≃ TorusParityClass := Equiv.addLeft ((1, 1) + q)
  have hz : z / freeSectorNegativeTwist T =
      (Circle.exp (Real.pi * σ * m.2), Circle.exp (-Real.pi * σ * m.1)) :=
    freeSectorNodeCharacter_div_negativeTwist T ρ
  change _ = ∑ i : TorusParityClass, freeSectorThetaRealPhase
    (-(σ * m.2) / 2 + (i.1.1 : ℝ) / 2) (σ * m.1 / 2 + (i.2.1 : ℝ) / 2)
      (freeSectorConformalShape T ρ) ^ 2
  rw [← e.sum_comp (fun i => freeSectorThetaProduct T ρ (freeSectorParityTwist i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [freeSectorThetaProduct_eq_sq_of_selfInv T ρ _ (parityTwist_selfInv (e i))]
  have he : freeSectorParityTwist (e i) / z =
      freeSectorParityTwist (1, 1) * (freeSectorParityTwist i / (z / freeSectorNegativeTwist T)) := by
    change freeSectorParityTwist (((1, 1) + q) + i) / z = _
    rw [parityTwist_mul, parityTwist_mul, hq]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ac_rfl
  rw [show freeSectorMomentumCharacter T (freeFermiMomentum ρ) = z from rfl, he, hz]
  congr 1
  apply freeSectorThetaCorrection_eq_realPhase
  · change Circle.exp (2 * Real.pi * (-(σ * m.2) / 2 + (i.1.1 : ℝ) / 2)) =
      -((-1 : Circle) * (bitSign i.1 / Circle.exp (Real.pi * σ * m.2)))
    rw [neg_one_mul, neg_neg, ← exp_bit, ← Circle.exp_sub]
    congr 1
    ring
  · change Circle.exp (2 * Real.pi * (σ * m.1 / 2 + (i.2.1 : ℝ) / 2)) =
      -((-1 : Circle) * (bitSign i.2 / Circle.exp (-Real.pi * σ * m.1)))
    rw [neg_one_mul, neg_neg, ← exp_bit, ← Circle.exp_sub]
    congr 1
    ring

private def signEquiv (s : ℤ) (hs : s = 1 ∨ s = -1) : ℤ ≃ ℤ where
  toFun j := s * j
  invFun j := s * j
  left_inv j := by rcases hs with rfl | rfl <;> simp
  right_inv j := by rcases hs with rfl | rfl <;> simp

private theorem thetaGaussian_reindex (τ : ℂ) (m : ℝ × ℝ)
    (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∑' k : ℤ, ∑' l : ℤ,
      Real.exp (-(Real.pi / 2) * (τ.im * ((k : ℝ) - (s : ℝ) * m.2) ^ 2 +
        ((l : ℝ) + (s : ℝ) * m.1 - τ.re * ((k : ℝ) - (s : ℝ) * m.2)) ^ 2 / τ.im))) =
    ∑' k : ℤ, ∑' l : ℤ,
      Real.exp (-(Real.pi / 2) * (τ.im * ((k : ℝ) - m.2) ^ 2 +
        ((l : ℝ) - m.1 + τ.re * ((k : ℝ) - m.2)) ^ 2 / τ.im)) := by
  let f (k l : ℤ) := Real.exp (-(Real.pi / 2) * (τ.im * ((k : ℝ) - (s : ℝ) * m.2) ^ 2 +
    ((l : ℝ) + (s : ℝ) * m.1 - τ.re * ((k : ℝ) - (s : ℝ) * m.2)) ^ 2 / τ.im))
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> simp [h]
  change (∑' k : ℤ, ∑' l : ℤ, f k l) = _
  rw [← (signEquiv s hs).tsum_eq (fun k => ∑' l : ℤ, f k l)]
  refine tsum_congr fun k => ?_
  rw [← (signEquiv (-s) hs').tsum_eq (f (signEquiv s hs k))]
  refine tsum_congr fun l => ?_
  dsimp [f, signEquiv]
  push_cast
  congr 1
  rcases hs with h | h <;> rw [h] <;> push_cast <;> ring

/-- The positive theta Gaussian in the project period coordinates,
evaluated at an arbitrary real center. -/
def freeSectorShiftedGaussianSum (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (m : ℝ × ℝ) : ℝ :=
  ∑' k : ℤ, ∑' l : ℤ,
    let x : Fin 2 → ℝ := ![(l : ℝ) - m.1, (k : ℝ) - m.2]
    Real.exp (-(x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x)) / 2)

private theorem conformalGaussian_eq_shifted (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (m : ℝ × ℝ) :
    let τ := freeSectorConformalShape T ρ
    (∑' k : ℤ, ∑' l : ℤ, Real.exp (-(Real.pi / 2) * (τ.im * ((k : ℝ) - m.2) ^ 2 +
      ((l : ℝ) - m.1 + τ.re * ((k : ℝ) - m.2)) ^ 2 / τ.im))) =
      freeSectorShiftedGaussianSum T ρ m := by
  unfold freeSectorShiftedGaussianSum
  refine tsum_congr fun k => tsum_congr fun l => ?_
  dsimp only
  rw [freeSectorPrecision_quadratic_eq_conformal]
  congr 1
  ring

/-- The finite-size correction as a continuous function of the conformal
shape and real winding center, expressed through four theta squares. -/
def freeSectorThetaGaussianFactor (τ : ℂ) (m : ℝ × ℝ) : ℝ :=
  (∑ i : TorusParityClass, freeSectorThetaRealPhase
    (-m.2 / 2 + (i.1.1 : ℝ) / 2) (m.1 / 2 + (i.2.1 : ℝ) / 2) τ ^ 2) / 2

/-- The continuous phase expression is the normalized lattice Gaussian
at any real winding center. -/
theorem freeSectorThetaGaussianFactor_eq (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (m : ℝ × ℝ) :
    let τ := freeSectorConformalShape T ρ
    freeSectorThetaGaussianFactor τ m =
      freeSectorShiftedGaussianSum T ρ m / (‖ModularForm.eta τ‖ ^ 2 * Real.sqrt (2 * τ.im)) := by
  let τ := freeSectorConformalShape T ρ
  change freeSectorThetaGaussianFactor τ m = _
  rw [freeSectorThetaGaussianFactor,
    sum_freeSectorThetaRealPhase_sq _ _ (freeSectorConformalShape_im_pos T ρ)]
  congr 1
  have ha : 2 * (-m.2 / 2) = -m.2 := by ring
  have hb : 2 * (m.1 / 2) = m.1 := by ring
  have h := thetaGaussian_reindex τ m 1 (Or.inl rfl)
  simp only [Int.cast_one, one_mul] at h
  simp only [ha, hb, ← sub_eq_add_neg]
  exact h.trans (conformalGaussian_eq_shifted T ρ m)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`].
At every liquid density, including after a tilt, the sum of the four
theta products has the shifted Gaussian factor with the actual winding
center and precision. This holds for either period ordering. -/
theorem freeSectorThetaPartition_eq_shiftedGaussian (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    (∑ i : TorusParityClass, freeSectorThetaProduct T ρ (freeSectorParityTwist i)) / 2 =
      freeSectorShiftedGaussianSum T ρ (freeSectorCenter T ρ) /
        (‖ModularForm.eta (freeSectorConformalShape T ρ)‖ ^ 2 *
          Real.sqrt (2 * (freeSectorConformalShape T ρ).im)) := by
  let τ := freeSectorConformalShape T ρ
  let D := (T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c
  let σ := D / freeSectorVolume T
  let m := freeSectorCenter T ρ
  have hV : freeSectorVolume T ≠ 0 := by
    let : Nonempty (RGTorusBlackVertex T) := ⟨⟨(0, true), rfl⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have habs : freeSectorVolume T = |D| := freeSectorVolume_eq_abs_det T
  have hD : D ≠ 0 := fun h => hV (by simp [habs, h])
  have hs : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ σ = (s : ℝ) := by
    rcases le_or_gt 0 D with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      simp [σ, habs, abs_of_nonneg h, hD]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp [σ, habs, abs_of_neg h, hD]
  obtain ⟨s, hs, hσ⟩ := hs
  have hphase := sum_thetaProducts_eq_realPhase T ρ
  change _ = (∑ i : TorusParityClass, freeSectorThetaRealPhase
    (-(σ * m.2) / 2 + (i.1.1 : ℝ) / 2) (σ * m.1 / 2 + (i.2.1 : ℝ) / 2) τ ^ 2) at hphase
  rw [hphase, sum_freeSectorThetaRealPhase_sq _ _ (freeSectorConformalShape_im_pos T ρ)]
  congr 1
  have ha : 2 * (-(σ * m.2) / 2) = -((s : ℝ) * m.2) := by rw [hσ]; ring
  have hb : 2 * (σ * m.1 / 2) = (s : ℝ) * m.1 := by rw [hσ]; ring
  simp_rw [ha, hb, ← sub_eq_add_neg]
  rw [thetaGaussian_reindex τ m s hs]
  exact conformalGaussian_eq_shifted T ρ m

end

end TiltedIsing.Impl.RG

end
