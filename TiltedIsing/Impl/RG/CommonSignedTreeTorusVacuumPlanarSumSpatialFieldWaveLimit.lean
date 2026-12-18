-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveJet
import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import Mathlib.Tactic

/-! # The outgoing plane wave of the finite spatial inverse -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Topology Matrix

private theorem vacuumPlanarSpatial_reflectResolvent
    (a b v : (ℤ × ℤ) → ℂ)
    (hv : ∀ x, v x = b x - ∑' y, a (x-y) * v y) (x : ℤ × ℤ) :
    v (-x) = b (-x) - ∑' y, a (y-x) * v (-y) := by
  have hsum : (∑' y, a (-x-y) * v y) = ∑' y, a (y-x) * v (-y) := by
    calc
      _ = ∑' y, a (-x-(-y)) * v (-y) :=
        ((Equiv.neg (ℤ × ℤ)).tsum_eq (fun y => a (-x-y) * v y)).symm
      _ = _ := by
        apply tsum_congr
        intro y
        rw [sub_neg_eq_add, add_comm (-x) y, ← sub_eq_add_neg]
  exact (hv (-x)).trans (congrArg (b (-x) - ·) hsum)

private theorem vacuumPlanarSpatial_waveResolvent
    (A : ℝ × ℝ → ℂ) (hA : Continuous A)
    (hseam : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart A x = 0)
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi)
    (r : ℝ) (hr₁ : r < 1) :
    let a (x : ℤ × ℤ) := shellInverseFourierInterpolation A (rgIntegerDisplacement x)
    let b (x : ℤ × ℤ) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    Summable (fun x => ‖a x‖) → (∑' x, ‖a x‖) ≤ r →
    let v (x : ℤ × ℤ) := (1 + A q)⁻¹ * b x
    ‖A q‖ ≤ r ∧ ∀ x, v x = b x - ∑' y, a (x-y) * v y := by
  intro a b ha hmass v
  let c (x : ℤ × ℤ) :=
    Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
  have hc (x : ℤ × ℤ) : ‖c x‖ = 1 := by
    simp [c, Complex.norm_exp, Complex.mul_re]
  have hs := infraredSymbol_lattice_fourier A hA hseam ha.of_norm q hq
  change (∑' y, a y * c y) = A q at hs
  have hnorm : ‖A q‖ ≤ r := by
    rw [← hs]
    have hn : Summable (fun y => ‖a y * c y‖) := by
      simpa only [norm_mul, hc, mul_one] using ha
    exact (norm_tsum_le_tsum_norm hn).trans (by simpa only [norm_mul, hc, mul_one] using hmass)
  have hden : 1 + A q ≠ 0 := by
    intro h
    have he : A q = -1 := by linear_combination h
    have : (1 : ℝ) ≤ r := by simpa only [he, norm_neg, norm_one] using hnorm
    exact (not_le_of_gt hr₁) this
  have hshift (x y : ℤ × ℤ) : b (x-y) = c y * b x := by
    have hPair : momentumPairing q (rgIntegerDisplacement (x-y)) =
        momentumPairing q (rgIntegerDisplacement x) - momentumPairing q (rgIntegerDisplacement y) := by
      simp only [momentumPairing, rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
      ring
    dsimp only [b, c]
    rw [← Complex.exp_add, hPair]
    congr 1
    push_cast
    ring
  let shift (x : ℤ × ℤ) := (Equiv.neg (ℤ × ℤ)).trans (Equiv.addLeft x)
  have hv (x : ℤ × ℤ) : v x = b x - ∑' y, a (x-y) * v y := by
    have hconv : (∑' y, a (x-y) * v y) = A q * v x := by
      have he := (shift x).tsum_eq (fun y => a (x-y) * v y)
      rw [← he, ← hs, ← tsum_mul_right]
      apply tsum_congr
      intro y
      simp only [shift, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft,
        ← sub_eq_add_neg, sub_sub_cancel, v, hshift]
      ring
    rw [hconv]
    have hsolve : (1 + A q) * v x = b x := by
      change (1 + A q) * ((1 + A q)⁻¹ * b x) = b x
      rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
    linear_combination hsolve
  exact ⟨hnorm, hv⟩

private theorem vacuumPlanarSpatial_transposedInverse
    (a b v : (ℤ × ℤ) → ℂ) {r M : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (hM : 0 ≤ M)
    (ha : Summable (fun x => ‖a x‖)) (hmass : (∑' x, ‖a x‖) ≤ r)
    (hb : ∀ x, ‖b x‖ ≤ M) (hvB : ∀ x, ‖v x‖ ≤ M)
    (hv : ∀ x, v x = b x - ∑' y, a (x-y) * v y) :
    let C (V : Finset (ℤ × ℤ)) : Matrix V V ℂ := fun i j => a (i.val-j.val)
    ∀ x, Tendsto (fun V : Finset (ℤ × ℤ) =>
      if hx : x ∈ V then
        ((1 + (C V).transpose)⁻¹ *ᵥ (fun y : V => b (-y.val))) ⟨x,hx⟩
      else 0) atTop (𝓝 (v (-x))) := by
  intro C x
  have hrow (x : ℤ × ℤ) : Summable (fun y => ‖a (y-x)‖) :=
    (Equiv.addRight (-x)).summable_iff.mpr ha
  have hm (x : ℤ × ℤ) : (∑' y, ‖a (y-x)‖) ≤ r :=
    ((Equiv.addRight (-x)).tsum_eq (fun y => ‖a y‖)).trans_le hmass
  have h := vacuumPlanar_spatialInverse_tendsto_of_rowMass (fun x y => a (y-x))
    (fun x => b (-x)) (fun x => v (-x)) hr hr₁ hM hrow hm
    (fun x => hb (-x)) (fun x => hvB (-x)) (vacuumPlanarSpatial_reflectResolvent a b v hv)
  refine (h.2 x).congr' (Eventually.of_forall fun V => ?_)
  let N : Matrix V V ℂ := fun i j => a (j.val-i.val)
  have hC : (C V).transpose = N := by ext i j; rfl
  change (if hx : x ∈ V then ((1 + N)⁻¹ *ᵥ (fun y : V => b (-y.val))) ⟨x,hx⟩ else 0) =
    (if hx : x ∈ V then ((1 + (C V).transpose)⁻¹ *ᵥ (fun y : V => b (-y.val))) ⟨x,hx⟩ else 0)
  rw [hC]

/-- The spatially compressed inverse on an outgoing plane wave
converges to the reciprocal of its plane Fourier symbol. The transposed
inverse on the opposite wave gives the same reciprocal. The summable
rows of the compensator pay for both limits. -/
theorem vacuumPlanarSpatial_outgoingWave_tendsto_of_rowMass
    (A : ℝ × ℝ → ℂ) (hA : Continuous A)
    (hseam : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart A x = 0)
    (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) :
    let a (x : ℤ × ℤ) := shellInverseFourierInterpolation A (rgIntegerDisplacement x)
    let b (x : ℤ × ℤ) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    Summable (fun x => ‖a x‖) → (∑' x, ‖a x‖) ≤ r →
    let M (V : Finset (ℤ × ℤ)) : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let wav (V : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :=
      if hx : x ∈ V then ((1 + M V)⁻¹ *ᵥ (fun y : V => b y.val)) ⟨x,hx⟩ else 0
    let wavT (V : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :=
      if hx : x ∈ V then ((1 + (M V).transpose)⁻¹ *ᵥ (fun y : V => b (-y.val))) ⟨x,hx⟩ else 0
    ‖A q‖ ≤ r ∧ (∀ V, (1 + M V).det ≠ 0) ∧
    (∀ x, Tendsto (fun V : Finset (ℤ × ℤ) => wav V x) atTop (𝓝 ((1 + A q)⁻¹ * b x))) ∧
    (∀ x, Tendsto (fun V : Finset (ℤ × ℤ) => wavT V x) atTop (𝓝 ((1 + A q)⁻¹ * b (-x)))) := by
  intro a b ha hmass M wav wavT
  let v (x : ℤ × ℤ) := (1 + A q)⁻¹ * b x
  have hb (x : ℤ × ℤ) : ‖b x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hsol := vacuumPlanarSpatial_waveResolvent A hA hseam q hq r hr₁ ha hmass
  have hnorm : ‖A q‖ ≤ r := hsol.1
  have hv : ∀ x : ℤ × ℤ, v x = b x - ∑' y, a (x-y) * v y := hsol.2
  let shift (x : ℤ × ℤ) := (Equiv.neg (ℤ × ℤ)).trans (Equiv.addLeft x)
  have hrow (x : ℤ × ℤ) : Summable (fun y => ‖a (x-y)‖) :=
    (shift x).summable_iff.mpr ha
  have hm (x : ℤ × ℤ) : (∑' y, ‖a (x-y)‖) ≤ r := by
    have he := (shift x).tsum_eq (fun y => ‖a y‖)
    simpa only [shift, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addLeft, sub_eq_add_neg]
      using he.trans_le hmass
  let B := max 1 ‖(1 + A q)⁻¹‖
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hbB (x : ℤ × ℤ) : ‖b x‖ ≤ B := (hb x).trans_le (le_max_left _ _)
  have hvB (x : ℤ × ℤ) : ‖v x‖ ≤ B := by
    change ‖(1 + A q)⁻¹ * b x‖ ≤ B
    rw [norm_mul, hb, mul_one]
    exact le_max_right _ _
  have hplus := vacuumPlanar_spatialInverse_tendsto_of_rowMass (fun x y => a (x-y))
    b v hr hr₁ hB hrow hm hbB hvB hv
  refine ⟨hnorm, hplus.1, hplus.2, ?_⟩
  exact vacuumPlanarSpatial_transposedInverse a b v hr hr₁ hB ha hmass hbB hvB hv

/-- The native outgoing mask implies the outer mask at the same grid
point. The physical outer cutoff equals one on that set. -/
theorem vacuumPlanarSpatial_fieldNativeMask_subset_outer
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (j : ℕ) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let q (D : AdaptedInfraredCutoffData) :=
      finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist D) ∘ G.grid
    coefficientRgRetainedCutoffModes A j (q A) ⊆ coefficientRgRetainedCutoffModes O 0 (q O) := by
  intro A q i hi
  have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) j (q O i) ≠ 0 :=
    (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [movingNativeChart_outer_plateau O j (q O i) hn]
    exact one_ne_zero⟩

/-- The full-plane reduced denominator at a shifted grid point is
the physical absorbed jet factor, including inactive points. -/
theorem vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) (j : Fin 2) (i : Fin G.modes) :
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let P := sourceFastSetup S.family S.member
    1 + vacuumPlanarSectionDiagonal O j w q * vacuumPlanarSectionJet P w q =
      physicalTorusUVJetFactor G S O j i := by
  intro q w P
  change 1 + vacuumPlanarSectionDiagonal O j w q * vacuumPlanarSectionJet P w q =
    1 + vacuumPlanarSectionDiagonal O j w q * witnessMovingCompensatingJet P
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  by_cases h : adaptedInfraredCutoff O 0 q = 0
  · have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q = 0 := by
      by_contra hn
      exact zero_ne_one (h.symm.trans (movingNativeChart_outer_plateau O _ q hn))
    simp only [vacuumPlanarSectionDiagonal, h, hn, sub_self, Complex.ofReal_zero, zero_div, zero_mul]
  · have hpos : 0 < adaptedInfraredCutoff O 0 q :=
      lt_of_le_of_ne (infraredCutoff_value_bounds _ _).1 (Ne.symm h)
    have hχ := physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO
    have hjet := S.compensatingJet_eq_activeFlavourJet_of_chart O
      (congrFun hO.2.1) (congrFun hχ) (G.grid i) hpos
    rw [hjet]
    rfl

/-- The vacuum inverse reserves bound the emitted reciprocal at
each physical grid point. They give the two reduced section limits on
the opposite outgoing grid waves with the original jet factor. -/
theorem vacuumPlanarSpatial_fieldGridWave_tendsto_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M₀ : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    (j : Fin 2) (i : Fin G.modes) :
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let P := sourceFastSetup S.family S.member
    let A k := vacuumPlanarSectionDiagonal O j w k * vacuumPlanarSectionJet P w k
    let a (x : Pt) := shellInverseFourierInterpolation A (rgIntegerDisplacement x)
    let b (x : Pt) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let M (V : Finset Pt) : Matrix V V ℂ := fun x y => a (x.val-y.val)
    ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2 ∧
    (∀ x, Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then ((1 + M V)⁻¹ *ᵥ (fun y : V => b y.val)) ⟨x,hx⟩ else 0)
      atTop (𝓝 ((physicalTorusUVJetFactor G S O j i)⁻¹ * b x))) ∧
    (∀ x, Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then ((1 + (M V).transpose)⁻¹ *ᵥ (fun y : V => b (-y.val))) ⟨x,hx⟩ else 0)
      atTop (𝓝 ((physicalTorusUVJetFactor G S O j i)⁻¹ * b (-x)))) := by
  intro q w P A a b M
  have hA : Continuous A := (vacuumPlanarSpatial_sectionDiagonal_continuous O j w).mul
    (vacuumPlanarSpatial_sectionJet_continuous P w)
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart A x = 0 := by
    obtain ⟨k,hk⟩ := hx
    let z := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hz : Real.pi ≤ ‖z‖ := by
      have he : Real.pi ≤ 2 * Real.pi * |x k| := by nlinarith [Real.pi_pos]
      have hπ : |2 * Real.pi| = 2 * Real.pi := abs_of_nonneg (by positivity)
      fin_cases k
      · change Real.pi ≤ 2 * Real.pi * |x 0| at he
        exact he.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hπ] using norm_fst_le z)
      · change Real.pi ≤ 2 * Real.pi * |x 1| at he
        exact he.trans (by simpa only [z, Real.norm_eq_abs, abs_mul, hπ] using norm_snd_le z)
    have hzero : vacuumPlanarSectionDiagonal O j w z = 0 := by
      by_contra hne
      exact (not_lt_of_ge hz) (vacuumPlanarSpatial_sectionDiagonal_active P O hM j w z hne)
    change vacuumPlanarSectionDiagonal O j w z * vacuumPlanarSectionJet P w z = 0
    rw [hzero, zero_mul]
  have hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi :=
    infraredCharacterMomentum_mem _
  have h := vacuumPlanarSpatial_outgoingWave_tendsto_of_rowMass A hA hseam q hq (1/2)
    (by norm_num) (by norm_num) (hM j w).2.2.1 (hM j w).2.2.2.1
  have hf : 1 + A q = physicalTorusUVJetFactor G S O j i :=
    vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO j i
  refine ⟨?_, ?_⟩
  · rw [← hf, add_sub_cancel_left]
    exact h.1
  · rw [← hf]
    exact h.2.2

end TiltedIsing.Impl.RG.Packet3

