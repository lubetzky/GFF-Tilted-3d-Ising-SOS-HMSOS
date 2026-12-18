-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSampledSourceWeight
public import TiltedIsing.Impl.RG.RouteBReferencePhaseZeroRun

/-! # Ordered coefficients in the sampled Route B endpoint -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The actual phase-zero ordered row is bounded by the mixed samples
with one source amplitude per slot and both factorials counted once. -/
theorem routeBReferencePhaseZeroOrderedSource_enorm_le_of_amplitudes
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (e : PosWord) (f : ℕ) (hf : 2 ≤ f) (a : Fin f → JetLeg) (x : Fin f → Pt)
    (C : ℝ≥0∞)
    (hC : ∀ (l : Fin 3) (t : Bool),
      ‖c l (referenceLatticeOrientedFlavor G (if t then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) *
          Weak51.packet9InitialDensity G g (if t then 1 else -1))‖ₑ ≤ C) :
    let m := (e.1 :: e.2).length
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let y i := Sum.elim x (anchor ∘ (e.1 :: e.2).get) (nativeUVC3LatticeSlots f m hf i) -
      x ⟨0, by omega⟩
    ‖routeBReferencePhaseZeroOrderedSource G b g c W e f a x‖ₑ ≤
      ((f.factorial : ℝ≥0∞) * (m.factorial : ℝ≥0∞) *
        ENNReal.ofReal (packet7C3SeedPhysicalFactor G f)) *
        (C^m * ∑ χ : Fin m → Bool, ‖routeBReferenceMixedSample G f m hf b (W f m hf χ α) y‖ₑ) := by
  classical
  intro m α y
  unfold routeBReferencePhaseZeroOrderedSource
  split_ifs
  · have hPhysical : 0 ≤ packet7C3SeedPhysicalFactor G f := by
      have hs : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
      have hw := packet7C3PositionScale_pos G
      unfold packet7C3SeedPhysicalFactor
      positivity
    have hCast (n : ℕ) : ‖(n : ℂ)‖ₑ = (n : ℝ≥0∞) := by
      rw [← ofReal_norm, Complex.norm_natCast]
      simp
    rw [enorm_mul, enorm_mul, enorm_mul, hCast, hCast, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg hPhysical]
    refine mul_le_mul' le_rfl ((enorm_sum_le _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [enorm_mul]
    simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    refine mul_le_mul' ?_ le_rfl
    calc
      _ ≤ ∏ i : Fin m, C := Finset.prod_le_prod' fun i _ => hC _ (χ i)
      _ = C^m := by simp
  all_goals simp

private theorem routeB_orderedSource_weight_factors
    (factorial sourceFactorial physical amplitude sample degree scale space width adjusted : ℝ≥0∞)
    (hFactorial : factorial⁻¹ * factorial = 1)
    (hPrice : degree * scale * physical = width * adjusted) :
    ((factorial * sourceFactorial * physical) * (amplitude * sample)) *
        (degree * factorial⁻¹) * scale * space =
      (width * sourceFactorial * amplitude) * adjusted * (space * sample) := by
  calc
    _ = (factorial⁻¹ * factorial) * (degree * scale * physical) *
        (sourceFactorial * amplitude * (space * sample)) := by ac_rfl
    _ = _ := by rw [hFactorial, one_mul, hPrice]; ac_rfl

/-- At zero field derivatives, the exact Item 5 degree and spatial
weights price the mixed ordered row by the source-pinned sampled weight. -/
theorem routeBReferencePhaseZeroOrderedSource_weighted_enorm_le_of_amplitudes
    (G : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (W : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (e : PosWord) (f : ℕ) (hf : 2 ≤ f) (a : Fin f → JetLeg) (x : Fin f → Pt)
    (C : ℝ≥0∞) {d κ τ : ℝ} (hd : 0 ≤ d) (hκ : 0 ≤ κ)
    (hRate : 12 * κ * Real.sqrt (infraredScale G.shell 0) ≤ 2 * τ)
    (hC : ∀ (l : Fin 3) (t : Bool),
      ‖c l (referenceLatticeOrientedFlavor G (if t then 0 else 1)) /
        ((infraredScale G.shell 0 : ℂ) *
          Weak51.packet9InitialDensity G g (if t then 1 else -1))‖ₑ ≤ C) :
    let s := infraredScale G.shell 0
    let w := packet7InitialRadius G / 2
    let m := (e.1 :: e.2).length
    let z := anchor ∘ (e.1 :: e.2).get
    let α := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let y i := Sum.elim x z (nativeUVC3LatticeSlots f m hf i) - x ⟨0, by omega⟩
    ENNReal.ofReal (‖routeBReferencePhaseZeroOrderedSource G b g c W e f a x‖ *
        (d^f / f.factorial) * s^(-engineeringDimension f m) * s^jetWordOrder a *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x z))) ≤
      (ENNReal.ofReal (w^2 * s^((m : ℝ)-2)) * (m.factorial : ℝ≥0∞) * C^m) *
        ENNReal.ofReal ((d*s/w)^f) *
        (referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y i)) *
          ∑ χ : Fin m → Bool, ‖routeBReferenceMixedSample G f m hf b (W f m hf χ α) y‖ₑ) := by
  classical
  intro s w m z α y
  by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
  · have hOrder : jetWordOrder a = 0 := by
      simp only [jetWordOrder, ha]
      simp [JetMultiIndex.order, JetMultiIndex.zero]
    have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
    have hScale : 0 ≤ s^(-engineeringDimension f m) := Real.rpow_nonneg hs.le _
    have h := routeBReferencePhaseZeroOrderedSource_enorm_le_of_amplitudes G b g c W e f hf a x C hC
    have hSpatial := routeB_jointTreeWeight_le_sampledSteiner f m hf x z hκ hs hRate
    have hPrice := routeB_endpointSeedPhysicalFactor_weight G f m d
    have hDiv : ENNReal.ofReal (d^f / f.factorial) =
        ENNReal.ofReal (d^f) * (f.factorial : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), div_eq_mul_inv]
      simp
    have hCancel : (f.factorial : ℝ≥0∞)⁻¹ * (f.factorial : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel (by exact_mod_cast f.factorial_ne_zero) (by simp)
    simp only [hOrder, pow_zero, mul_one]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, hDiv]
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' h le_rfl) le_rfl) hSpatial).trans_eq ?_
    apply routeB_orderedSource_weight_factors _ _ _ _ _ _ _ _ _ _ hCancel
    rw [← ENNReal.ofReal_mul (pow_nonneg hd _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hd _) hScale), hPrice,
      ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.le _))]
  · have hZero : routeBReferencePhaseZeroOrderedSource G b g c W e f a x = 0 := by
      simp [routeBReferencePhaseZeroOrderedSource, ha]
    simp only [hZero, norm_zero, zero_mul, ENNReal.ofReal_zero, zero_le]

end TiltedIsing.Impl.RG.Packet3
