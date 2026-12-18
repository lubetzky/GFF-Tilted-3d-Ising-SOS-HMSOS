-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrimMass
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOneMarkBatchMass
import all TiltedIsing.Impl.Reference.PositionTorusTrimMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOneMarkBatchMass

/-! # Transport of common row prices through the normalized trim -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem nativeJetMass_le_of_degreeWeight
    {f m : ℕ} (T κ a₀ a s r : ℝ) [Fact (0 < r*T)] (hs : 0 < s)
    (h₀ : 0 ≤ a₀) (ha : a₀ ≤ a)
    (dirs : Fin f → List (Fin 2)) (U : VM f m) :
    nativeJetMass T κ a₀ s r dirs U ≤ nativeJetMass T κ a s r dirs U := by
  unfold nativeJetMass
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  gcongr

private theorem nativeJetMass_normalizedPretrim_le_of_price
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (he : Even f)
    (T κ ρ r a : ℝ) [Fact (0 < r*T)] (hr : 0 < r) (hρ : 0 ≤ ρ)
    (ζ : ℂ) (ha : ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a)
    (U : VM f m) :
    nativeJetMass T κ ρ (r/2) r dirs (ζ⁻¹^(f/2) • U) ≤
      4 * nativeJetMass T κ a r r dirs U := by
  let a₀ := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  have hWt := nativePositionPretrim_weight_le f m (ordinaryJetOrder dirs) he ρ r hρ hr ζ⁻¹
  have hPos : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  have hWeight :
      ENNReal.ofReal (4/r^2 * r^m) *
        ENNReal.ofReal ((a₀*Real.sqrt r)^f * r^(ordinaryJetOrder dirs)) =
      4 * ENNReal.ofReal (a₀^f * (Real.sqrt r)^f * r^(ordinaryJetOrder dirs+m) / r^2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]
    congr 1
    rw [mul_pow, pow_add]
    ring
  unfold nativeJetMass
  rw [VectorMeasure.variation_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  calc
    _ ≤ (ENNReal.ofReal (4/r^2*r^m) *
      ENNReal.ofReal ((a₀*Real.sqrt r)^f * r^(ordinaryJetOrder dirs))) * _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hWt) le_rfl
    _ = 4 * nativeJetMass T κ a₀ r r dirs U := by rw [hWeight, mul_assoc]; rfl
    _ ≤ 4 * nativeJetMass T κ a r r dirs U :=
      mul_le_mul' le_rfl (nativeJetMass_le_of_degreeWeight T κ a₀ a r r hr hPos ha dirs U)

/-- The same constant price per Taylor branch, with the field division
paid at the reserved incoming degree weight. It is independent of the
chosen period, the ratio and the vector measure being trimmed. -/
theorem finiteWindowTrimBranch_mass_le_of_pretrimPrice
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (hf : 0 < f) (he : Even f)
    (trim : NativePositionTrim f m dirs) (b : trim.Branch)
    (T κ ρ r a : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (ζ : ℂ) (ha : ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a)
    (U : VM f m) [IsFiniteMeasure U.variation]
    (e : ℝ≥0∞) (hU : nativeJetMass T κ a r r dirs U ≤ e) :
    nativeJetMass T κ ρ (r/2) (r/2) (trim.directions b)
      (ζ⁻¹^(f/2) • trim.measure (nativePositionTrimGeometryT T r hr) U b) ≤
        (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e := by
  calc
    _ ≤ ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetMass T κ ρ (r/2) r dirs (ζ⁻¹^(f/2) • U) := by
      rw [nativeJetMass_smul_eq, nativeJetMass_smul_eq, ← mul_left_comm]
      exact mul_le_mul' le_rfl (nativePositionTorusTrimBranch_mass_le trim b hf
        T κ ρ r hr hκ hρ U)
    _ ≤ ENNReal.ofReal (nativePositionTorusTrimCost κ) * (4 * e) :=
      mul_le_mul' le_rfl ((nativeJetMass_normalizedPretrim_le_of_price he T κ ρ r a hr hρ ζ ha U).trans
        (mul_le_mul' le_rfl hU))
    _ = _ := by ac_rfl

/-- Counting the Taylor branches of each priced incoming cut costs at
most eight. The pointwise price can therefore be sent to the signed
word fibres with the existing total trim constant. -/
theorem finiteWindowTrimBranchPrice_tsum_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i)) (κ : ℝ) (e : I → ℝ≥0∞) :
    (∑' b : NativePositionTrimFamilyLabel trim,
      (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e b.1) ≤
        (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * ∑' i, e i := by
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  change (∑' _ : (trim i).Branch, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e i) ≤ _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCard : (Fintype.card (trim i).Branch : ℝ≥0∞) ≤ 8 := by
    exact_mod_cast positionTorusTrim_branch_count (trim i)
  exact (mul_le_mul' hCard le_rfl).trans_eq
    (by rw [← mul_assoc, ← mul_assoc]; norm_num)

/-- The restored one-mark contact has a common price on the same
incoming cut, including the cases where its amplitude is zero. -/
theorem finiteWindowOneMarkRestoredAtom_mass_le_of_pretrimPrice
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ R a : ℝ) (hκ : 0 < κ) (hR : 0 < R)
    (hρ : 0 ≤ ρ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    [Fact (0 < (R/2) * (packet7InitialRadius w.D / 2 * w.L))]
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs)
    (U : VM f 1) (e : ℝ≥0∞) :
    let T := packet7InitialRadius w.D / 2 * w.L
    let ζ := 1 + zAt w g (j+1)
    let row := finiteWindowOneMarkTrimBranch trim (nativePositionTrimGeometryT T R hR) ζ U (.inr ())
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a →
    nativeJetMass T κ a R R dirs U ≤ e →
    nativeJetMass T κ ρ (R/2) (R/2) row.1 row.2 ≤ 2 * e := by
  intro T ζ row ha he
  exact (restoredAtom_mass_le_at_effectiveWeight w g j κ ρ R hκ hR trim U).trans
    (mul_le_mul' le_rfl
      ((nativeJetMass_le_of_degreeWeight T κ (ρ * Real.sqrt (‖ζ⁻¹‖/2)) a R R hR
        (mul_nonneg hρ (Real.sqrt_nonneg _)) ha dirs U).trans he))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
