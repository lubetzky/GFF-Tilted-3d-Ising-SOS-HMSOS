-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
public import TiltedIsing.Impl.Reference.PositionPlaneTrimFamily
import Mathlib.Tactic

/-! # Post-trim plane budget at one connected logarithm order -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Convert the outgoing field divisor and half-radius engineering
weight to the effective retained degree weight at the incoming radius. -/
theorem nativePositionPretrim_weight_le (f m k : ℕ) (hf : Even f)
    (ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d : ℂ) :
    (ρ^f * (Real.sqrt (R/2))^f * (R/2)^(k+m) / (R/2)^2) * ‖d‖^(f/2) ≤
      (4/R^2 * R^m) * ((ρ * Real.sqrt (‖d‖/2) * Real.sqrt R)^f * R^k) := by
  have hSqrt (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x)^f = x^(f/2) := by
    obtain ⟨n, hn⟩ := hf
    have he : f = 2*n := by omega
    rw [he, pow_mul, Real.sq_sqrt hx, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have heq :
      (ρ^f * (Real.sqrt (R/2))^f * (R/2)^(k+m) / (R/2)^2) * ‖d‖^(f/2) =
      ((4/R^2 * R^m) * ((ρ * Real.sqrt (‖d‖/2) * Real.sqrt R)^f * R^k)) * (1/2)^(k+m) := by
    rw [mul_pow (ρ * Real.sqrt (‖d‖/2)), mul_pow ρ, hSqrt (R/2) (by positivity),
      hSqrt R hR.le, hSqrt (‖d‖/2) (by positivity),
      div_pow R (2 : ℝ), div_pow R (2 : ℝ), div_pow (‖d‖ : ℝ),
      div_pow R (2 : ℝ), div_pow (1 : ℝ), one_pow, pow_add R k m]
    field_simp [hR.ne']
    <;> ring
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private theorem planePretrim_family_mass_le
    {I : Type*} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (κ ρ R : ℝ)
    (hρ : 0 ≤ ρ) (hR : 0 < R) (d : ℂ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetPlaneFamilyMass f κ ρ (R/2) R dirs (fun i => d^(f i/2) • U i) ≤
      ENNReal.ofReal (4/R^2 * R^m) *
        ∑' i, ENNReal.ofReal ((ρ * Real.sqrt (‖d‖/2) * Real.sqrt R)^(f i) *
          R^(ordinaryJetOrder (dirs i))) *
          ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U i).variation := by
  unfold nativeJetPlaneFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [VectorMeasure.variation_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow, ← mul_assoc,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (nativePositionPretrim_weight_le (f i) m (ordinaryJetOrder (dirs i)) (hf i) ρ R hρ hR d)) le_rfl

/-- All normalized Taylor branches of an actual connected plane tuple
have the tree-counting bound at the outgoing scale. Both the spatial
and degree weights stay fixed in the trim. -/
theorem selectedPositionPlaneConnectedTuple_trimmedMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool) (hr : 0 < r) (hm : m ≤ 1)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (ρ A : ℝ),
        0 ≤ ρ → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let trim (K : NativePositionRetainedSubset f β) := K.trim dirs hm
        nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
          κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
          (fun l => l.1.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
            root dirs keepSource hm U inputScale orderFactor ζ l.2) ≤
          (8 : ℝ≥0∞) * ENNReal.ofReal
            (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
          (ENNReal.ofReal (4/R^2 * R^m) *
            ((∏ k, Win k) * (‖factor‖ₑ *
              ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
            ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k)))) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTuples⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r m f src β hr hm root dirs hDirs hSlots keepSource U inputScale orderFactor
    ζ ρ A hρ hReserve Win hWin factor trim
  have hR : 0 < R := by dsimp [R]; positivity
  let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
  let ν (K : NativePositionRetainedSubset f β) :=
    K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale orderFactor
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  obtain ⟨hFinite, hTuple⟩ := hTuples i g j hz κ hκ.le hcap β hr root dirs hDirs hSlots keepSource U
    inputScale orderFactor a A ha hReserve hWin
  refine (nativePositionTrimFamily_plane_mass_le trim (fun K => K.degree_pos) κ ρ R
    hκ hρ hR ζ ν hFinite).trans ?_
  refine mul_le_mul' le_rfl ?_
  refine (planePretrim_family_mass_le _ (fun K => K.degree_even) _ κ ρ R hρ hR ζ⁻¹ ν).trans ?_
  exact mul_le_mul' le_rfl hTuple

/-- The uncontracted plane rows have finite post-trim mass whenever
the incoming plane mass is finite. The two field conversions enter
through their product in the pretrim degree weight. -/
theorem nativePositionPlaneCarry_trimmedMass_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
    (hf : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (κ ρ R : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ)
    (hDiv : ‖ζ⁻¹ * d‖ ≤ 2)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ i, IsFiniteMeasure (U i).variation) :
    nativeJetPlaneFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim nativePositionTrimGeometryP ζ (fun i => d^(f i/2) • U i)) ≤
        (32 : ℝ≥0∞) * ENNReal.ofReal
          (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) *
          nativeJetPlaneFamilyMass f κ ρ R R dirs U := by
  have hFinite (i : I) : IsFiniteMeasure ((d^(f i/2)) • U i).variation := by
    let : IsFiniteMeasure (U i).variation := hU i
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hTrim := nativePositionTrimFamily_plane_mass_le trim hf κ ρ R hκ hρ hR ζ
    (fun i => d^(f i/2) • U i) hFinite
  simp only [smul_smul, ← mul_pow] at hTrim
  let D := ζ⁻¹ * d
  let a := ρ * Real.sqrt (‖D‖/2)
  let C := ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  have haρ : a ≤ ρ := by
    have hs : Real.sqrt (‖D‖/2) ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    exact mul_le_of_le_one_right hρ hs
  have hPre := planePretrim_family_mass_le f hEven dirs κ ρ R hρ hR D U
  have hWeight (i : I) :
      ENNReal.ofReal (4/R^2 * R^m) *
        ENNReal.ofReal ((a * Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) ≤
      4 * ENNReal.ofReal (ρ^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)+m) / R^2) := by
    have hPower : (a * Real.sqrt R)^(f i) ≤ ρ^(f i) * (Real.sqrt R)^(f i) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haρ _) (by positivity)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPower (by positivity))
      (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  have hCarry :
      nativeJetPlaneFamilyMass f κ ρ (R/2) R dirs (fun i => D^(f i/2) • U i) ≤
      4 * nativeJetPlaneFamilyMass f κ ρ R R dirs U := by
    refine hPre.trans ?_
    unfold nativeJetPlaneFamilyMass
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul' (hWeight i) le_rfl
  refine hTrim.trans ((mul_le_mul' (le_refl (8*C)) hCarry).trans_eq ?_)
  change 8 * C * (4 * nativeJetPlaneFamilyMass f κ ρ R R dirs U) =
    32 * C * nativeJetPlaneFamilyMass f κ ρ R R dirs U
  rw [show (32 : ℝ≥0∞) = 8*4 by norm_num]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
