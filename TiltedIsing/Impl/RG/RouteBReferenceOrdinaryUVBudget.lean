-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactSamplingGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsEndpointTail
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryJoinedSeed

/-! # Ordinary UV variation on the same compact Route B family -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The ordinary seed's degree sum inherits the zero-source coefficient
budget of the same UV family, with the physical position factor included. -/
theorem routeBReference_ordinaryVariation_le_of_orderMass
    (G : AdaptedInfraredCutoffData) (g : ℝ) (V : RouteBReferenceOrders)
    (hfin : ∀ f hf α, (∑' r, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
      V f 0 hf Fin.elim0 α r).variation Set.univ) ≠ ⊤)
    {lo hi a η : ℝ} (ha : 0 ≤ a) (hlo : 0 < lo)
    (hw : packet7InitialRadius G / 2 ∈ Set.Icc lo hi) :
    let s := infraredScale G.shell 0
    let v := (g : ℂ) / (packet7C3Parameters G).discriminant
    let ν f α := if hf : 2 ≤ f then
      (packet7C3SeedPhysicalFactor G f : ℂ) •
        routeBReferenceUVMeasure G g V f 0 hf Fin.elim0 α (hfin f hf α)
      else 0
    (∑' f, ENNReal.ofReal a^f * ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation) ≤
      ENNReal.ofReal (hi^2) * ∑' f : ℕ, ENNReal.ofReal ((a * (Real.sqrt s / lo))^f) *
        ∑' r : ℕ, ENNReal.ofReal (‖v‖^r) *
          if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
            (fun χ α => V f 0 hf χ α r) else 0 := by
  classical
  intro s v ν
  let w := packet7InitialRadius G / 2
  have hwPos : 0 < w := hlo.trans_le hw.1
  have hSqrt : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun f => ?_
  by_cases hf : 2 ≤ f
  · let αMass (α : Fin f → Bool × Bool) (r : ℕ) :=
      ∫⁻ x, referencePlanar_steinerWeight η x ∂(V f 0 hf Fin.elim0 α r).variation
    let φ := packet7C3SeedPhysicalFactor G f
    have hφ : 0 ≤ φ := by
      change 0 ≤ w^2 * (Real.sqrt s/w)^f
      positivity
    have hPhysical : φ ≤ hi^2 * (Real.sqrt s/lo)^f := by
      change w^2 * (Real.sqrt s/w)^f ≤ _
      exact mul_le_mul (pow_le_pow_left₀ hwPos.le hw.2 _)
        (pow_le_pow_left₀ (div_nonneg hSqrt hwPos.le)
          (div_le_div_of_nonneg_left hSqrt hlo hw.1) _) (by positivity) (sq_nonneg _)
    have hRow (α : Fin f → Bool × Bool) :
        (∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation) ≤
          ENNReal.ofReal φ * ∑' r, ENNReal.ofReal (‖v‖^r) * αMass α r := by
      simp only [ν, dif_pos hf, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, Complex.norm_real]
      rw [show ‖packet7C3SeedPhysicalFactor G f‖ = φ from abs_of_nonneg hφ]
      refine mul_le_mul' le_rfl ?_
      have hVar := referenceUV_sumCoefficients_variation_le
        (fun r => v^r • V f 0 hf Fin.elim0 α r) (hfin f hf α)
      refine (lintegral_mono' hVar le_rfl).trans_eq ?_
      rw [lintegral_sum_measure]
      apply tsum_congr
      intro r
      simp only [αMass, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
        smul_eq_mul, ← enorm_eq_nnnorm, ← ofReal_norm, norm_pow]
    have hVac (r : ℕ) :
        nativeUVFamilyMass (referencePlanar_steinerWeight η)
          (fun χ α => V f 0 hf χ α r) = ∑ α, αMass α r := by
      have hχ : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext χ
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim χ Fin.elim0
      simp only [nativeUVFamilyMass, hχ, Finset.sum_singleton, αMass]
    simp only [dif_pos hf, hVac]
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => hRow α)).trans ?_
    simp only [← Finset.mul_sum, ← mul_assoc]
    have hSum : (∑ α, ∑' r, ENNReal.ofReal (‖v‖^r) * αMass α r) =
        ∑' r, ENNReal.ofReal (‖v‖^r) * ∑ α, αMass α r := by
      calc
        _ = ∑' α : Fin f → Bool × Bool, ∑' r : ℕ, ENNReal.ofReal (‖v‖^r) * αMass α r :=
          (tsum_fintype (L := SummationFilter.unconditional _) (fun α : Fin f → Bool × Bool =>
            ∑' r : ℕ, ENNReal.ofReal (‖v‖^r) * αMass α r)).symm
        _ = ∑' r : ℕ, ∑' α : Fin f → Bool × Bool, ENNReal.ofReal (‖v‖^r) * αMass α r :=
          ENNReal.tsum_comm
        _ = _ := by simp only [tsum_fintype, Finset.mul_sum]
    rw [hSum]
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul (pow_nonneg ha _),
      ← ENNReal.ofReal_mul (sq_nonneg hi)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ a^f * (hi^2 * (Real.sqrt s/lo)^f) :=
        mul_le_mul_of_nonneg_left hPhysical (pow_nonneg ha _)
      _ = _ := by rw [mul_pow]; ring
  · simp [ν, hf]

end TiltedIsing.Impl.RG.Packet3
