-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorWorkingF54

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The trim replaces only the bilinear sector. Its incoming
bilinear mass pays the sampled output, while all other degrees retain
their existing disc mass at the receiving scale. -/
theorem physicalSourceR_discMass_of_bilinearMass_uniform :
    ∃ κ₀ > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) {κ ρ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      let D := physicalNativeShellChart A
      ∀ (j : ℕ) (e : CoefficientRgEdge) (K : SourceRGRawKernel),
        SourceRGRawExteriorField K →
        sourceBilinearMass κ (infraredScale D.shell j) (bilinear e K) < ⊤ →
        (Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
            ‖K z.1 z.2.1 (fun i => z.2.2 i + anchor e)‖) →
        Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
            ‖(physicalKernelChart A false).sourceR (j + 1) e K z.1 z.2.1
              (fun i => z.2.2 i + anchor e)‖ := by
  classical
  obtain ⟨κ₀, hκ₀, hTrim⟩ := physicalT3_uniformF54_mass_finite_succ
  refine ⟨κ₀, hκ₀, ?_⟩
  intro A κ ρ hκ hCap hρ D j e K hExt hIn hDisc
  let R := sourceBilinearF54Remainder D (j + 1) (bilinear e K)
  let t := infraredScale D.shell (j + 1)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hR : sourceBilinearMass κ t R < ⊤ :=
    hTrim κ hκ hCap D Loc.taylor j (bilinear e K) hIn
  let I := (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)
  let E : I ≃ ((Fin 2 → Fin 4) × (Fin 2 → JetMultiIndex)) × (Fin 2 → ℤ × ℤ) :=
    Equiv.prodCongr (Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => Fin 4)
      (fun _ => JetMultiIndex)) (Equiv.refl _)
  let w (z : I) := t ^ jetWordOrder z.1 *
    jetPositionWeight κ t (sourceBilinearAnchor z.2).val
  let f (z : I) := w z * ‖R (fun i => (z.1 i).1) (fun i => (z.1 i).2) z.2‖
  have hw (z : I) : 0 ≤ w z := by dsimp [w, jetPositionWeight]; positivity
  have hSum : Summable f := by
    have he : (∑' z, ‖f z‖ₑ) = sourceBilinearMass κ t R := by
      unfold sourceBilinearMass
      rw [← E.tsum_eq]
      apply tsum_congr
      intro z
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hw z) (norm_nonneg _))]
      change ENNReal.ofReal (f z) =
        ENNReal.ofReal (w z) * ‖R (fun i => (z.1 i).1) (fun i => (z.1 i).2) z.2‖ₑ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (hw z)]
    have hm := tsum_enorm_ne_top_iff_summable_norm.mp (he.trans_lt hR).ne
    exact hm.congr fun z => Real.norm_of_nonneg (mul_nonneg (hw z) (norm_nonneg _))
  let U (z : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ t 0 z * ‖K z.1 z.2.1 (fun i => z.2.2 i + anchor e)‖
  let V (z : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ t 0 z *
      ‖(physicalKernelChart A false).sourceR (j + 1) e K z.1 z.2.1
        (fun i => z.2.2 i + anchor e)‖
  have hW (z : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight κ ρ t 0 z := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hV (z : I) : V ⟨2, z⟩ = (((ρ * Real.sqrt t) ^ 2 / (Nat.factorial 2 : ℝ)) *
      (t ^ 2)⁻¹) * f z := by
    have hShift : (fun i => z.2 i + anchor e - anchor e) = z.2 := by
      funext i
      exact add_sub_cancel_right _ _
    have hTwo : (physicalKernelChart A false).sourceR (j + 1) e K 2 z.1
        (fun i => z.2 i + anchor e) = R (fun i => (z.1 i).1) (fun i => (z.1 i).2) z.2 := by
      simp only [KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
        sourceRGRawSector, dite_true, hShift]
      change bilinear e K _ _ _ + (R _ _ _ - bilinear e K _ _ _) = R _ _ _
      ring
    have hAnchor : (sourceBilinearAnchor z.2).val = Fin.cons 0 z.2 := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [V, hTwo, f, w, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, hAnchor]
    ring
  let B (z : HmsosSampledSourceCoefficient) : ℝ := if z.1 = 2 then V z else 0
  have hB : Summable B := by
    apply (summable_sigma_of_nonneg (fun z => by
      dsimp only [B]
      split <;> positivity [hW z])).mpr
    refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n = 2
      · subst n
        simpa only [B, ite_eq_left rfl, hV] using
          hSum.mul_left (((ρ * Real.sqrt t) ^ 2 / (Nat.factorial 2 : ℝ)) * (t ^ 2)⁻¹)
      · simp [B, hn]
    · apply summable_of_ne_finset_zero (s := {2})
      intro n hn
      simp [B, show n ≠ 2 from fun h => hn (by simp [h])]
  refine (hDisc.add hB).of_nonneg_of_le (fun z => mul_nonneg (hW z) (norm_nonneg _)) ?_
  intro z
  change V z ≤ U z + B z
  by_cases hz : z.1 = 2
  · simp only [B, ite_eq_left hz]
    exact le_add_of_nonneg_left (mul_nonneg (hW z) (norm_nonneg _))
  · have he : V z = U z := by
      simp [V, U, KernelChart.sourceR, sourceRGRawAdd, sourceRGRawSub,
        liftBilinear, sourceRGRawSector, hz]
    simp [B, hz, he]

/-- The uniform trim bound specialized to one physical chart. -/
theorem physicalSourceR_discMass_of_bilinearMass (A : AdaptedInfraredCutoffData) :
    let D := physicalNativeShellChart A
    ∃ κ₀ > (0 : ℝ), ∀ {κ ρ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < ρ →
      ∀ (j : ℕ) (e : CoefficientRgEdge) (K : SourceRGRawKernel),
        SourceRGRawExteriorField K →
        sourceBilinearMass κ (infraredScale D.shell j) (bilinear e K) < ⊤ →
        (Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
            ‖K z.1 z.2.1 (fun i => z.2.2 i + anchor e)‖) →
        Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j + 1)) 0 z *
            ‖(physicalKernelChart A false).sourceR (j + 1) e K z.1 z.2.1
              (fun i => z.2.2 i + anchor e)‖ := by
  obtain ⟨cap, hcap, h⟩ := physicalSourceR_discMass_of_bilinearMass_uniform
  exact ⟨cap, hcap, fun hκ hCap hρ => h A hκ hCap hρ⟩

end TiltedIsing.Impl.RG.Packet3
