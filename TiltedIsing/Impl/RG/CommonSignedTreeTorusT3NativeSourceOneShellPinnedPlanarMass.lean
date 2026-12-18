-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedColorPartition
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartCount
import Mathlib.Tactic

/-! # The planar mass used by the capped physical chart sums -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem planarBulkDegreeScalar (n : ℕ) (ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    (s ^ 2)⁻¹ * ‖((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ)‖ =
      ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) := by
  have hpow : (Real.sqrt s) ^ (n + 2) = s ^ ((n + 2 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow,
    Real.rpow_sub hs, Real.rpow_two, div_eq_mul_inv]
  ring

/-- At a bulk child the entire colour sum recovers the dimensionless
planar degree mass, including odd degrees. -/
theorem sourcedMixedPlanarColorMass_bulk_sum_eq
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (F : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) (n : ℕ) :
    (∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ) V F κ ρ s n b) =
      finiteVolumeBBFBulkDegreeMass V κ ρ s n := by
  rw [sourcedMixedPlanarColorMass_sum_of_norm _ _ _ _ _ _ hρ hs n hV (fun h => (h rfl).elim)]
  simp only [ite_true, planarBulkDegreeScalar n ρ s hρ.le hs, finiteVolumeBBFBulkDegreeMass,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ ρ ^ (n + 2) *
      s ^ ((n + 2 : ℝ) / 2 - 2))]

/-- The planar bulk norm bounds the sum of the colour masses up to any cap. -/
theorem sourcedMixedPlanarColorMass_bulk_cap_le
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (F : PlanarSourcedJetRows)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s) (cap : ℕ) :
    (∑ j : Fin cap, ∑ b, sourcedMixedPlanarColorMass (Fin.elim0 : Fin 0 → ℤ × ℤ)
      V F κ ρ s j.val b) ≤ (V.normAt κ ρ s).toReal := by
  simp only [sourcedMixedPlanarColorMass_bulk_sum_eq V F κ ρ s hρ hs hV]
  obtain ⟨hSum, hEq⟩ := finiteVolumeBBFBulkDegreeMass_tsum V κ ρ s hV
  rw [← hEq, Fin.sum_univ_eq_sum_range]
  exact hSum.sum_le_tsum _ (fun _ _ => ENNReal.toReal_nonneg)

/-- The planar source norm bounds the sum of the colour masses up to any cap. -/
theorem sourcedMixedPlanarColorMass_sourced_cap_le
    {p : Fin 2 → ℝ × ℝ} {m : ℕ} (e : Fin m → ℤ × ℤ) (hm : m ≠ 0)
    (V : JetKernel p) (F : PlanarSourcedJetRows) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (hF : planarSourcedJetRowNorm e F 2 κ ρ s < ⊤) (cap : ℕ) :
    (∑ j : Fin cap, ∑ b, sourcedMixedPlanarColorMass e V F κ ρ s j.val b) ≤
      (planarSourcedJetRowNorm e F 2 κ ρ s).toReal := by
  let u (n : ℕ) : ℝ≥0∞ :=
    ∑' a : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → ℤ × ℤ,
      ENNReal.ofReal ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial) *
        (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) *
          ‖F n a x‖)
  have hColor (n : ℕ) :
      (∑ b, sourcedMixedPlanarColorMass e V F κ ρ s n b) = (u n).toReal := by
    simpa only [u, ite_eq_right hm] using
      sourcedMixedPlanarColorMass_sum_of_norm e V F κ ρ s hρ hs n hV (fun _ => hF)
  change (∑' n, u n) < ⊤ at hF
  simp only [hColor]
  change (∑ j : Fin cap, (u j.val).toReal) ≤ (∑' n, u n).toReal
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hF.ne)]
  let emb : Fin cap ↪ ℕ := ⟨Fin.val, fun _ _ => Fin.ext⟩
  change (∑ j : Fin cap, (u (emb j)).toReal) ≤ _
  calc
    _ = ∑ j ∈ Finset.univ.map emb, (u j).toReal :=
      (Finset.sum_map Finset.univ emb (fun j => (u j).toReal)).symm
    _ ≤ _ := (ENNReal.summable_toReal hF.ne).sum_le_tsum _
      (fun _ _ => ENNReal.toReal_nonneg)

end TiltedIsing.Impl.RG
