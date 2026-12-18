-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests

/-! # Removing the two source profiles from a tested scalar difference -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Fourier transformation in the translation of the second profile factors
the two Fourier weights out of the absolutely summable pinned scalar row. -/
theorem packet8RouteB_pinnedScalar_hasSum_zero_of_translatedSmear
    (A B D χ : Pt → ℂ)
    (hA : Summable fun u => ‖A u‖) (hB : Summable fun u => ‖B u‖)
    (hD : Summable fun u => ‖D u‖)
    (hχ : ∀ u, ‖χ u‖ = 1) (hAdd : ∀ u v, χ (u + v) = χ u * χ v)
    (hAχ : (∑' u, A u * χ u) ≠ 0) (hBχ : (∑' u, B u * χ (-u)) ≠ 0)
    (hZero : ∀ t : Pt, (∑' q : Pt × Pt, A q.1 * D q.2 * B (q.1 + q.2 - t)) = 0) :
    HasSum (fun v => D v * χ v) 0 := by
  let F (z : Pt × (Pt × Pt)) := A z.2.1 * D z.2.2 * B (z.2.1 + z.2.2 - z.1) * χ z.1
  let G (z : Pt × (Pt × Pt)) := (A z.1 * χ z.1) * ((D z.2.1 * χ z.2.1) * (B z.2.2 * χ (-z.2.2)))
  let E : Pt × (Pt × Pt) ≃ Pt × (Pt × Pt) :=
    { toFun := fun z => (z.2.1,z.2.2,z.2.1 + z.2.2 - z.1)
      invFun := fun z => (z.1 + z.2.1 - z.2.2,z.1,z.2.1)
      left_inv := by rintro ⟨t,u,v⟩; simp
      right_inv := by rintro ⟨u,v,w⟩; simp }
  have hF (z : Pt × (Pt × Pt)) : F z = G (E z) := by
    change A z.2.1 * D z.2.2 * B (z.2.1 + z.2.2 - z.1) * χ z.1 =
      (A z.2.1 * χ z.2.1) * ((D z.2.2 * χ z.2.2) *
        (B (z.2.1 + z.2.2 - z.1) * χ (-(z.2.1 + z.2.2 - z.1))))
    have hc : χ z.2.1 * χ z.2.2 * χ (-(z.2.1 + z.2.2 - z.1)) = χ z.1 := by
      rw [← hAdd, ← hAdd]
      congr 1
      abel
    rw [← hc]
    ring
  have hPair : Summable (fun z : Pt × Pt => ‖D z.1‖ * ‖B z.2‖) := by
    apply (summable_prod_of_nonneg (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    refine ⟨fun v => hB.mul_left ‖D v‖, ?_⟩
    simpa only [tsum_mul_left] using hD.mul_right (∑' u, ‖B u‖)
  have hTriple : Summable (fun z : Pt × (Pt × Pt) => ‖A z.1‖ * (‖D z.2.1‖ * ‖B z.2.2‖)) := by
    apply (summable_prod_of_nonneg (fun z =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr
    refine ⟨fun u => hPair.mul_left ‖A u‖, ?_⟩
    simpa only [tsum_mul_left] using hA.mul_right (∑' z : Pt × Pt, ‖D z.1‖ * ‖B z.2‖)
  have hGS : Summable G :=
    (hTriple.congr (by intro z; simp only [G, norm_mul, hχ, mul_one])).of_norm
  have hFS : Summable F := (hGS.comp_injective E.injective).congr (fun z => (hF z).symm)
  have hGzero : (∑' z, G z) = 0 := by
    rw [← E.tsum_eq G, ← tsum_congr hF, hFS.tsum_prod]
    simp only [F, tsum_mul_right, hZero, zero_mul, tsum_zero]
  have hPairComplex : Summable (fun z : Pt × Pt => (D z.1 * χ z.1) * (B z.2 * χ (-z.2))) :=
    (hPair.congr (by intro z; simp only [norm_mul, hχ, mul_one])).of_norm
  have hProduct :
      (∑' u, A u * χ u) * ((∑' v, D v * χ v) * (∑' w, B w * χ (-w))) = 0 := by
    rw [hGS.tsum_prod] at hGzero
    simp only [G, tsum_mul_left] at hGzero
    rw [hPairComplex.tsum_prod] at hGzero
    simpa only [tsum_mul_left, tsum_mul_right] using hGzero
  have hDN : Summable (fun v => ‖D v * χ v‖) :=
    hD.congr (fun v => by rw [norm_mul, hχ, mul_one])
  have hSum := hDN.of_norm.hasSum
  rwa [((mul_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_left hAχ)).resolve_right hBχ)] at hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
