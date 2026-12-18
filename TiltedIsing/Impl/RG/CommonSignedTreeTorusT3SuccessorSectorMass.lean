-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector

/-! # Absolute Fourier projection on the physical count sector -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer MeasureTheory UnitAddTorus
open scoped Classical

/-- An absolute comparison with the restored free character determinant transfers
to the positive partition on the actual count sector (the proof of Proposition 5.42 [`prop:interacting-central-sector`]).
The same common-gauge scalar multiplies the free determinant and its extracted
coefficient. This estimate applies even when the determinant vanishes at a
character. -/
theorem physicalSectorPartition_lower_of_characterComparison
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex) (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = counts)
    (s : ℂ) {ε : ℝ}
    (h : ∀ x, ‖hmsosTunedSignedCharacterPartition hβ hξ hT w (fun _ => 1) x -
      s * hmsosTunedFreeCharacterDet ρ T x‖ ≤ ε) :
    ‖s‖ * hmsosTunedFreeSectorPartition ρ T counts - ε ≤
      hmsosTunedSectorPartition hβ hξ hT w counts := by
  classical
  letI : Fintype (RGTorusPerfectEdgeMatching T) := centralSectorMatchingFintype T
  obtain ⟨M, rfl⟩ := hk
  let q := rgTorusPerfectMatchingOrientationCounts M
  let Z := hmsosTunedSectorPartition hβ hξ hT w q
  let Zf := hmsosTunedFreeSectorPartition ρ T q
  let σ := rgBerezinMatchingSign M
  have hcoeff := fourierCoeff_sub_mul_le
    (continuous_exactSectorCircleSum _ _)
    ((freeDet_eq_signedCircleSum ρ T).symm ▸ continuous_exactSectorCircleSum _ _)
    (hmsosMatchingWindingFrequency M) s h
  change ‖mFourierCoeff (hmsosTunedSignedCharacterPartition hβ hξ hT w (fun _ => 1))
    (hmsosMatchingWindingFrequency M) -
    s * mFourierCoeff (hmsosTunedFreeCharacterDet ρ T)
      (hmsosMatchingWindingFrequency M)‖ ≤ ε at hcoeff
  rw [hmsosTunedSignedCharacterPartition, freeDet_eq_signedCircleSum,
    signedCircleSum_extract hi _ windingFrequency_eq_iff,
    signedCircleSum_extract hi _ windingFrequency_eq_iff] at hcoeff
  have castSum (a : RGTorusPerfectEdgeMatching T → ℝ) :
      (∑ L, if rgTorusPerfectMatchingOrientationCounts L = q then (a L : ℂ) else 0) =
        ((∑ L, if rgTorusPerfectMatchingOrientationCounts L = q then a L else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro L _
    split_ifs <;> simp
  simp only [mul_one] at hcoeff
  rw [castSum (fun L => (coefficientRgCanonicalWeight F hβ hξ T hT w L).toReal),
    castSum (freeSectorMatchingWeight (openDensitySimplexReverse ρ))] at hcoeff
  change ‖σ * (Z : ℂ) - s * (σ * (Zf : ℂ))‖ ≤ ε at hcoeff
  have hσ : ‖σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (rgBerezinMatchingPermutation M)) with h | h <;>
      norm_num [σ, rgBerezinMatchingSign, h]
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun L _ => by split_ifs <;> positivity
  have hZf : 0 ≤ Zf := Finset.sum_nonneg fun L _ => by
    split_ifs
    · exact (freeSectorMatchingWeight_pos _ L).le
    · exact le_rfl
  rw [show σ * (Z : ℂ) - s * (σ * (Zf : ℂ)) = σ * ((Z : ℂ) - s * (Zf : ℂ)) by ring,
    norm_mul, hσ, one_mul] at hcoeff
  have hreverse := norm_sub_norm_le (s * (Zf : ℂ)) (Z : ℂ)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hZf, Real.norm_of_nonneg hZ] at hreverse
  exact sub_le_comm.mp (hreverse.trans hcoeff)

/-- The free central-sector lower bound pays a uniform absolute character
error up to half of its leading term on a general admissible slice.
Here `bulk` is the positive scale identified with the T3 normalization
when the tuned bulk pressure and scalar are matched (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem physicalSectorPartition_halfLower_of_characterComparison
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex) (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = counts)
    (s : ℂ) {b bulk ε : ℝ}
    (hfree : b * Real.exp (coefficientRgCanonicalVolume T *
        freeSectorPressure (openDensitySimplexReverse ρ)) ≤ hmsosTunedFreeSectorPartition ρ T counts)
    (hbulk : ‖s‖ * Real.exp (coefficientRgCanonicalVolume T *
        freeSectorPressure (openDensitySimplexReverse ρ)) = bulk)
    (hε : ε ≤ (b / 2) * bulk)
    (h : ∀ x, ‖hmsosTunedSignedCharacterPartition hβ hξ hT w (fun _ => 1) x -
      s * hmsosTunedFreeCharacterDet ρ T x‖ ≤ ε) :
    (b / 2) * bulk ≤ hmsosTunedSectorPartition hβ hξ hT w counts := by
  have hlead := mul_le_mul_of_nonneg_left hfree (norm_nonneg s)
  rw [mul_left_comm, hbulk] at hlead
  calc
    (b / 2) * bulk = b * bulk - (b / 2) * bulk := by ring
    _ ≤ ‖s‖ * hmsosTunedFreeSectorPartition ρ T counts - ε := sub_le_sub hlead hε
    _ ≤ _ := physicalSectorPartition_lower_of_characterComparison hβ hξ hT hi w ρ counts hk s h

end TiltedIsing.Impl.RG.Packet3
