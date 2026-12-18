-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalStopping
public import TiltedIsing.Impl.Transfer.DeletedDeterminantUniformComparison
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedUpper
import Mathlib.Tactic

/-! # Deleted-determinant comparison on the actual selected pair -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

/-- Both determinant inequalities hold for the exact pair of modes selected
by the matched stopping history. The constants are chosen before the member,
shape and twist. The input about the selected pair is its geometric nearest
mode property from the stopping construction (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem lastMode_stoppedDeletedDeterminant_comparison_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (z : DressedSourceParameter F.s₀.1 F.bStar)
        {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup z →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) →
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        Dk (S.mode 0) (S.mode 1)
      let W := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
      C⁻¹ * W ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * W := by
  obtain ⟨C, hC, N₀, hdet⟩ := rgDressedDeletedDeterminant_comparison_uniform F H hH
  refine ⟨C, hC, N₀, ?_⟩
  intro z β δ w Dk M hPhys T y S hshape hN hNear
  have hs : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hshape
  have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  have hp := hNear 0
  have hm := hNear 1
  rw [M.center_eq.1, M.plus_eq, hPhys] at hp
  rw [M.center_eq.2, M.minus_eq, hPhys] at hm
  have h := hdet z (rgKasteleynModeTorus T) hs hN (rgKasteleynModeShift T y)
    (S.mode 0) (S.mode 1) hp hm
  dsimp only at h ⊢
  rw [hv] at h
  rw [M.symbol_eq, hPhys]
  exact h

/-- The determinant at the actual stopped modes is uniform across weight-indexed
families once their simple-zero geometry and dispersion jets are controlled by
common constants (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem lastMode_stoppedDeletedDeterminant_comparison_of_commonBounds
    {W : Type*} (F : W → DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 < H)
    {δ c J : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hJ : 0 < J)
    (hsep : ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar), δ ≤ dist
      (rgFourierProjection (physicalDispersionPlusCenter ((F i).physicalSetup z)))
      (rgFourierProjection (physicalDispersionMinusCenter ((F i).physicalSetup z))))
    (hlo : ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) q,
      let P := (F i).physicalSetup z
      c * min (dist q (rgFourierProjection (physicalDispersionPlusCenter P)))
        (dist q (rgFourierProjection (physicalDispersionMinusCenter P))) ≤
          ‖rgDressedFourierDispersion P q‖)
    (hsmooth : ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar),
      ContDiff ℝ 3 (physicalDressedDispersion ((F i).physicalSetup z)))
    (hjet : ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion ((F i).physicalSetup z)) k‖ ≤ J) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (i : W) (z : DressedSourceParameter (F i).s₀.1 (F i).bStar)
        {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = (F i).physicalSetup z →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) →
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        Dk (S.mode 0) (S.mode 1)
      let W := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
      C⁻¹ * W ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * W := by
  let I := Σ i : W, DressedSourceParameter (F i).s₀.1 (F i).bStar
  let P (i : I) := (F i.1).physicalSetup i.2
  have hhi (i : I) := rgDressedFourierDispersion_globalUpper_of_fderivBound (P i)
    hJ.le ((hsmooth i.1 i.2).differentiable (by norm_num))
    (fun k => by simpa using hjet i.1 i.2 k 1 (by norm_num))
    ((rgDressedFourierDispersion_zero_iff (F i.1) i.2 _).2 (Or.inl rfl))
    ((rgDressedFourierDispersion_zero_iff (F i.1) i.2 _).2 (Or.inr rfl))
  obtain ⟨C, hC, N₀, hdet⟩ := rgDressedDeletedDeterminant_comparison_of_commonBounds P H hH
    hδ hc hJ.le hJ (fun i => hsep i.1 i.2) (fun i => hlo i.1 i.2) hhi
    (fun i => rgDressedFourierDispersion_continuous (F i.1) i.2)
    (fun i => hsmooth i.1 i.2) (fun i => hjet i.1 i.2)
  refine ⟨C, hC, N₀, ?_⟩
  intro i z β δ w Dk M hPhys T y S hshape hN hNear
  have hs : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hshape
  have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  have hp := hNear 0
  have hm := hNear 1
  rw [M.center_eq.1, M.plus_eq, hPhys] at hp
  rw [M.center_eq.2, M.minus_eq, hPhys] at hm
  have h := hdet ⟨i, z⟩ (rgKasteleynModeTorus T) hs hN (rgKasteleynModeShift T y)
    (S.mode 0) (S.mode 1) hp hm
  dsimp only at h ⊢
  rw [hv] at h
  rw [M.symbol_eq, hPhys]
  exact h

end TiltedIsing.Impl.Transfer
