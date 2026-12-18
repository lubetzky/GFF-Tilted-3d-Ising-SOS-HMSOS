-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeInterior
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatGram
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSelectedCovariance
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatGram
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRootedRows
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSupportGram
import Mathlib.Tactic

/-! # Corrected finite Gram factors for the absorbed covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Dimers Transfer Weak51
open scoped InnerProductSpace

/-- The signed finite Fourier row with the absorbed multiplier and its
bare-stencil multiple have a common white Gram factor. The interior
black bound is one. The ordinary black bound is paid separately by the
pressure reserve. -/
theorem physicalTorusUVNativeFast_correctGram_of_chartBounds
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) (M u : ℝ) (hM : 0 < M) (hu : 0 < u) :
    let P := sourceFastSetup F z
    let mf := physicalTorusUVNativeFastSymbol P O j
    let mi k := P.mu k * mf k
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let K := EuclideanSpace ℂ (AddChar Q ℂ)
    (∀ k, ‖mf k‖ ≤ M) →
    ∃ (W B V : Q → WithLp 2 (K × K)),
      (∀ x z, torusFirstStepModeGauge y *
        torusFirstStepMovingPeriodicRow T y mf (x - z) = ⟪W x, B z⟫_ℂ) ∧
      (∀ x z, torusFirstStepMovingPeriodicRow T y mi (x - z) = ⟪W x, V z⟫_ℂ) ∧
      (∀ x, ‖W x‖ ≤ Real.sqrt (1 + u^2)) ∧
      (∀ z, ‖V z‖ ≤ 1) ∧ ∀ z, ‖B z‖ ≤ M / u := by
  intro P mf mi Q K hm
  have hgauge : ‖torusFirstStepModeGauge y‖ ≤ 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using (Complex.norm_exp_I_mul_ofReal (-(y 2).arg)).le
  obtain ⟨a,b,ho,ha,hb⟩ := movingPeriodicRow_gram T y mf (torusFirstStepModeGauge y)
    hM.le hgauge hm
  obtain ⟨δ,v,hi,hδ,hv⟩ := movingPeriodicRow_gram T y mi 1 (B := 1)
    zero_le_one (by simp) (physicalTorusUVNativeFast_interior_le_of_chartBounds
      F z O hO I E hI hE hmap hderiv hcapD hcapJ j)
  obtain ⟨W,B,V,hB,hV,hW,hVnorm,hBnorm⟩ :=
    correctGram_directSum_tradeoff δ v a b M hM u hu
      (fun x => by simpa using hδ x) (fun z => by simpa using hv z) ha hb
  exact ⟨W,B,V,fun x z => (ho x z).trans (hB z x).symm,
    fun x z => by simpa only [one_mul] using (hi x z).trans (hV z x).symm,
    hW,hVnorm,hBnorm⟩

/-- The fat and ordinary patch columns share one Gram factor on the
absorbed covariance of either actual vacuum. Fat interior columns stay
at unit norm. Boundaries and complements retain the original patch
matrix and the appropriate ordinary Gram cost. -/
theorem physicalTorusUVNativePatchGram_of_chartBounds
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily) (z₀ : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z₀ O)
    (hmu : (sourceFastSetup F z₀).mu = kasteleynSymbol w)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j₀ : Fin 2) (M₀ u : ℝ) (hM : 0 < M₀) (hu : 0 < u)
    (hm : ∀ k, ‖physicalTorusUVNativeFastSymbol (sourceFastSetup F z₀) O j₀ k‖ ≤ M₀) :
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let K₀ := EuclideanSpace ℂ (AddChar Q ℂ)
    let mf := physicalTorusUVNativeFastSymbol (sourceFastSetup F z₀) O j₀
    let A v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let G := torusFirstTreesSelectedCovariance A (torusFirstTreesMovingPatchCovariance ST y mf)
    ∃ W B : FirstTreePatchLabel n → WithLp 2 (K₀ × K₀),
      (∀ x z : FirstTreePatchLabel n, G ((firstTreePatchEnum n).symm x.1)
        ((firstTreePatchEnum n).symm z.1) = ⟪W x, B z⟫_ℂ) ∧
      (∀ x, ‖W x‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
      (∀ z : FirstTreePatchLabel n, (S z.1.1).IsWhiteInterior z.1.2 → ‖B z‖ ≤ 1) ∧
      (∀ z : FirstTreePatchLabel n, ¬ (S z.1.1).IsWhiteInterior z.1.2 →
        ‖B z‖ ≤ 3 * (M₀ / u)) ∧
      ∀ z : FirstTreePatchLabel n, (S z.1.1).patch z.1.2 = none →
        ‖B z‖ ≤ M₀ / u := by
  classical
  intro ST Q K₀ mf A G
  let M := torusFirstStepModeQuotientEquiv T
  let base := QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
    (torusFirstStepModeCoordinates (honeycombOffset 2))
  let mi := fun k => (sourceFastSetup F z₀).mu k * mf k
  obtain ⟨W, B₀, V₀, ho, hi, hW', hV₀, hB₀⟩ :=
    physicalTorusUVNativeFast_correctGram_of_chartBounds T y F z₀ O hO I E hI hE
      hmap hderiv hcapD hcapJ j₀ M₀ u hM hu hm
  let white (x : FirstTreePatchLabel n) := M ((ST x.1.1).white x.1.2).val.1
  let black (v : V) (j : Fin (n v)) := M ((ST v).black j).val.1
  let B (z : FirstTreePatchLabel n) := if (S z.1.1).IsWhiteInterior z.1.2 then V₀ (white z - base)
    else ∑ j, A z.1.1 j z.1.2 • B₀ (black z.1.1 j)
  refine ⟨fun x => W (white x), B, ?_, fun _ => hW' _, ?_, ?_, ?_⟩
  · intro x z
    have heq : G ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm z.1) =
        ∑ j, A z.1.1 j z.1.2 * (torusFirstStepModeGauge y *
          torusFirstStepMovingPeriodicRow T y mf (white x - black z.1.1 j)) := by
      simpa only [G, white, black, torusFirstTreesMovingPhysicalFastRow, map_sub]
        using torusFirstTrees_movingSelectedCovariance_apply ST w y mf x.1 z.1
    rw [heq]
    by_cases hz : (S z.1.1).IsWhiteInterior z.1.2
    · rw [show B z = V₀ (white z - base) from ite_eq_left hz]
      obtain ⟨hp, hslots⟩ := torusFirstTrees_movingFatSelection_interior T (a z.1.1) (b z.1.1)
        (P z.1.1) (S z.1.1) (hB z.1.1) (hW z.1.1) z.1.2 hz
      have h := torusFirstTrees_movingFatPatchColumn_eq (ST z.1.1) w y hy₀ hy₁ hy₂
        z.1.2 hp hslots mf (white x)
      rw [← hmu] at h
      have hshift : white x - white z + base = white x - (white z - base) := by abel
      exact h.trans ((congrArg (torusFirstStepMovingPeriodicRow T y mi) hshift).trans (hi _ _))
    · rw [show B z = ∑ j, A z.1.1 j z.1.2 • B₀ (black z.1.1 j) from ite_eq_right hz]
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_smul_right, ho]
  · intro z hz
    rw [show B z = V₀ (white z - base) from ite_eq_left hz]
    exact hV₀ _
  · intro z hz
    rw [show B z = ∑ j, A z.1.1 j z.1.2 • B₀ (black z.1.1 j) from ite_eq_right hz]
    have hy (i : Fin 3) : ‖y i‖ = 1 := by
      fin_cases i
      · simp [hy₀]
      · exact hy₁
      · exact hy₂
    exact torusFirstTrees_fatPatchColumn_norm_le (ST z.1.1) w y hy
      (fun j => B₀ (black z.1.1 j)) (M₀ / u)
      (div_nonneg hM.le hu.le) (fun j => hB₀ _) z.1.2

  · intro z hz
    have hnot (h : (S z.1.1).IsWhiteInterior z.1.2) : False := by
      have hp := (torusFirstTrees_movingFatSelection_interior T (a z.1.1) (b z.1.1)
        (P z.1.1) (S z.1.1) (hB z.1.1) (hW z.1.1) z.1.2 h).1
      exact hp hz
    rw [show B z = ∑ j, A z.1.1 j z.1.2 • B₀ (black z.1.1 j) from ite_eq_right hnot]
    rw [Finset.sum_eq_single z.1.2]
    · have hz' : (ST z.1.1).patch z.1.2 = none := hz
      simpa [A, rgTorusPatchMatrix, hz'] using hB₀ (black z.1.1 z.1.2)
    · intro j _ hj
      by_cases hp : (ST z.1.1).patch j = none
      · simp [A, rgTorusPatchMatrix, hp, hj]
      · have hz' : (ST z.1.1).patch z.1.2 = none := hz
        simp [A, rgTorusPatchMatrix, hp, Ne.symm hp, hz']
    · simp

end TiltedIsing.Impl.RG.Packet3

