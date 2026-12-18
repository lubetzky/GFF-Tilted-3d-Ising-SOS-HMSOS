-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
public import TiltedIsing.Impl.RG.FirstIntegrationSelectedContraction
public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchBound
public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchSelection
public import TiltedIsing.Impl.RG.TorusFirstTreesOccurrencePatchIdentification
import TiltedIsing.Impl.RG.FirstIntegrationBlackForms
import Mathlib.Tactic

/-! # Twisted periodizations of the interior black stencil

In a chart gauge the three coefficients are the physical liquid weights.
The local (K\zeta_d) and (Kg_{0,n}) identities therefore follow by
commuting the finite stencil with the absolutely convergent image series
(Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section
namespace TiltedIsing.Impl.RG

open Dimers Lozenge
open scoped BigOperators

/-- An absolutely summable planar kernel gives an absolutely summable
twisted image series at any lifted position. -/
private theorem summable_twistedImages
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable fun x => ‖f x‖) (x : ℤ × ℤ) :
    Summable (fun γ : Γ => τ γ * f (x + γ.val)) := by
  have hinj : Function.Injective (fun γ : Γ => x + γ.val) :=
    fun γ δ h => Subtype.ext (add_left_cancel h)
  apply Summable.of_norm
  simpa only [norm_mul, hτ, one_mul, Function.comp_def] using hf.comp_injective hinj

/-- The full local black stencil commutes with the twisted image sum. -/
theorem torusFirstTrees_twistedImageSum_stencil
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (hf : Summable fun x => ‖f x‖)
    (g : ℤ × ℤ → ℂ)
    (hg : ∀ x, (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      f (fatPatternSymbolNeighbor x r)) = g x) (x : ℤ × ℤ) :
    (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      firstStepTwistedImageSum Γ τ f (fatPatternSymbolNeighbor x r)) =
      firstStepTwistedImageSum Γ τ g x := by
  let F (r : Fin 3) (γ : Γ) :=
    (fatPatternSymbolWeight w r : ℂ) *
      (τ γ * f (fatPatternSymbolNeighbor x r + γ.val))
  have hF (r : Fin 3) : Summable (F r) :=
    (summable_twistedImages Γ τ hτ f hf _).mul_left _
  calc
    _ = ∑ r : Fin 3, ∑' γ : Γ, F r γ := by
      unfold firstStepTwistedImageSum F
      simp only [tsum_mul_left]
    _ = ∑' γ : Γ, ∑ r : Fin 3, F r γ := by
      symm
      exact Summable.tsum_finsetSum (fun r _ => hF r)
    _ = _ := by
      unfold firstStepTwistedImageSum
      apply tsum_congr
      intro γ
      have hshift (r : Fin 3) :
          fatPatternSymbolNeighbor x r + γ.val = fatPatternSymbolNeighbor (x + γ.val) r := by
        fin_cases r <;> simp [fatPatternSymbolNeighbor] <;> abel
      simp only [F, hshift, mul_left_comm _ (τ γ), ← Finset.mul_sum, hg]

/-- The full local black external stencil is exactly the periodized
(K\zeta_d) kernel at its column centre. -/
theorem torusFirstTrees_twistedInteriorExternal_eq
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1)
    (w : LiquidHoneycombWeights) (ζ : FirstParametersProfile) (d : ℝ) (hd : 0 < d)
    (hf : Summable fun x => ‖firstIntegrationExternalKernel w ζ.toFun d 0 x‖)
    (x : ℤ × ℤ) :
    (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      firstStepTwistedImageSum Γ τ (firstIntegrationExternalKernel w ζ.toFun d 0)
        (fatPatternSymbolNeighbor x r)) =
      firstStepTwistedImageSum Γ τ (firstIntegrationExternalKernel w ζ.toFun d 1) x :=
  torusFirstTrees_twistedImageSum_stencil Γ τ hτ w _ hf _
    (firstIntegrationExternalKernel_neighbor w ζ.gevrey.1
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ζ.support) d hd) x

/-- The full local fast stencil is the periodization of the identity
minus the cutoff. -/
theorem torusFirstTrees_twistedInteriorFast_eq
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1)
    (D : FirstIntegrationCutoff)
    (hf : Summable fun x => ‖firstIntegrationFastKernel D x‖)
    (x : ℤ × ℤ) :
    (∑ r : Fin 3, (fatPatternSymbolWeight D.weights r : ℂ) *
      firstStepTwistedImageSum Γ τ (firstIntegrationFastKernel D)
        (fatPatternSymbolNeighbor x r)) =
      firstStepTwistedImageSum Γ τ
        (fun x => latticeKroneckerDelta x - cutoffFourierKernel D x) x := by
  apply torusFirstTrees_twistedImageSum_stencil Γ τ hτ D.weights _ hf
  intro z
  simpa using firstIntegrationSelectedPatch_neighbor_contraction D z 0

/-- In a selected chart, the actual torus patch column sends the
gauge-adjusted black inputs to the planar patch column times one unit
output phase. This holds for boundary columns within the patch as well
as for interior columns. -/
theorem torusFirstTrees_fatPatchColumn_chartGauge
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (j : Fin n) (p : Fin t) (hj : S.patch j = some p)
    (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V)
    (f : HexCoord → ℂ) :
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := torusEntropyPatches_actualBerezinPatchKernel T w y
    let gB i := rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i))
    let gW := rgTorusLocalTwistGauge y
      (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))
    (∑ i, rgTorusPatchMatrix ST K i j * (gB i * f (-S.black i))) =
      ((torusFirstStepModeGauge y)⁻¹ * gW) *
        ∑ i, selectedPatchMatrix S (rgLiquidWeights_swapAC w) i j * f (-S.black i) := by
  classical
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : S.patch i = some p
  · have he := torusEntropyPatches_actualKernel_gaugeEntry T w y hy0 hy1 hy2 V hchart
      (S.black i) (S.white j) (hmem i hi).1 (hmem j hj).2
    have hg : rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [rgTorusLocalTwistGauge_norm_eq_one y _ hy1 hy2]
      exact one_ne_zero
    simp only [rgTorusPatchMatrix, torusEntropyPatches_quotientPatchSupport, selectedPatchMatrix,
      hi, hj, Option.some_ne_none, ite_false, ite_true]
    rw [he]
    field_simp [hg]
  · have hne : i ≠ j := fun h => hi (h ▸ hj)
    have hn : S.patch j ≠ S.patch i := by simpa [hj] using Ne.symm hi
    simp only [rgTorusPatchMatrix, torusEntropyPatches_quotientPatchSupport, selectedPatchMatrix,
      hne, hn, ite_false]
    split_ifs <;> simp

/-- For an interior column the local gauge stencil, applied to a
periodized kernel at the actual black slot positions, gives the
periodized transformed kernel at the white slot position. -/
theorem torusFirstTrees_localInteriorColumn_imageSum
    {n t : ℕ} (S : SelectedPatchSupport n t) (j : Fin n) (hj : S.IsWhiteInterior j)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ) (hτ : ∀ γ, ‖τ γ‖ = 1)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (hf : Summable fun x => ‖f x‖)
    (g : ℤ × ℤ → ℂ)
    (hg : ∀ x, (∑ r : Fin 3, (fatPatternSymbolWeight w r : ℂ) *
      f (fatPatternSymbolNeighbor x r)) = g x) (z : ℤ × ℤ) :
    (∑ i, selectedPatchMatrix S w i j *
      firstStepTwistedImageSum Γ τ f (selectedPatchFourierCoord (-S.black i) - z)) =
      firstStepTwistedImageSum Γ τ g (selectedPatchFourierCoord (-S.white j) - z) := by
  rw [firstIntegrationPatch_column_action S w j
    (fun x => firstStepTwistedImageSum Γ τ f (selectedPatchFourierCoord x - z)) hj.1]
  simp_rw [ite_eq_left (hj.2 _)]
  have hn (x : HexCoord) (r : Fin 3) :
      selectedPatchFourierCoord (honeycombNeighborCoord x r) - z =
        fatPatternSymbolNeighbor (selectedPatchFourierCoord x - z) r.rev := by
    fin_cases r <;> apply Prod.ext <;>
      simp [selectedPatchFourierCoord, honeycombNeighborCoord, fatPatternSymbolNeighbor, Fin.rev] <;>
      omega
  have hw (x : HexCoord) (r : Fin 3) :
      planeEdgeWeight w x (honeycombNeighborCoord x r) = fatPatternSymbolWeight w r.rev := by
    rw [planeEdgeWeight_neighbor]
    fin_cases r <;> simp [fatPatternSymbolWeight, Fin.rev]
  simp_rw [hn, hw]
  have he := torusFirstTrees_twistedImageSum_stencil Γ τ hτ w f hf g hg
    (selectedPatchFourierCoord (-S.white j) - z)
  norm_num [Fin.sum_univ_three, Fin.rev, SelectedPatchSupport.dual] at he ⊢
  linear_combination he

end TiltedIsing.Impl.RG
