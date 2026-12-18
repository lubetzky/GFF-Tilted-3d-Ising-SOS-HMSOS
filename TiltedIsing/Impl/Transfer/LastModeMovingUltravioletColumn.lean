-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletImage
public import TiltedIsing.Impl.RG.FirstStepFamilyPatch
import TiltedIsing.Impl.RG.TorusFirstTreesFatInteriorKernel
import Mathlib.Tactic

/-! # The planar kernel of a moving selected image column -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

/-- At a regular cut-open input, an entire selected moving fast column
is one planar patch column at each period image. The gauge factors
out after the slot sum, so the image budget can use the three-neighbour
stencil independently of the size of the patch (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingSelectedColumnImage_eq_planarKernel
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      (torusEntropyPatches_cutOpenSelectedPattern T a b P).black)
    (hW : Set.range S.white =
      (torusEntropyPatches_cutOpenSelectedPattern T a b P).white)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (j : Fin n) (v : HexCoord) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ p, S.patch j = some p →
      ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (γ : torusFirstStepModePeriodLattice T) :
    let ST := torusEntropyPatches_quotientPatchSupport T a b P S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter y
    let x := firstBalanceBlackCentre S j - R (-v)
    (∑ i, K i j * lastMode_movingFastPairImage T F z y (S.black i) v γ) =
      ((τ (R v))⁻¹ * witnessMovingPhysicalColumnPhase y S j) *
        (τ⁻¹ γ.val * firstStepFamilyBlackKernel S w
          (dressedSourceFastSpatialMatrixElement F z) j (x + γ.val)) := by
  classical
  intro ST K R τ x
  let g := torusFirstStepModeGauge y
  let f (u : HexCoord) := dressedSourceFastSpatialMatrixElement F z (R u - R (-v) + γ.val)
  have hmode (i : Fin n) : R (v - S.black i) = R (-S.black i) - R (-v) := by
    rw [← map_sub, neg_sub_neg]
  have hfactor : (∑ i, K i j * lastMode_movingFastPairImage T F z y (S.black i) v γ) =
      ((τ (R v))⁻¹ * g * τ⁻¹ γ.val) * ∑ i, K i j * (τ (R (S.black i)) * f (-S.black i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold lastMode_movingFastPairImage
    change _ * (((τ (R v))⁻¹ * (g * τ (R (S.black i)))) *
      (τ⁻¹ γ.val * dressedSourceFastSpatialMatrixElement F z (R (v - S.black i) + γ.val))) = _
    rw [hmode]
    dsimp only [f]
    ring
  have hkernel : firstStepFamilyBlackKernel S w (dressedSourceFastSpatialMatrixElement F z) j
      (x + γ.val) = ∑ i, selectedPatchMatrix S w i j * f (-S.black i) := by
    unfold firstStepFamilyBlackKernel
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (selectedPatchMatrix S w i j * ·)
    apply congrArg (dressedSourceFastSpatialMatrixElement F z)
    change R (-S.black i) - (firstBalanceBlackCentre S j -
      (firstBalanceBlackCentre S j - R (-v) + γ.val)) = _
    abel
  rw [hfactor, hkernel]
  cases hpatch : S.patch j with
  | none =>
    have hST : ST.patch j = none := hpatch
    have hK (i : Fin n) : K i j = if i = j then 1 else 0 := by
      by_cases hi : i = j
      · subst i
        simp [K, rgTorusPatchMatrix, hST]
      · by_cases hpi : ST.patch i = none
        · simp [K, rgTorusPatchMatrix, hpi, hi]
        · simp [K, rgTorusPatchMatrix, hST, hpi, Ne.symm hpi, hi]
    simp only [hK, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [firstIntegrationPatch_column_complement S w j _ hpatch]
    simp only [witnessMovingPhysicalColumnPhase, hpatch, ite_true]
    ring
  | some p =>
    have hc := torusFirstTrees_fatPatchColumn_chartGauge T a b P S hB hW w y hy0 hy1 hy2
      j p hpatch V hchart (hmem p hpatch) f
    simp only [torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2] at hc
    change (∑ i, K i j * (τ (R (S.black i)) * f (-S.black i))) =
      (g⁻¹ * τ (R (S.white j - honeycombOffset 2))) *
        ∑ i, selectedPatchMatrix S w i j * f (-S.black i) at hc
    rw [hc, show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl, sub_zero]
    simp only [witnessMovingPhysicalColumnPhase, hpatch, Option.some_ne_none, ite_false]
    have hg : g ≠ 0 := Complex.exp_ne_zero _
    field_simp [hg] <;> ring

/-- Uniform weighted absolute mass of the planar column in the regular
moving image formula. The weight measures the actual lifted column
displacement and the constant is independent of the patch size
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarColumn_weightedL1_le
    (F : DressedDispersionSourceFastFamily) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (w : LiquidHoneycombWeights) (n t : ℕ) (S : SelectedPatchSupport n t) (j : Fin n),
        let f := firstStepFamilyBlackKernel S w (dressedSourceFastSpatialMatrixElement F z) j
        Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖) ∧
          firstIntegrationExternalWeightedL1 a f ≤ C := by
  obtain ⟨A, b, hA, hb, hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨M, hM, hweighted⟩ := infraredWeightedL1_le_of_decay b 1 hb one_pos
  refine ⟨b / 2, 3 * Real.exp (b / 2) * (M * A), by positivity, by positivity, ?_⟩
  intro z w n t S j f
  let k := dressedSourceFastSpatialMatrixElement F z
  obtain ⟨hs, hm⟩ := hweighted 1 A one_pos le_rfl hA.le k
    (by simpa only [k, one_mul] using hdecay z)
  have hsum : Summable (fun x => firstIntegrationSpatialWeight (b / 2) x * ‖k x‖) := by
    simpa only [firstIntegrationSpatialWeight, one_mul] using hs
  have hmass : firstIntegrationExternalWeightedL1 (b / 2) k ≤ M * A := by
    simpa only [firstIntegrationExternalWeightedL1, infraredWeightedL1,
      firstIntegrationSpatialWeight, one_mul, one_pow, div_one] using hm
  obtain ⟨hcol, hcost⟩ := firstStepFamilyBlackKernel_weightedL1_le S w k j
    (b / 2) (by positivity) hsum
  exact ⟨hcol, hcost.trans (mul_le_mul_of_nonneg_left hmass (by positivity))⟩

/-- Bounds for the actual moving fast columns and multiplier. The three
numbers can be chosen before the family in a compact-weight application. -/
structure LastModeMovingFastBounds (F : DressedDispersionSourceFastFamily)
    (a₀ C₀ Cfast : ℝ) : Prop where
  exponent_pos : 0 < a₀
  column_pos : 0 < C₀
  multiplier_nonneg : 0 ≤ Cfast
  column : ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (w : LiquidHoneycombWeights) (n t : ℕ) (S : SelectedPatchSupport n t) (j : Fin n),
    let f := firstStepFamilyBlackKernel S w (dressedSourceFastSpatialMatrixElement F z) j
    Summable (fun x => firstIntegrationSpatialWeight a₀ x * ‖f x‖) ∧
      firstIntegrationExternalWeightedL1 a₀ f ≤ C₀
  multiplier : ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
    ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ Cfast

/-- The bounds on the fast covariance of a single moving family. -/
theorem lastMode_movingFastBounds (F : DressedDispersionSourceFastFamily) :
    ∃ a₀ C₀ Cfast, LastModeMovingFastBounds F a₀ C₀ Cfast := by
  obtain ⟨a₀, C₀, ha₀, hC₀, hcolumn⟩ := lastMode_movingPlanarColumn_weightedL1_le F
  obtain ⟨Cfast, hCfast, hmultiplier⟩ := F.movingFastCovariance_uniformBound
  exact ⟨a₀, C₀, Cfast, ha₀, hC₀, hCfast, hcolumn, hmultiplier⟩

end TiltedIsing.Impl.Transfer
