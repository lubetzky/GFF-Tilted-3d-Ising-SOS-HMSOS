-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletForestRate
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletColumn
import Mathlib.Tactic

/-! # Absolute winding mass of a marked moving residual column -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers
open scoped BigOperators

private theorem lastMode_jetShellSite_add (x y : HexCoord) :
    jetShellSite (x + y) = jetShellSite x + jetShellSite y := by
  apply Complex.ext <;> simp [jetShellSite]

private theorem lastMode_jetShellSite_sub (x y : HexCoord) :
    jetShellSite (x - y) = jetShellSite x - jetShellSite y := by
  apply Complex.ext <;> simp [jetShellSite]

private theorem lastMode_jetShellSite_norm (x : HexCoord) :
    ‖jetShellSite x‖ = momentumNorm (x.1, x.2) := by
  simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]

/-- A selected planar patch column on the actual lifted BBF forest
has nonprincipal image mass bounded by the winding rate times the
two-path weights. The exponent may be reduced to fit the pattern
reserve and the weighted tree-line norms. The result covers long lifts
using the uniform weighted column mass and the port-to-port bound on each input.
At a regular chart this is the absolute mass of the actual moving
residual column by `lastMode_movingSelectedColumnImage_eq_planarKernel`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingForest_residualColumn_le_of_liftedPorts_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
      ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (hT : T ∈ A.tori)
      {m : ℕ} {n : Fin (m + 1) → ℕ}
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees (V := Fin (m + 1)))
      (rows columns : Fin S.toList.length → Σ v, Fin (n v))
      (_ : ∀ i, s((rows i).1, (columns i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
      (root : Fin (m + 1)) (black white : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
      (Z : Fin (m + 1) → rgPeriodLattice T.basis)
      (x₀ : ℂ) (budget : Fin (m + 1) → ℝ), (∀ v, 0 ≤ budget v) →
      ∀ (markRow markCol : Σ v, Fin (n v)) {t : ℕ}
      (patch : SelectedPatchSupport (n markCol.1) t)
      (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (w : LiquidHoneycombWeights),
      let B (i : Σ v, Fin (n v)) := black i.1 i.2 - torusFirstStepModeCoordinates (Z i.1).val
      let W (i : Σ v, Fin (n v)) := white i.1 i.2 - torusFirstStepModeCoordinates (Z i.1).val
      let P (v : Fin (m + 1)) :=
        {z | ∃ j, z = jetShellSite (B ⟨v, j⟩) ∨ z = jetShellSite (W ⟨v, j⟩)}
      x₀ ∈ P root →
      (∀ v x y, x ∈ P v → y ∈ P v → Real.sqrt ‖x - y‖ ≤ budget v) →
      let d := B markCol - W markRow
      let f := firstStepFamilyBlackKernel patch w (dressedSourceFastSpatialMatrixElement F z) markCol.2
      let tail (γ : torusFirstStepModePeriodLattice T) := if γ = 0 then 0 else ‖f (d + γ.val)‖
      Summable tail ∧
        (∑' γ, tail γ) ≤ C₀ * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (∏ v, Real.exp (2 * a * budget v)) *
            ∏ i, Real.exp (2 * a * Real.sqrt ‖jetShellSite (B (columns i) - W (rows i))‖) := by
  classical
  have hcols := hfast.column
  intro a ha haa₀ Ξ _ A T hT m n S hS rows columns hends root black white Z x₀ budget hb markRow markCol
    t patch z w B W P hx₀ hhop d f tail
  let r := a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))
  let PB := ∏ v, Real.exp (2 * a * budget v)
  let TB := ∏ i, Real.exp (2 * a * Real.sqrt ‖jetShellSite (B (columns i) - W (rows i))‖)
  let D := Real.exp (-r) * PB * TB
  let g (x : HexCoord) := firstIntegrationSpatialWeight a x * ‖f x‖
  let shift (γ : torusFirstStepModePeriodLattice T) := d + γ.val
  have hinj : Function.Injective shift := fun _ _ he => Subtype.ext (add_left_cancel he)
  have hg₀ x : 0 ≤ g x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  obtain ⟨hg₀', hG₀⟩ := hcols z w (n markCol.1) t patch markCol.2
  let g₀ (x : HexCoord) := firstIntegrationSpatialWeight a₀ x * ‖f x‖
  have hle (x : HexCoord) : g x ≤ g₀ x := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right haa₀ (Real.sqrt_nonneg _))
  have hg := hg₀'.of_nonneg_of_le hg₀ hle
  have hG : (∑' x, g x) ≤ C₀ := (hg.tsum_le_tsum hle hg₀').trans hG₀
  have hmass : Summable (g ∘ shift) := hg.comp_injective hinj
  have hsum : (∑' γ, (g ∘ shift) γ) ≤ C₀ :=
    (tsum_comp_le_tsum_of_inj (f := g) hg hg₀ hinj).trans hG
  have hD : 0 ≤ D := by
    dsimp only [D, PB, TB]
    positivity
  have hpoint (γ : torusFirstStepModePeriodLattice T) : tail γ ≤ D * (g ∘ shift) γ := by
    by_cases hγ : γ = 0
    · change (if γ = 0 then 0 else ‖f (d + γ.val)‖) ≤ D * g (shift γ)
      rw [ite_eq_left hγ]
      exact mul_nonneg hD (hg₀ (shift γ))
    · have h := lastMode_movingForest_modePeriodRate_le A hT S hS rows columns hends root black white Z
        x₀ budget hb markRow markCol a ha.le γ hγ hx₀ hhop
      have he : Real.exp r ≤ firstIntegrationSpatialWeight a (shift γ) * PB * TB := by
        change Real.exp r ≤ Real.exp (a * Real.sqrt ‖jetShellSite (B markCol) -
          jetShellSite (W markRow) + jetShellSite γ.val‖) * PB *
          ∏ i, Real.exp (2 * a * Real.sqrt
            ‖jetShellSite (B (columns i)) - jetShellSite (W (rows i))‖) at h
        simpa only [shift, d, TB, firstIntegrationSpatialWeight, ← lastMode_jetShellSite_norm,
          lastMode_jetShellSite_add, lastMode_jetShellSite_sub] using h
      have hr := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (-r))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hr
      have hD' : 1 ≤ D * firstIntegrationSpatialWeight a (shift γ) := by
        convert hr using 1
        dsimp only [D]
        ring
      change (if γ = 0 then 0 else ‖f (d + γ.val)‖) ≤
        D * (firstIntegrationSpatialWeight a (d + γ.val) * ‖f (d + γ.val)‖)
      rw [ite_eq_right hγ, ← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) hD'
  have hmajor := hmass.mul_left D
  have ht₀ (γ : torusFirstStepModePeriodLattice T) : 0 ≤ tail γ := by
    dsimp only [tail]
    split <;> positivity
  have ht : Summable tail := hmajor.of_nonneg_of_le ht₀ hpoint
  refine ⟨ht, ?_⟩
  calc
    (∑' γ, tail γ) ≤ ∑' γ, D * (g ∘ shift) γ := ht.tsum_le_tsum hpoint hmajor
    _ = D * (∑' γ, (g ∘ shift) γ) := tsum_mul_left
    _ ≤ D * C₀ := mul_le_mul_of_nonneg_left hsum hD
    _ = C₀ * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) * PB * TB := by
      dsimp only [D, r]
      rw [neg_mul]
      ring

private theorem lastMode_movingFastPairImage_translate
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (b w p : HexCoord) (γ : torusFirstStepModePeriodLattice T) :
    lastMode_movingFastPairImage T F z y (b + p) (w + p) γ =
      lastMode_movingFastPairImage T F z y b w γ := by
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let g := torusFirstStepModeGauge y
  unfold lastMode_movingFastPairImage
  rw [show w + p - (b + p) = w - b by abel]
  congr 1
  change (τ (R (w + p)))⁻¹ * (g * τ (R (b + p))) = (τ (R w))⁻¹ * (g * τ (R b))
  simp only [map_add, AddChar.map_add_eq_mul, mul_inv_rev]
  calc
    _ = ((τ (R p))⁻¹ * τ (R p)) * ((τ (R w))⁻¹ * (g * τ (R b))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (τ.val_isUnit (R p)).ne_zero, one_mul]

/-- The term in the actual lifted BBF residual matrix, before the forest
interpolation multiplier, has the absolute value of the planar regular
patch column at its lifted displacement. A simultaneous translation
removes the column input's lift without changing the covariance or its
phase (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingSelectedColumnImage_norm_at_lifts
    (T : RGTorusShape) (u v : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black = (torusEntropyPatches_cutOpenSelectedPattern T u v P).black)
    (hW : Set.range S.white = (torusEntropyPatches_cutOpenSelectedPattern T u v P).white)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (j : Fin n) (x : HexCoord) (V : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun p => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord p r)) : Set HexCoord)))
    (hmem : ∀ p, S.patch j = some p →
      ∀ i, S.patch i = some p → S.black i ∈ V ∧ S.white i ∈ V)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (pb pw : rgPeriodLattice T.basis) (γ : torusFirstStepModePeriodLattice T) :
    let ST := torusEntropyPatches_quotientPatchSupport T u v P S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let R := torusFirstStepModeCoordinates
    let c := (firstBalanceBlackCentre S j - R pb.val) - (R (-x) - R pw.val)
    ‖∑ i, K i j * lastMode_movingFastPairImage T F z y
      (S.black i + pb.val) (x + pw.val) γ‖ =
      ‖firstStepFamilyBlackKernel S w (dressedSourceFastSpatialMatrixElement F z) j (c + γ.val)‖ := by
  intro ST K R c
  let x' := x + pw.val - pb.val
  have hx : x + pw.val = x' + pb.val := (sub_add_cancel _ _).symm
  have hc : firstBalanceBlackCentre S j - R (-x') = c := by
    dsimp only [x', c]
    simp only [map_neg, map_sub, map_add]
    abel
  have hsum : (∑ i, K i j * lastMode_movingFastPairImage T F z y
      (S.black i + pb.val) (x + pw.val) γ) =
      ∑ i, K i j * lastMode_movingFastPairImage T F z y (S.black i) x' γ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hx, lastMode_movingFastPairImage_translate]
  rw [hsum]
  have h := lastMode_movingSelectedColumnImage_eq_planarKernel T u v P S hB hW
    w y hy₀ hy₁ hy₂ j x' V hchart hmem F z γ
  change (∑ i, K i j * lastMode_movingFastPairImage T F z y (S.black i) x' γ) = _ at h
  rw [h, hc]
  have hτ (p : HexCoord) : ‖(torusFirstStepOrientationCharacter y)⁻¹ p‖ = 1 :=
    torusFirstStepOrientationCharacter_norm y (-p)
  simp only [norm_mul, norm_inv, torusFirstStepOrientationCharacter_norm,
    inv_one, witnessMoving_physicalColumnPhase_norm, hτ, one_mul]

end TiltedIsing.Impl.Transfer
