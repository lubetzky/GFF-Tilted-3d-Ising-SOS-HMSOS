-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartActivity
import TiltedIsing.Impl.RG.FirstTreesActualActivity

/-! # The interaction and free-edge activity on one UV source chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical ENNReal

/-- Extend the interaction charts by the ordinary chart on each original free edge. -/
@[expose] noncomputable def uvSourcedPatchChart {T : RGTorusShape}
    {J : Finset (RGTorusEdgeOrbit T)}
    (chart : ∀ p : TorusFirstTreesInput T ∅, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p)) :
    ∀ p : TorusFirstTreesInput T J, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p)
  | .inl P, tag => chart (.inl P) tag
  | .inr e, _ => TorusFirstTreesInputChart.ordinary (torusFirstTreesInputPattern (.inr e))

/-- The extension preserves the determinant condition for all active input tags. -/
theorem uvSourcedPatchChart_det_ne_zero_of_empty
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (chart : ∀ p : TorusFirstTreesInput T ∅, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT w y tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w y).det‖ ≠ 0)
    (p : TorusFirstTreesInput T J) (tag : Bool)
    (hp : vacuumTorusEndpointSplitMass Q hT w y tag p ≠ 0) :
    ‖((uvSourcedPatchChart chart p tag).patchMatrix w y).det‖ ≠ 0 := by
  cases p with
  | inl P => exact hdet (.inl P) tag hp
  | inr e =>
    rw [uvSourcedPatchChart, TorusFirstTreesInputChart.ordinary_patchMatrix,
      Matrix.det_one, norm_one]
    exact one_ne_zero

/-- The rooted interaction budget and the charged free-edge budget add on the
same chart, with the diameter and outgoing degree prices charged before summation. -/
theorem physicalT3_uvSourcedChartActivity_le_of_empty
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (chart₀ : ∀ p : TorusFirstTreesInput T ∅, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {a η M κ s t K v σ : ℝ}
    (ha : 0 ≤ a) (hη : 0 < η) (hM : 0 ≤ M) (hv : 0 ≤ v)
    (hσ : 4 * κ * Real.sqrt s + 2 * (t*K) ≤ σ)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (δ : ℝ≥0∞)
    (hroot : (∑' p : TorusFirstTreesInput T ∅,
      if x ∈ torusFirstTreesInputSupport p then
        (ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize p)) *
          ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart₀ p)) *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) :
    let chart := uvSourcedPatchChart (J := J) chart₀
    let B := 1 + (4 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
    let c := 4 * κ * Real.sqrt s + 2 * (t*K) + 2 * v
    (∑' p : TorusFirstTreesInput T J, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport p).card)) *
        (ENNReal.ofReal (Real.exp ((t*K) *
          (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
          ENNReal.ofReal ((if p.isRight then a else 1) *
            uvUnaryTorusPatchActivity Q hT w y η M chart p))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ + 3 * ENNReal.ofReal (Real.exp c * (a * (Real.exp η * B))) := by
  intro chart B c
  simp_rw [physicalT3_uvSourcedChartActivity_eq_sizeWeight _ _ _ _ _ _ _ hv]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  refine add_le_add (?_ : _ ≤ δ) ?_
  · let emb : RGTorusPattern T → TorusFirstTreesInput T ∅ := Sum.inl
    calc
      _ ≤ ∑' P : RGTorusPattern T,
          if x ∈ torusFirstTreesInputSupport (emb P) then
            (ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize (emb P))) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart₀ (emb P))) *
              TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
                (torusFirstTreesInputSupport (emb P))
          else 0 := by
        apply ENNReal.tsum_le_tsum
        intro P
        by_cases hx : x ∈ rgTorusPatternSupport P
        · let n := (P.val.card : ℝ)
          have hn : 0 ≤ n := Nat.cast_nonneg _
          have hcard : ((rgTorusPatternSupport P).card : ℝ) = 2*n := by
            rw [rgTorusPatternSupport_card, Nat.cast_mul]
            rfl
          simp only [emb, torusFirstTreesInputSupport, hx, ite_true, Sum.isRight_inl, Bool.false_eq_true,
            ite_false, one_mul, firstTreeExpWeight_ofReal _ hv, hcard]
          change ENNReal.ofReal (Real.exp (c*n)) *
              ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart₀ (.inl P)) ≤ _
          have hcost : c*n ≤ σ*n + v*(2*n) := by
            dsimp only [c]
            nlinarith [mul_le_mul_of_nonneg_right hσ hn]
          calc
            _ ≤ ENNReal.ofReal (Real.exp (σ*n + v*(2*n))) *
                ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart₀ (.inl P)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hcost)) le_rfl
            _ = _ := by
              rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
              exact mul_right_comm _ _ _
        · simp [emb, torusFirstTreesInputSupport, hx]
      _ ≤ δ := (ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective _).trans hroot
  · simpa only [torusFirstTreesInputSupport, vacuumTorusInputSize, Sum.isRight_inr,
      ite_true, mul_one] using
      (physicalT3_uvSourcedChartFreeActivity_le Q hT w y hy chart (fun _ _ => rfl)
        (σ := c) ha hη hM x)

end TiltedIsing.Impl.RG.Packet3
