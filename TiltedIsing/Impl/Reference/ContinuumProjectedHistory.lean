-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumProjectedReanchor
public import TiltedIsing.Impl.Reference.ContinuumProjectedRootWeight
public import TiltedIsing.Impl.Reference.ContinuumProjectedSelectedLine
import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
import Mathlib.Tactic

/-! # Signed coefficient of a centered marked planar placement -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem relativeSteinerWeight_eq {O : Type*} [Fintype O]
    (κ s : ℝ) (p : O → ℝ × ℝ) (o₀ : O) :
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => s • (p o - p o₀))) =
      ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => s • p o)) := by
  simp_rw [smul_sub, sub_eq_add_neg, add_comm (s • p _) (-(s • p o₀))]
  let d : DecidableEq (ℝ × ℝ) := inferInstance
  change ENNReal.ofReal (@referenceUV_steinerTupleWeight O _ _ _ d κ
    (fun o => -(s • p o₀) + s • p o)) =
    ENNReal.ofReal (@referenceUV_steinerTupleWeight O _ _ _ d κ (fun o => s • p o))
  rw [show d = Classical.decEq _ from Subsingleton.elim _ _]
  exact congrArg ENNReal.ofReal
    (referencePlanar_steinerTupleWeight_translate κ (-(s • p o₀)) (fun o => s • p o))

private theorem reanchoredSegment_productWeight_le {n : ℕ} {J : Fin n → Type*}
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    {κ s a : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (root : Fin n) (x : (ℝ × ℝ) × (ℝ × ℝ)) (pin mov : Fin 2)
    (v Δ : ∀ k, J k → ℝ × ℝ)
    (hroot : ∀ h, v root h = 0)
    (hΔroot : ∀ h, Δ root h = 0 ∨ Δ root h = (![x.1, x.2] : Fin 2 → ℝ × ℝ) mov -
      (![x.1, x.2] : Fin 2 → ℝ × ℝ) pin)
    (hΔout : ∀ k, k ≠ root → ∀ h, Δ k h = 0) :
    (∏ k, ENNReal.ofReal (referenceUV_steinerTupleWeight κ
      (fun h => s • (v k h + a • Δ k h)))) ≤
      (∏ k ∈ Finset.univ.erase root,
        ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun h => s • v k h))) *
        continuumSourceJetWeight κ s x := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
  apply mul_le_mul'
  · apply le_of_eq
    apply Finset.prod_congr rfl
    intro k hk
    simp only [hΔout k (Finset.ne_of_mem_erase hk), smul_zero, add_zero]
  · simp only [hroot, zero_add]
    exact continuumSource_reanchoredSegment_weight_le hκ hs hs.le le_rfl ha x pin mov (Δ root) hΔroot

/-- A weighted bound on the signed density difference at each incoming
configuration controls the variation of the outgoing coefficient.
The two densities use the same retained-position map. -/
theorem pinnedHistoryPushforward_sub_variation_le_of_sections
    {X Y O : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace O]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (m : Measure Y) [SigmaFinite m]
    (D₁ D₀ : X × Y → ℂ) (hD₁ : Measurable D₁) (hD₀ : Measurable D₀)
    (hD₁i : Integrable D₁ (μ.variation.prod m)) (hD₀i : Integrable D₀ (μ.variation.prod m))
    (keep : X × Y → O) (hkeep : Measurable keep) (W : O → ℝ≥0∞) (hW : Measurable W)
    (M : X → ℝ≥0∞) (hM : Measurable M) (factor : ℝ≥0∞)
    (hBound : ∀ y : X, (∫⁻ z, ‖D₁ (y,z) - D₀ (y,z)‖ₑ * W (keep (y,z)) ∂m) ≤ M y * factor) :
    (∫⁻ y, W y ∂(pinnedHistoryPushforward μ m D₁ keep -
      pinnedHistoryPushforward μ m D₀ keep).variation) ≤
      (∫⁻ y, M y ∂μ.variation) * factor := by
  refine (pinnedHistoryPushforward_sub_variation_le μ m D₁ D₀ hD₁ hD₀ hD₁i hD₀i keep hkeep W hW).trans ?_
  have hMeas : Measurable (fun p : X × Y => ‖D₁ p - D₀ p‖ₑ * W (keep p)) :=
    ((hD₁.sub hD₀).enorm).mul (hW.comp hkeep)
  calc
    _ = ∫⁻ y, (∫⁻ z, ‖D₁ (y,z) - D₀ (y,z)‖ₑ * W (keep (y,z)) ∂m) ∂μ.variation :=
      lintegral_prod (fun p : X × Y => ‖D₁ p - D₀ p‖ₑ * W (keep p)) hMeas.aemeasurable
    _ ≤ ∫⁻ y, M y * factor ∂μ.variation := lintegral_mono hBound
    _ = _ := lintegral_mul_const _ hM

/-- At fixed ordinary block coordinates, the finite displacement of the
centered atom costs its first moment times the differentiated spanning
line mass. The retained positions are measured relative to their
specified anchor on the common signed placement (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedPlanarShell_centeredSelectedHistory_section_le
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q d n : ℕ} {J : Fin (r+1) → Type*} [∀ i, Fintype (J i)]
        [∀ i, Nonempty (J i)] {O : Type*} [Fintype O] [Nonempty O]
        (root : Fin (r+1)) (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
        (b w : Fin q → Σ i, J i) (χ ψ : Fin q → ℤˣ)
        (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (hb : A.blackVertex = fun k => (b k).1) (hw : A.whiteVertex = fun k => (w k).1)
        (H : JetKernelOneStepCompatibleHistories S.toList A.blackVertex A.whiteVertex)
        (v Δ : ∀ i, J i → ℝ × ℝ) (out : O → Σ i, J i) (anchor : O)
        (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
        (mark : Fin S.toList.length) (black : Bool)
        (x : (ℝ × ℝ) × (ℝ × ℝ)) (pin mov : Fin 2),
        let s := ((2 : ℝ) ^ j)⁻¹
        let pos : Fin 2 → ℝ × ℝ := ![x.1, x.2]
        let δ := pos mov - pos pin
        let i := jetKernelOneStepHistoryBlackEmbedding H.val mark
        let l := jetKernelOneStepHistoryWhiteEmbedding H.val mark
        let p (v₀ : ∀ i, J i → ℝ × ℝ) (y : Fin (r+1) → ℝ × ℝ) (k : Σ i, J i) :=
          v₀ k.1 k.2 + y k.1
        let F (a : (Σ i, J i) → ℝ × ℝ) := referenceUV_markedDensity A id id e
          (absorbedPlanarShellCovariance P c j z (fun k => (χ k, a (b k)))
            (fun k => (ψ k, a (w k)))) u S H.val
        let D₁ y := F (p (fun k h => v k h + Δ k h) y)
        let D₀ y := F (p v y)
        let M := ∏ k ∈ Finset.univ.erase root,
          ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun h => s • v k h))
        let K := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
        let Γ := (192 * c / (Real.pi ^ 2 * P.sqrtDisc)) * s
        (∀ h, v root h = 0) →
        (∀ h, Δ root h = 0 ∨ Δ root h = δ) →
        (∀ k, k ≠ root → ∀ h, Δ k h = 0) →
        (∀ k, Δ (b k).1 (b k).2 = if black && (k == i) then δ else 0) →
        (∀ k, Δ (w k).1 (w k).2 = if (!black) && (k == l) then δ else 0) →
        (∀ o, Δ (out o).1 (out o).2 = 0) →
        (∫⁻ y, ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun o => s • (p v y (out o) - p v y (out anchor)))) *
          ‖D₁ y - D₀ y‖ₑ ∂referencePlanar_pinnedPi root) ≤
          M * (continuumSourceJetWeight κ s x *
            ((ENNReal.ofReal B * ENNReal.ofReal (B/s) ^ (r-1)) *
              ENNReal.ofReal ((‖x.1‖ + ‖x.2‖) * Γ ^ (q-S.toList.length) * K))) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := absorbedPlanarShell_placedHistory_selectedDifference_le P hc
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro j z hz κ hκ hk r q d n J _ _ O _ _ root S hS b w χ ψ A hb hw H
    v Δ out anchor e u mark black x pin mov s pos δ i l p F D₁ D₀ M K Γ hroot hΔroot hΔout hblack hwhite hout
  have hs : 0 < s := by dsimp [s]; positivity
  have hgeom (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
      (∏ k, ENNReal.ofReal (referenceUV_steinerTupleWeight κ
        (fun h => s • (v k h + a • Δ k h)))) ≤ M * continuumSourceJetWeight κ s x :=
    reanchoredSegment_productWeight_le hκ hs ha root x pin mov v Δ hroot hΔroot hΔout
  have h := hmass j z hz κ s hκ hk hs.le le_rfl root S hS b w χ ψ A hb hw H
    v Δ out e u mark black δ (M * continuumSourceJetWeight κ s x) hblack hwhite hout hgeom
  have hδ := continuumSource_reanchored_displacement_le x pin mov
  have hδ' : ‖δ‖ * Γ ^ (q - S.toList.length) * K ≤
      (‖x.1‖ + ‖x.2‖) * Γ ^ (q - S.toList.length) * K := by
    have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity [P.sqrtDisc_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ (pow_nonneg hΓ _)) (norm_nonneg _)
  simp_rw [relativeSteinerWeight_eq κ s (fun o => p v _ (out o)) anchor]
  simp only [zero_smul, one_smul, add_zero] at h
  refine (show _ ≤ _ from h).trans ?_
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hδ')))

end TiltedIsing.Impl.Reference.Packet7R1
