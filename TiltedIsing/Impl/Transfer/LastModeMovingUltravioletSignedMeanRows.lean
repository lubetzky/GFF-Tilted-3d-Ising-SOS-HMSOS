-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedLog
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteGrouping
import Mathlib.Tactic

/-! # Averaging signed rows of the actual reflected logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ComplexConjugate

set_option backward.isDefEq.respectTransparency false in
/-- At each order, the translation-averaged signed site rows give the
dual of the actual moving ultraviolet logarithm. The average is an
identity of complete exterior words on the reflected grid
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedReflection_meanRows
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (order : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let y' (i : Fin 3) := conj (y i)
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y')⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b j := !(out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let W := S.ultravioletSiteLog β ξ hT cut r out order
    let φ := lastModeSpatialGridMap y rB rW out grid p
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    let K := lastMode_ultravioletGroupedSiteRows b x coeff
    let ψ (a : JetLeg) (z : HexCoord ⧸ Γ) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid') a.1 a.2 z
    (∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg,
      ∑ z : Fin (k + 2) → HexCoord ⧸ Γ, lastModeUltravioletMeanRows Γ K k a z •
        ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i))) =
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
        (W - grassmannScalarPart d W • 1) := by
  intro Γ y' grid' τ rB rW b x W φ coeff K ψ
  let dual := firstBulkDualGeneratorMap m
  have hgroup (u : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
      let b' j := !(u j).2
      let x' j := -torusFirstStepModeQuotientEquiv T (u j).1
      let W' := S.ultravioletSiteLog β ξ hT cut r u order
      let coeff' (U : Finset (Fin (2 * d))) :=
        (∏ j ∈ U, if b' j then 1 else -torusFirstStepModeGauge y) *
          ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W')
      (∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg,
        ∑ z : Fin (k + 2) → HexCoord ⧸ Γ,
          lastMode_ultravioletGroupedSiteRows b' x' coeff' k a z •
            ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i))) =
        ExteriorAlgebra.map (dual.comp (lastModeSpatialGridMap y rB rW u grid p))
          (W' - grassmannScalarPart d W' • 1) := by
    intro b' x' W' coeff'
    rw [lastMode_ultravioletGroupedSiteRows_sum Γ b' x' coeff' ψ,
      S.ultravioletSignedReflection_log h₀ h₁ h₂ β ξ hT cut r u grid p order]
    apply Finset.sum_subset
    · intro U hU
      simp only [Finset.mem_filter, true_and, Finset.mem_univ] at hU
      exact Finset.mem_erase.mpr ⟨by intro h; simp [h] at hU, Finset.mem_univ _⟩
    · intro U hU hU'
      have hne := (Finset.mem_erase.mp hU).1
      have hlo : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hhi : ¬ 2 ≤ U.card := fun h => hU' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hcard : U.card = 1 := by omega
      have hz : (monomialBasis d).coord U W' = 0 := by
        by_contra h
        have hb := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r u order U h
        have hs := Finset.card_filter_add_card_filter_not (s := U) (fun j => (u j).2 = true)
        simp only [Bool.eq_false_eq_not_eq_true] at hs
        omega
      simp only [coeff', hz, mul_zero, zero_smul]
  apply ultravioletMeanRows_sum
  intro t
  let e := torusFirstStepModeQuotientEquiv T
  let shift := e.symm t
  let out' := out.trans (lastModeUltravioletVertexShift T shift)
  let iota := out'.trans out.symm
  have hout : out ∘ iota = out' := funext fun i => out.apply_symm_apply (out' i)
  have hlog : S.ultravioletSiteLog β ξ hT cut r out' order = W :=
    S.ultravioletSiteLog_shift hβ hξ hT cut r out shift order
  have hW : ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota)
      (W - grassmannScalarPart d W • 1) = W - grassmannScalarPart d W • 1 := by
    rw [map_sub, map_smul, map_one]
    change ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota)
      (S.ultravioletSiteLog β ξ hT cut r out order) - _ = _
    rw [← S.ultravioletSiteLog_comp β ξ hT cut r out iota order, hout, hlog]
  have hφ : (lastModeSpatialGridMap y rB rW out' grid p).comp
      (torusFirstStepGeneratorPullback iota) = φ := by
    rw [← hout]
    exact ultravioletSpatialGridMap_comp y rB rW out grid p iota
  have hx : (fun j => -e (out' j).1) = fun j => x j + -t := by
    funext j
    change -e ((out j).1 + shift) = -e (out j).1 + -t
    rw [map_add, neg_add, e.apply_symm_apply]
  have h := hgroup out'
  dsimp only at h
  rw [hlog, hx] at h
  simp_rw [show (fun j => !(out' j).2) = b from rfl] at h
  simp_rw [ultravioletGroupedSiteRows_add, sub_neg_eq_add] at h
  erw [h]
  conv => lhs; rw [← hW, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    LinearMap.comp_assoc, hφ]

end TiltedIsing.Impl.Transfer
