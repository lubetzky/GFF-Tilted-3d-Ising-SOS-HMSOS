-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedWords
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBalance
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
import Mathlib.Tactic

/-! # The signed support readout of the actual moving ultraviolet logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ComplexConjugate

set_option backward.isDefEq.respectTransparency false in
/-- At every order of the actual zero-source moving logarithm, the dual
of the physical grid readout is the signed support polynomial used by
the reflected chart. The sum omits the scalar logarithm and assigns the
same sign and inverse radius as the reflected regular comparison
(§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedReflection_log
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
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
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
      (W - grassmannScalarPart d W • 1) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).erase ∅,
        let j := U.orderEmbOfFin rfl
        coeff U • ∑ w : Fin U.card → Fin 2, ExteriorAlgebra.ιMulti ℂ U.card
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid')
            (if b (j i) then jetBlackLabel (w i) else jetWhiteLabel (w i))
            JetMultiIndex.zero (x (j i))) := by
  intro Γ y' grid' τ rB rW b x W φ coeff
  let basis := monomialBasis d
  let term U := basis.coord U W • basis U
  have hsum := Finset.sum_erase_add (s := Finset.univ) term
    (Finset.mem_univ (∅ : Finset (Fin (2 * d))))
  rw [show ∑ U, term U = W from basis.sum_repr W] at hsum
  have h₀term : term ∅ = grassmannScalarPart d W • 1 := by
    dsimp only [term, basis]
    rw [monomialBasis_empty]
    rfl
  rw [h₀term, ← eq_sub_iff_add_eq] at hsum
  rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro U _
  let e := (U.orderEmbOfFin rfl).toEmbedding
  have hmap : Finset.univ.map e = U := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change j ∈ Set.range (U.orderEmbOfFin rfl) ↔ j ∈ U
    rw [Finset.range_orderEmbOfFin]
    rfl
  by_cases hU : basis.coord U W = 0
  · simp only [term, hU, zero_smul, map_zero]
    change 0 = (_ * (_ * basis.coord U W)) • _
    rw [hU, mul_zero, mul_zero, zero_smul]
  have hUbal := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r out order U hU
  have hfilter (v : Bool) :
      (Finset.univ.filter (fun i => b (e i) = v)).card = (U.filter (fun i => b i = v)).card := by
    have hf := Finset.filter_map (s := (Finset.univ : Finset (Fin U.card))) (f := e)
      (p := fun i => b i = v)
    rw [hmap] at hf
    simpa only [Finset.card_map, Function.comp_apply] using (congrArg Finset.card hf).symm
  have hbal :
      (Finset.univ.filter (fun i => b (e i) = true)).card =
        (Finset.univ.filter (fun i => b (e i) = false)).card := by
    rw [hfilter, hfilter]
    simpa only [b, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true] using hUbal.symm
  have hword : basis U =
      ExteriorAlgebra.ιMulti ℂ U.card (fun i => (Pi.single (e i) 1 : GeneratorSpace d)) := by
    dsimp only [basis]
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card)]
    simp only [← Pi.basisFun_apply]
    rfl
  change ExteriorAlgebra.map _ (basis.coord U W • basis U) = _
  rw [map_smul, hword, lastMode_ultravioletSignedReflection_word y h₀ h₁ h₂ r cut out grid p e hbal,
    smul_smul]
  have hprod :
      (∏ i, if b (e i) then (1 : ℂ) else -torusFirstStepModeGauge y) =
      ∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y := by
    have hh := Finset.prod_map Finset.univ e (fun i => if b i then (1 : ℂ) else -torusFirstStepModeGauge y)
    rw [hmap] at hh
    exact hh.symm
  rw [hprod]
  change (_ * (_ * _)) • _ = coeff U • _
  unfold coeff
  apply congrArg (fun c : ℂ => c • _)
  ring

end TiltedIsing.Impl.Transfer
