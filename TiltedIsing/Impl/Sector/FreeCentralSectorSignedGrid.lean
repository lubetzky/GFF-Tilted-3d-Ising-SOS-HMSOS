-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGridDual
public import TiltedIsing.Impl.Sector.FreeCentralSectorHomology
public import TiltedIsing.Impl.Sector.FreeCentralSectorTilt
public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinMatching

import TiltedIsing.Impl.RG.TorusFirstStepSiteMode

/-! # Signed Fourier products for the free partition -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Grassmann
open scoped BigOperators Classical Matrix

noncomputable section

local instance freeSectorSignedGridMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The integer homology coordinates of a matching's displacement (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
def freeSectorMatchingWinding {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    HexCoord :=
  (freeSectorHomologyStatement.1 T M).choose

/-- The integer winding casts to the period coordinates used in the Laplace transform. -/
theorem freeSectorMatchingWinding_spec {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) =
      realHex (freeSectorMatchingWinding M) :=
  (freeSectorHomologyStatement.1 T M).choose_spec

/-- Evaluation of a boundary character at an integer winding. -/
def freeSectorWindingCharacter (θ : Circle × Circle) (p : HexCoord) : Circle :=
  θ.1 ^ p.1 * θ.2 ^ p.2

/-- The integer winding reconstructs the displacement in the ordered period basis. -/
theorem freeSectorMatchingWinding_displacement {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :
    freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M) =
      (freeSectorMatchingWinding M).1 • ((T.basis.a, T.basis.c) : HexCoord) +
      (freeSectorMatchingWinding M).2 • ((T.basis.b, T.basis.d) : HexCoord) := by
  let v := freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)
  let B := T.basis
  let p := freeSectorMatchingWinding M
  have hc := freeSectorMatchingWinding_spec M
  have h₁ : B.i₁₁ * (v.1 : ℝ) + B.i₁₂ * (v.2 : ℝ) = (p.1 : ℝ) := congrArg Prod.fst hc
  have h₂ : B.i₂₁ * (v.1 : ℝ) + B.i₂₂ * (v.2 : ℝ) = (p.2 : ℝ) := congrArg Prod.snd hc
  change v = p.1 • ((B.a, B.c) : HexCoord) + p.2 • ((B.b, B.d) : HexCoord)
  apply Prod.ext
  · change v.1 = p.1 * B.a + p.2 * B.b
    exact_mod_cast (show (v.1 : ℝ) = (p.1 : ℝ) * B.a + (p.2 : ℝ) * B.b by
      linear_combination (B.a : ℝ) * h₁ + (B.b : ℝ) * h₂ -
        (v.1 : ℝ) * B.left₁₁ - (v.2 : ℝ) * B.left₁₂)
  · change v.2 = p.1 * B.c + p.2 * B.d
    exact_mod_cast (show (v.2 : ℝ) = (p.1 : ℝ) * B.c + (p.2 : ℝ) * B.d by
      linear_combination (B.c : ℝ) * h₁ + (B.d : ℝ) * h₂ -
        (v.1 : ℝ) * B.left₂₁ - (v.2 : ℝ) * B.left₂₂)

private theorem latticeCharacter_displacement {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (z : Circle × Circle) :
    freeSectorLatticeCharacter z
        (freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)) =
      freeSectorWindingCharacter (freeSectorPeriodCharacter T z) (freeSectorMatchingWinding M) := by
  rw [freeSectorMatchingWinding_displacement, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow,
    AddChar.map_zsmul_eq_zpow, ← freeSectorPeriodHom_apply,
    freeSectorLatticeCharacter_periods]
  rfl

private def unitWeights : LiquidHoneycombWeights :=
  ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by simp⟩

private theorem unitEdgeWeight (d : Fin 3) : rgBerezinLiquidEdgeWeight unitWeights d = 1 := by
  fin_cases d <;> norm_num [unitWeights, rgBerezinLiquidEdgeWeight]

private def FourierCoefficients (w : Fin 3 → ℂ) (z : Circle × Circle) (d : Fin 3) : ℂ :=
  w d.rev * (freeSectorLatticeCharacter z (honeycombOffset d) : ℂ)

private abbrev ModeSite (T : RGTorusShape) := HexCoord ⧸ torusFirstStepModePeriodLattice T
private abbrev Mode (T : RGTorusShape) := AddChar (ModeSite T) ℂ

private theorem mode_det (T : RGTorusShape) (w : Fin 3 → ℂ) (hw : w 0 = 1)
    (z : Circle × Circle) :
    (rgBerezinTorusKernel (T := T) unitWeights (FourierCoefficients w z)).det =
      ∏ η : Mode T, rgBerezinModeSymbol unitWeights (FourierCoefficients w z) η := by
  let y := FourierCoefficients w z
  let B := rgBerezinModeFourierBasis (T := T)
  let K := rgBerezinModeKernel (T := T) unitWeights y
  have hy : y 2 = 1 := by simp [y, FourierCoefficients, honeycombOffset, hw, freeSectorLatticeCharacter]
  have hg : torusFirstStepModeGauge y = 1 := by simp [torusFirstStepModeGauge, hy]
  have hwhite (q : ModeSite T) : torusFirstStepWhiteSite T q = torusFirstStepBlackSite T q := by
    have h : honeycombOffset 2 = (0 : HexCoord) := rfl
    simp [torusFirstStepWhiteSite, torusFirstStepBlackSite, h]
  have hk : K = (rgBerezinTorusKernel (T := T) unitWeights y).reindex
      (torusFirstStepBlackModeIndex T).symm (torusFirstStepBlackModeIndex T).symm := by
    ext q r
    change torusFirstStepModeGauge y * rgBerezinModeKernelRaw unitWeights y q r = _
    rw [hg, one_mul, rgBerezinModeKernelRaw, hwhite]
    rfl
  have hop : K.toLin' = rgBerezinModeKernelOperator unitWeights y := rfl
  rw [← Matrix.det_reindex_self (torusFirstStepBlackModeIndex T).symm, ← hk,
    ← LinearMap.det_toLin', hop, ← LinearMap.det_toMatrix B]
  have hdiag : LinearMap.toMatrix B B (rgBerezinModeKernelOperator unitWeights y) =
      Matrix.diagonal (fun η => rgBerezinModeSymbol unitWeights y η) := by
    ext η ξ
    rw [LinearMap.toMatrix_apply, rgBerezinModeKernelOperator_fourierBasis]
    by_cases h : η = ξ
    · subst η
      simp [B]
    · simp [B, h]
  rw [hdiag, Matrix.det_diagonal]

private def modeEquiv (T : RGTorusShape) : ↥(freeSectorCharacterGrid T 1) ≃ Mode T :=
  (Equiv.ofBijective (freeSectorQuotientCharacter T)
    ⟨freeSectorQuotientCharacter_injective T, freeSectorQuotientCharacter_surjective T⟩).trans
      ((freeSectorCircleCharEquiv T).trans
        { toFun := fun χ => χ.compAddMonoidHom (torusFirstStepModeQuotientEquiv T).symm
          invFun := fun η => η.compAddMonoidHom (torusFirstStepModeQuotientEquiv T)
          left_inv := by intro χ; ext q; simp
          right_inv := by intro η; ext q; simp })

private theorem modeEquiv_apply (T : RGTorusShape) (p : ↥(freeSectorCharacterGrid T 1))
    (v : HexCoord) :
    modeEquiv T p (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
        (torusFirstStepModeCoordinates v)) = (freeSectorLatticeCharacter p.1 v : ℂ) := by
  let e := torusFirstStepModeQuotientEquiv T
  change (freeSectorQuotientCharacter T p
    (e.symm (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
      (torusFirstStepModeCoordinates v))) : ℂ) = _
  have he : e.symm (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
      (torusFirstStepModeCoordinates v)) = QuotientAddGroup.mk' (rgPeriodLattice T.basis) v := by
    apply e.injective
    simp [e, torusFirstStepModeQuotientEquiv, QuotientAddGroup.congr]
  rw [he, freeSectorQuotientCharacter_apply]

/-- The Fourier symbol in the (a=1) gauge, with variable complex coefficients. -/
def freeSectorWeightedGridSymbol (w : Fin 3 → ℂ) (z : Circle × Circle) : ℂ :=
  1 + w 1 * (z.1 : ℂ) + w 2 * (z.2 : ℂ)

private theorem modeSymbol_eq (T : RGTorusShape) (w : Fin 3 → ℂ) (hw : w 0 = 1)
    (z : Circle × Circle) (p : ↥(freeSectorCharacterGrid T 1)) :
    rgBerezinModeSymbol unitWeights (FourierCoefficients w z) (modeEquiv T p) =
      freeSectorWeightedGridSymbol w (p.1⁻¹ * z) := by
  let q := QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)
  let e := torusFirstStepModeCoordinates
  have h₀ : FourierCoefficients w z 2 = 1 := by simp [FourierCoefficients, honeycombOffset, hw, freeSectorLatticeCharacter]
  have hstep (d : Fin 3) :
      (modeEquiv T p) (-(q (e (honeycombOffset d)) - q (e (honeycombOffset 2)))) =
        ((freeSectorLatticeCharacter p.1 (honeycombOffset d) : Circle) : ℂ)⁻¹ := by
    have hzero : q (e (honeycombOffset 2)) = 0 := by
      rw [show honeycombOffset 2 = (0 : HexCoord) from rfl, map_zero, map_zero]
    rw [hzero, sub_zero, AddChar.map_neg_eq_inv, modeEquiv_apply]
  change (∑ d : Fin 3, (torusFirstStepModeGauge (FourierCoefficients w z) *
    (rgBerezinLiquidEdgeWeight unitWeights d * FourierCoefficients w z d)) *
    (modeEquiv T p) (-(q (e (honeycombOffset d)) - q (e (honeycombOffset 2))))) = _
  simp only [hstep, unitEdgeWeight, one_mul, torusFirstStepModeGauge, h₀, Complex.arg_one,
    neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Fin.sum_univ_three]
  simp [FourierCoefficients, freeSectorLatticeCharacter, freeSectorWeightedGridSymbol,
    honeycombOffset, hw, Circle.coe_inv, Circle.coe_mul, Fin.rev]
  ring

private def modeInversion (T : RGTorusShape) : ↥(freeSectorCharacterGrid T 1) ≃
    ↥(freeSectorCharacterGrid T 1) where
  toFun p := ⟨p.1⁻¹, by
    have hp := mem_freeSectorCharacterGrid.mp p.2
    rw [← freeSectorPeriodHom_apply] at hp
    rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, map_inv, hp, inv_one]⟩
  invFun p := ⟨p.1⁻¹, by
    have hp := mem_freeSectorCharacterGrid.mp p.2
    rw [← freeSectorPeriodHom_apply] at hp
    rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, map_inv, hp, inv_one]⟩
  left_inv p := Subtype.ext (inv_inv p.1)
  right_inv p := Subtype.ext (inv_inv p.1)

private theorem matchingEdgeWeight_eq {T : RGTorusShape} (w : Fin 3 → ℂ)
    {θ : Circle × Circle} (z : ↥(freeSectorCharacterGrid T θ)) (M : RGTorusPerfectEdgeMatching T) :
    rgBerezinMatchingEdgeWeight unitWeights (FourierCoefficients w z.1) M =
      (∏ e ∈ M.1, w e.2.rev) *
        (freeSectorWindingCharacter θ (freeSectorMatchingWinding M) : ℂ) := by
  simp only [rgBerezinMatchingEdgeWeight, rgBerezinEdgeCoefficient,
    unitEdgeWeight, one_mul, FourierCoefficients, Finset.prod_mul_distrib]
  congr 1
  let ψ := Circle.coeHom.comp (freeSectorLatticeCharacter z.1).toMonoidHom
  change (∏ e ∈ M.1, ψ (Multiplicative.ofAdd (honeycombOffset e.2))) = _
  rw [← map_prod ψ, ← ofAdd_sum, ← freeSectorDisplacement_eq_sum]
  change (freeSectorLatticeCharacter z.1
    (freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)) : ℂ) = _
  rw [latticeCharacter_displacement, mem_freeSectorCharacterGrid.mp z.2]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. For each torus and boundary
character, the Fourier product equals the signed sum over its labelled
perfect matchings, with the character evaluated at their integer winding.
The identity holds at every choice of the two complex weights in the (a=1)
gauge, including the real logarithmic tilt and singular characters. -/
theorem freeSectorGridProduct_eq_signedMatchingSum (T : RGTorusShape)
    (w : Fin 3 → ℂ) (hw : w 0 = 1) (θ : Circle × Circle) :
    (∏ z ∈ freeSectorCharacterGrid T θ, freeSectorWeightedGridSymbol w z) =
      ∑ M : RGTorusPerfectEdgeMatching T, rgBerezinMatchingSign M *
        ((∏ e ∈ M.1, w e.2.rev) *
          (freeSectorWindingCharacter θ (freeSectorMatchingWinding M) : ℂ)) := by
  let z : ↥(freeSectorCharacterGrid T θ) :=
    ⟨freeSectorReciprocalCellCenter T θ 1, freeSectorReciprocalCellCenter_mem T θ 1⟩
  let e := (modeInversion T).trans (freeSectorCharacterGridTranslate T z)
  have he (p : ↥(freeSectorCharacterGrid T 1)) : (e p).1 = p.1⁻¹ * z.1 := rfl
  calc
    _ = ∏ p : ↥(freeSectorCharacterGrid T 1), freeSectorWeightedGridSymbol w (e p).1 := by
      rw [← Finset.prod_coe_sort]
      exact (e.prod_comp fun p => freeSectorWeightedGridSymbol w p.1).symm
    _ = ∏ η : Mode T, rgBerezinModeSymbol unitWeights (FourierCoefficients w z.1) η := by
      simp_rw [he, ← modeSymbol_eq T w hw z.1]
      exact (modeEquiv T).prod_comp _
    _ = (rgBerezinTorusKernel (T := T) unitWeights (FourierCoefficients w z.1)).det :=
      (mode_det T w hw z.1).symm
    _ = _ := by
      rw [← berezin_exp_bilinear, rgBerezin_free_gaussian_matching_expansion]
      exact Finset.sum_congr (Finset.ext fun _ => by simp)
        (fun M _ => congrArg (rgBerezinMatchingSign M * ·) (matchingEdgeWeight_eq w z M))

/-- The source weights after the real logarithmic tilt (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
def freeSectorTiltedWeights (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) (i : Fin 3) : ℝ :=
  freeWeights ρ i * Real.exp (freeSectorLogWeightTilt T t i)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Each twisted determinant has an
exact expression as the signed finite transform of the same matching
weights used in `freeSectorTiltedPartition`. No size threshold is needed. -/
theorem freeSectorTiltedGridProduct_eq_signedMatchingSum (T : RGTorusShape)
    (ρ : OpenDensitySimplex) (t : ℝ × ℝ) (θ : Circle × Circle) :
    (∏ z ∈ freeSectorCharacterGrid T θ,
        freeSectorWeightedGridSymbol (fun i => (freeSectorTiltedWeights T ρ t i : ℂ)) z) =
      ∑ M : RGTorusPerfectEdgeMatching T, rgBerezinMatchingSign M *
        ((freeSectorMatchingWeight ρ M *
          Real.exp (t.1 * (freeSectorMatchingWinding M).1 +
            t.2 * (freeSectorMatchingWinding M).2) : ℝ) *
          (freeSectorWindingCharacter θ (freeSectorMatchingWinding M) : ℂ)) := by
  have hzero : (freeSectorTiltedWeights T ρ t 0 : ℂ) = 1 := by
    simp [freeSectorTiltedWeights, show freeWeights ρ 0 = 1 from rfl, freeSectorLogWeightTilt]
  rw [freeSectorGridProduct_eq_signedMatchingSum T _ hzero]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hW := freeSectorMatchingWinding_spec M
  rw [← Complex.ofReal_prod]
  congr 2
  have htilt :
      ∑ e ∈ M.1, freeSectorLogWeightTilt T t e.2.rev =
        t.1 * (freeSectorMatchingWinding M).1 + t.2 * (freeSectorMatchingWinding M).2 := by
    rw [← show (realHex (freeSectorMatchingWinding M)).1 =
        ((freeSectorMatchingWinding M).1 : ℝ) from rfl,
      ← show (realHex (freeSectorMatchingWinding M)).2 =
        ((freeSectorMatchingWinding M).2 : ℝ) from rfl, ← hW]
    exact freeSectorTilt_edge_sum M t
  simp only [freeSectorTiltedWeights, freeSectorMatchingWeight, Finset.prod_mul_distrib,
    ← Real.exp_sum, htilt]

end

end TiltedIsing.Impl.RG

end
