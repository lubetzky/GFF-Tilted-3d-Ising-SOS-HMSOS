-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import TiltedIsing.Impl.RG.CoefficientRgSectorTranslation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Differentiating the finite canonical partition at the actual torus law -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open scoped Classical

noncomputable local instance pressureDerivativeMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The differential of the normalized finite canonical log partition,
as a weighted average of the matching energies (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
noncomputable def hmsosFiniteCanonicalPressureDeriv {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ) (u : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ((coefficientRgCanonicalVolume T)⁻¹ *
      (∑ M, coefficientRgGaugedMatchingWeight c u M)⁻¹) •
    ∑ M : RGTorusPerfectEdgeMatching T,
      coefficientRgGaugedMatchingWeight c u M • hmsosCanonicalMatchingEnergy M

private theorem matchingWeight_eq_exp_energy {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ) (u : ℝ × ℝ) (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgGaugedMatchingWeight c u M =
      rgTorusPatternCompletion c M.1 * Real.exp (hmsosCanonicalMatchingEnergy M u) := by
  rw [hmsosCanonicalMatchingEnergy_apply]
  rfl

private theorem canonicalWeight_hasFDerivAt {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ) (u : ℝ × ℝ) (M : RGTorusPerfectEdgeMatching T) :
    HasFDerivAt (fun x => coefficientRgGaugedMatchingWeight c x M)
      (coefficientRgGaugedMatchingWeight c u M • hmsosCanonicalMatchingEnergy M) u := by
  simp only [matchingWeight_eq_exp_energy, mul_smul]
  exact ((hmsosCanonicalMatchingEnergy M).hasFDerivAt.exp).const_mul _

/-- Differentiation commutes with the finite matching sum. Its log can
be differentiated since the completed partition is positive. -/
theorem hmsosFiniteCanonicalPressure_hasFDerivAt {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ)
    (hc : ∀ M : RGTorusPerfectEdgeMatching T, 0 < rgTorusPatternCompletion c M.1)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (u : ℝ × ℝ) :
    HasFDerivAt (hmsosFiniteCanonicalPressure c) (hmsosFiniteCanonicalPressureDeriv c u) u := by
  let Z (x : ℝ × ℝ) := ∑ M, coefficientRgGaugedMatchingWeight c x M
  have hz : 0 < Z u :=
    Finset.sum_pos (fun M _ => mul_pos (hc M) (Real.exp_pos _))
      ⟨hne.some, Finset.mem_univ _⟩
  have hZ := HasFDerivAt.fun_sum (u := Finset.univ) (fun M _ => canonicalWeight_hasFDerivAt c u M)
  have hd := (hZ.log hz.ne').const_mul (coefficientRgCanonicalVolume T)⁻¹
  change HasFDerivAt (fun x => Real.log (Z x) / coefficientRgCanonicalVolume T) _ u
  simpa only [hmsosFiniteCanonicalPressureDeriv, div_eq_inv_mul, smul_smul, Z] using hd

/-- The finite differential is continuous at all log weights. -/
theorem hmsosFiniteCanonicalPressureDeriv_continuous {T : RGTorusShape}
    (c : RGTorusPattern T → ℝ)
    (hc : ∀ M : RGTorusPerfectEdgeMatching T, 0 < rgTorusPatternCompletion c M.1)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) :
    Continuous (hmsosFiniteCanonicalPressureDeriv c) := by
  have hW (M : RGTorusPerfectEdgeMatching T) :
      Continuous (fun u => coefficientRgGaugedMatchingWeight c u M) :=
    continuous_iff_continuousAt.mpr fun u =>
      (canonicalWeight_hasFDerivAt c u M).continuousAt
  have hz (u : ℝ × ℝ) : 0 < ∑ M, coefficientRgGaugedMatchingWeight c u M :=
    Finset.sum_pos (fun M _ => mul_pos (hc M) (Real.exp_pos _))
      ⟨hne.some, Finset.mem_univ _⟩
  unfold hmsosFiniteCanonicalPressureDeriv
  exact (continuous_const.mul ((continuous_finsetSum _ fun M _ => hW M).inv₀
    (fun u => (hz u).ne'))).smul
    (continuous_finsetSum _ fun M _ => (hW M).smul continuous_const)

private def orientationBasis (i : Fin 3) : ℝ × ℝ :=
  if i = 1 then (1, 0) else (0, 1)

private theorem matchingEnergy_orientationBasis {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) {i : Fin 3} (hi : i = 1 ∨ i = 0) :
    hmsosCanonicalMatchingEnergy M (orientationBasis i) =
      (rgTorusPerfectMatchingOrientationCounts M i : ℝ) := by
  rw [hmsosCanonicalMatchingEnergy, sum_apply]
  rw [rgTorusPerfectMatchingOrientationCounts, ← Finset.sum_boole]
  rcases hi with rfl | rfl
  · apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> norm_num [orientationBasis]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.2 = 1
    · simp [he, orientationBasis]
    · by_cases h0 : e.2 = 0 <;> simp [he, h0, orientationBasis]

private theorem gaugedMatchingWeight_translate
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (u : ℝ × ℝ) (d : HexCoord ⧸ rgPeriodLattice T.basis) (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT) u
        (rgTorusTranslateMatching T d M) =
      coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT) u M := by
  unfold coefficientRgGaugedMatchingWeight
  rw [← rgTorusPatternCompletion_translate_matching F hβ hξ hT d M]
  congr 2
  change (∑ e ∈ M.1.map (rgTorusTranslateOrbit T d).toEmbedding,
    if e.2 = 1 then u.1 else if e.2 = 0 then u.2 else 0) = _
  rw [Finset.sum_map]
  rfl

private theorem sum_gaugedWeight_mul_count
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (u : ℝ × ℝ) (i : Fin 3) (x : HexCoord ⧸ rgPeriodLattice T.basis) :
    let W := coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT) u
    (∑ M, W M * (rgTorusPerfectMatchingOrientationCounts M i : ℝ)) =
      coefficientRgCanonicalVolume T *
        (∑ M : RGTorusPerfectEdgeMatching T,
          if rgTorusPerfectMatchingOrientationAt M (x, true) = i then W M else 0) := by
  intro W
  let G := HexCoord ⧸ rgPeriodLattice T.basis
  let finiteVertices : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  let finiteSites : Finite G := Finite.of_injective (fun q : G => (q, true)) (Prod.mk_left_injective true)
  let sites : Fintype G := Fintype.ofFinite _
  let mass (y : G) := ∑ M : RGTorusPerfectEdgeMatching T,
    if rgTorusPerfectMatchingOrientationAt M (y, true) = i then W M else 0
  have ht (y : G) : mass x = mass y := by
    let d := y - x
    have he : x + d = y := by dsimp [d]; abel
    unfold mass
    apply Fintype.sum_equiv (rgTorusTranslateMatching T d)
    intro M
    rw [← he, rgTorusTranslateMatching_orientation_black]
    rw [show W (rgTorusTranslateMatching T d M) = W M from
      gaugedMatchingWeight_translate F hβ hξ hT u d M]
  have hsum (M : RGTorusPerfectEdgeMatching T) :
      W M * (rgTorusPerfectMatchingOrientationCounts M i : ℝ) =
        ∑ y : G, if rgTorusPerfectMatchingOrientationAt M (y, true) = i then W M else 0 := by
    rw [rgTorusPerfectMatchingOrientationCounts_eq_black_sites, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm (W M)]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  change (∑ y : G, mass y) = _ * mass x
  simp only [← ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    coefficientRgCanonicalVolume, Nat.card_eq_fintype_card]
  rfl

/-- The normalized log partition's differential at a liquid weight, in
either coordinate direction, is the corresponding actual one-edge
probability at the origin (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem hmsosFiniteCanonicalPressureDeriv_eq_cylinder
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hV : 0 < coefficientRgCanonicalVolume T) {i : Fin 3} (hi : i = 1 ∨ i = 0) :
    hmsosFiniteCanonicalPressureDeriv (F.torusCoefficient β ξ T hT)
        (coefficientRgLogLiquidCoordinates w) (if i = 1 then (1, 0) else (0, 1)) =
      coefficientRgCanonicalCylinderMass (coefficientRgCanonicalLaw F hβ hξ T hT w hne)
        {blackVertex (0, 0)} (fun _ => i) := by
  let u := coefficientRgLogLiquidCoordinates w
  let W := coefficientRgGaugedMatchingWeight (F.torusCoefficient β ξ T hT) u
  let Z := ∑ M, W M
  let V := coefficientRgCanonicalVolume T
  let p := coefficientRgCanonicalLaw F hβ hξ T hT w hne
  let x := (quotientHex (rgPeriodLattice T.basis) (blackVertex (0, 0))).1
  have hZ : 0 < Z := by
    rw [show Z = _ from coefficientRgGaugedMatchingWeight_sum_eq_exp_logPartition F hβ hξ T hT w hne]
    exact Real.exp_pos _
  have horient (M : RGTorusPerfectEdgeMatching T) :
      coefficientRgTorusOrientationCylinder M {blackVertex (0, 0)} (fun _ => i) ↔
        rgTorusPerfectMatchingOrientationAt M (x, true) = i := by
    simp [coefficientRgTorusOrientationCylinder, x, quotientHex, blackVertex]
  have hprob (M : RGTorusPerfectEdgeMatching T) : (p M).toReal = W M / Z :=
    (coefficientRgGaugedMatchingWeight_ratio_eq_canonicalLaw F hβ hξ T hT w hne M).symm
  have hmass : coefficientRgCanonicalCylinderMass p {blackVertex (0, 0)} (fun _ => i) =
      (∑ M : RGTorusPerfectEdgeMatching T,
        if rgTorusPerfectMatchingOrientationAt M (x, true) = i then W M else 0) / Z := by
    unfold coefficientRgCanonicalCylinderMass coefficientRgPMFEventMass
    rw [ENNReal.toReal_sum, Finset.sum_div]
    · apply Finset.sum_congr rfl
      intro M _
      by_cases h : rgTorusPerfectMatchingOrientationAt M (x, true) = i
      · simp [(horient M).mpr h, hprob, h]
      · simp [(horient M).not.mpr h, h]
    · intro M _
      split_ifs <;> simp [PMF.apply_ne_top]
  change (V⁻¹ * Z⁻¹) • (∑ M, W M • hmsosCanonicalMatchingEnergy M) (orientationBasis i) =
    coefficientRgCanonicalCylinderMass p {blackVertex (0, 0)} (fun _ => i)
  rw [hmass]
  simp only [smul_eq_mul, sum_apply, smul_apply, matchingEnergy_orientationBasis _ hi]
  rw [sum_gaugedWeight_mul_count F hβ hξ hT u i x]
  let mass := ∑ M : RGTorusPerfectEdgeMatching T,
    if rgTorusPerfectMatchingOrientationAt M (x, true) = i then W M else 0
  change (V⁻¹ * Z⁻¹) * (V * mass) = mass / Z
  field_simp [show V ≠ 0 from hV.ne', hZ.ne']

end TiltedIsing.Impl.Transfer

end
