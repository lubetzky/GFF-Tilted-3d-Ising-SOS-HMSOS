-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureGradient
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureDerivative
import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! # Orientation floors from the finite canonical pressure -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Set Topology Transfer
open scoped Classical

private def orientationDirection (i : Fin 3) : ℝ × ℝ :=
  if i = 0 then (0, 1) else if i = 1 then (1, 0) else (-1, -1)

private def orientationGauge (i : Fin 3) : ℝ := if i = 2 then 1 else 0

private theorem orientationDirection_norm (i : Fin 3) : ‖orientationDirection i‖ = 1 := by
  fin_cases i <;> norm_num [orientationDirection, Prod.norm_def]

private theorem singletonCylinder_sum {T : RGTorusShape}
    (P : PMF (RGTorusPerfectEdgeMatching T)) :
    ∑ i : Fin 3, coefficientRgCanonicalCylinderMass P {blackVertex (0, 0)} (fun _ => i) = 1 := by
  let v := quotientHex (rgPeriodLattice T.basis) (blackVertex (0, 0))
  have he (i : Fin 3) (M : RGTorusPerfectEdgeMatching T) :
      coefficientRgTorusOrientationCylinder M {blackVertex (0, 0)} (fun _ => i) ↔
        rgTorusPerfectMatchingOrientationAt M v = i := by
    simp [coefficientRgTorusOrientationCylinder, v, Subtype.forall]
  letI : Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _
  have hc (i : Fin 3) :
      coefficientRgCanonicalCylinderMass P {blackVertex (0, 0)} (fun _ => i) =
        ∑ M : RGTorusPerfectEdgeMatching T,
          (if rgTorusPerfectMatchingOrientationAt M v = i then P M else 0).toReal := by
    unfold coefficientRgCanonicalCylinderMass coefficientRgPMFEventMass
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro M _
      simp only [he]
    · intro M _
      split_ifs <;> simp [P.apply_ne_top]
  simp_rw [hc]
  rw [Finset.sum_comm]
  have hs (M : RGTorusPerfectEdgeMatching T) :
      (∑ i : Fin 3, (if rgTorusPerfectMatchingOrientationAt M v = i then P M else 0).toReal) =
        (P M).toReal := by
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  simp_rw [hs]
  have hP := P.tsum_coe
  rw [tsum_fintype] at hP
  rw [← ENNReal.toReal_sum (fun M _ => P.apply_ne_top M), hP, ENNReal.toReal_one]

private theorem finitePressure_orientationDerivative
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (i : Fin 3) :
    let u := coefficientRgLogLiquidCoordinates w
    let p := hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ T hT)
    HasDerivAt (fun t : ℝ => orientationGauge i * t + p (t • orientationDirection i + u))
      (coefficientRgCanonicalCylinderMass (coefficientRgCanonicalLaw F hb hξ T hT w hne)
        {blackVertex (0, 0)} (fun _ => i)) 0 := by
  intro u p
  have hV : 0 < coefficientRgCanonicalVolume T := by
    rw [coefficientRgCanonicalVolume_eq_periodDet]
    exact_mod_cast rgPeriodBasisVolume_pos T.basis
  let D := hmsosFiniteCanonicalPressureDeriv (F.torusCoefficient β ξ T hT) u
  let mass (j : Fin 3) := coefficientRgCanonicalCylinderMass
    (coefficientRgCanonicalLaw F hb hξ T hT w hne) {blackVertex (0, 0)} (fun _ => j)
  have h0 : D (0, 1) = mass 0 := by
    exact hmsosFiniteCanonicalPressureDeriv_eq_cylinder F hb hξ T hT w hne hV (i := 0)
      (Or.inr rfl)
  have h1 : D (1, 0) = mass 1 := by
    exact hmsosFiniteCanonicalPressureDeriv_eq_cylinder F hb hξ T hT w hne hV (i := 1)
      (Or.inl rfl)
  have hall : mass 0 + mass 1 + mass 2 = 1 := by
    simpa [mass, Fin.sum_univ_succ, add_assoc] using
      singletonCylinder_sum (coefficientRgCanonicalLaw F hb hξ T hT w hne)
  have hD : orientationGauge i + D (orientationDirection i) = mass i := by
    fin_cases i
    · simpa [orientationGauge, orientationDirection] using h0
    · simpa [orientationGauge, orientationDirection] using h1
    · norm_num [orientationGauge, orientationDirection]
      rw [show ((-1, -1) : ℝ × ℝ) = -((0, 1) + (1, 0)) by norm_num, map_neg, map_add, h0, h1]
      linarith
  have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const (orientationDirection i)).add_const u
  have hp := hmsosFiniteCanonicalPressure_hasFDerivAt (F.torusCoefficient β ξ T hT)
    (F.torusWeight_positive β hb ξ hξ T hT) hne u
  have hpl := hp.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa only [Function.comp_def, id_eq, mul_one, one_smul, ← hD, p, D, mass]
    using ((hasDerivAt_id' (0 : ℝ)).const_mul (orientationGauge i)).fun_add hpl

private noncomputable def freeOrientationSlope (u : ℝ × ℝ) (i : Fin 3) : ℝ :=
  orientationGauge i + freeSectorLogWeightPressureDerivative u (orientationDirection i)

private theorem freeOrientationSlope_pos (u : ℝ × ℝ) (hu : u ∈ freeSectorLogWeightLiquidDomain)
    (i : Fin 3) : 0 < freeOrientationSlope u i := by
  obtain ⟨ρ, h1, h2⟩ := freeSector_exists_logWeightDensity u hu
  have hsum : ρ.val 0 + ρ.val 1 + ρ.val 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using ρ.property.2
  unfold freeOrientationSlope freeSectorLogWeightPressureDerivative
  rw [freeSectorLogWeightGradient_eq ρ u h1 h2]
  fin_cases i <;>
    norm_num [orientationGauge, orientationDirection]
  · exact ρ.property.1 2
  · exact ρ.property.1 1
  · linarith [ρ.property.1 0]

private theorem freeOrientationSlope_continuousOn (i : Fin 3) :
    ContinuousOn (fun u => freeOrientationSlope u i) freeSectorLogWeightLiquidDomain := by
  have hg : ContinuousOn freeSectorLogWeightGradient freeSectorLogWeightLiquidDomain :=
    fun u hu => (freeSectorLogWeightGradient_contDiffAt u hu (n := 0)).continuousAt.continuousWithinAt
  unfold freeOrientationSlope freeSectorLogWeightPressureDerivative
  simp only [add_apply, smul_apply, smul_eq_mul]
  exact continuousOn_const.add
    ((hg.fst.mul continuousOn_const).add (hg.snd.mul continuousOn_const))

private theorem freeOrientationSlope_hasDerivAt (u : ℝ × ℝ) (i : Fin 3) (t : ℝ)
    (ht : t • orientationDirection i + u ∈ freeSectorLogWeightLiquidDomain) :
    HasDerivAt (fun s : ℝ => orientationGauge i * s +
      freeSectorLogWeightPressure (s • orientationDirection i + u))
      (freeOrientationSlope (t • orientationDirection i + u) i) t := by
  have hline := ((hasDerivAt_id' t).smul_const (orientationDirection i)).add_const u
  have hp := (freeSectorLogWeightPressure_hasFDerivAt _ ht).comp_hasDerivAt t hline
  simpa only [Function.comp_def, id_eq, mul_one, one_smul, freeOrientationSlope] using
    ((hasDerivAt_id' t).const_mul (orientationGauge i)).fun_add hp

/-- A sufficiently accurate finite pressure approximation on a common
compact enlargement gives uniform positive lower bounds for all three
orientation marginals. This uses finite convexity and the free pressure
gradient, including the compensating gauge term for the constant edge.
The pressure approximation is at the actual interacting completion and
does not require a canonical infinite-volume law (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalOrientationLower_of_pressureApproximation
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKliq : K ⊆ freeSectorLogWeightLiquidDomain) :
    ∃ K' : Set (ℝ × ℝ), IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ freeSectorLogWeightLiquidDomain ∧
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
        {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
        (hne : Nonempty (RGTorusPerfectEdgeMatching T)),
        (∀ u ∈ K',
          |hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ T hT) u -
            freeSectorLogWeightPressure u| ≤ ε) →
        ∀ (w : LiquidHoneycombWeights), coefficientRgLogLiquidCoordinates w ∈ K →
        ∀ i : Fin 3, δ ≤ coefficientRgCanonicalCylinderMass
          (coefficientRgCanonicalLaw F hb hξ T hT w hne) {blackVertex (0, 0)} (fun _ => i) := by
  by_cases hneK : K.Nonempty
  swap
  · refine ⟨K, hK, Subset.rfl, hKliq, 1, 1, one_pos, one_pos, ?_⟩
    intro F β hb ξ hξ T hT hne happrox w hw i
    exact (hneK ⟨_, hw⟩).elim
  let D := freeSectorLogWeightLiquidDomain
  let m (u : ℝ × ℝ) := min (freeOrientationSlope u 0)
    (min (freeOrientationSlope u 1) (freeOrientationSlope u 2))
  have hm : ContinuousOn m D :=
    continuous_inf.comp_continuousOn ((freeOrientationSlope_continuousOn 0).prodMk
      (continuous_inf.comp_continuousOn ((freeOrientationSlope_continuousOn 1).prodMk
        (freeOrientationSlope_continuousOn 2))))
  have hmpos u (hu : u ∈ D) : 0 < m u := lt_min (freeOrientationSlope_pos u hu 0)
    (lt_min (freeOrientationSlope_pos u hu 1) (freeOrientationSlope_pos u hu 2))
  obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hneK (hm.mono hKliq)
  let a := m u₀ / 2
  have ha : 0 < a := half_pos (hmpos _ (hKliq hu₀))
  let U := {u ∈ D | a < m u}
  have hU : IsOpen U := hm.isOpen_inter_preimage isOpen_freeSectorLogWeightLiquidDomain isOpen_Ioi
  have hKU : K ⊆ U := fun u hu =>
    ⟨hKliq hu, (half_lt_self (hmpos _ (hKliq hu₀))).trans_le (hmin hu)⟩
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  let K' := Metric.cthickening r K
  have hsub : K ⊆ K' := Metric.self_subset_cthickening _
  refine ⟨K', hK.cthickening, hsub, fun u hu => (hthick hu).1,
    a * r / 4, a / 2, by positivity, half_pos ha, ?_⟩
  intro F β hb ξ hξ T hT hne happrox w hw i
  let u := coefficientRgLogLiquidCoordinates w
  let v := orientationDirection i
  let p := hmsosFiniteCanonicalPressure (F.torusCoefficient β ξ T hT)
  let f (t : ℝ) := orientationGauge i * t + freeSectorLogWeightPressure (t • v + u)
  let g (t : ℝ) := orientationGauge i * t + p (t • v + u)
  have hmem (t : ℝ) (ht : t ∈ Icc (-r) 0) : t • v + u ∈ K' := by
    apply Metric.mem_cthickening_of_dist_le _ u _ _ hw
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, orientationDirection_norm, mul_one,
      Real.norm_eq_abs, abs_of_nonpos ht.2]
    linarith [ht.1]
  have hfree (t : ℝ) (ht : t ∈ Icc (-r) 0) :
      HasDerivAt f (freeOrientationSlope (t • v + u) i) t :=
    freeOrientationSlope_hasDerivAt u i t (hthick (hmem t ht)).1
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f
    (fun t => freeOrientationSlope (t • v + u) i) (neg_lt_zero.mpr hr)
    (fun t ht => (hfree t ht).continuousAt.continuousWithinAt)
    (fun t ht => hfree t (Ioo_subset_Icc_self ht))
  have hsecant : a ≤ (f 0 - f (-r)) / r := by
    have hlt := (hthick (hmem t (Ioo_subset_Icc_self ht))).2
    have hle : m (t • v + u) ≤ freeOrientationSlope (t • v + u) i := by
      fin_cases i
      · exact min_le_left ..
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    rw [zero_sub, neg_neg] at heq
    rw [← heq]
    exact hlt.le.trans hle
  have hV : 0 < coefficientRgCanonicalVolume T := by
    rw [coefficientRgCanonicalVolume_eq_periodDet]
    exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hp := hmsosFiniteCanonicalPressure_convex (F.torusCoefficient β ξ T hT)
    (F.torusWeight_positive β hb ξ hξ T hT) hne hV
  have hline : ConvexOn ℝ univ (fun t : ℝ => p (t • v + u)) := by
    simpa [Function.comp_def, AffineMap.lineMap_apply_module'] using
      hp.comp_affineMap (AffineMap.lineMap u (v + u))
  have hg : ConvexOn ℝ univ g := by
    have hlin : ConvexOn ℝ univ (fun t : ℝ => orientationGauge i * t) := by
      refine ⟨convex_univ, fun x _ y _ s t _ _ _ => le_of_eq ?_⟩
      simp only [smul_eq_mul]
      ring
    exact hlin.add hline
  have hsecant' := hg.slope_le_of_hasDerivAt (mem_univ (-r)) (mem_univ 0) (neg_lt_zero.mpr hr)
    (finitePressure_orientationDerivative hb hξ hT w hne i)
  have hgdiff (t : ℝ) (ht : t ∈ Icc (-r) 0) : |g t - f t| ≤ a * r / 4 := by
    have h := happrox _ (hmem t ht)
    unfold g f
    rw [add_sub_add_left_eq_sub]
    exact h
  have hlow := (abs_le.mp (hgdiff 0 ⟨(neg_lt_zero.mpr hr).le, le_rfl⟩)).1
  have hhigh := (abs_le.mp (hgdiff (-r) ⟨le_rfl, (neg_lt_zero.mpr hr).le⟩)).2
  have hfreeDiff := (le_div_iff₀ hr).mp hsecant
  have hcompare : a / 2 ≤ (g 0 - g (-r)) / r := (le_div_iff₀ hr).mpr (by linarith)
  exact hcompare.trans (by simpa [slope_def_field] using hsecant')

end TiltedIsing.Impl.RG.Packet3
