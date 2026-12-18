-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer
import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusFourier
import Mathlib.Tactic

/-! # Exact comparison of the bare quartic constant test -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

private theorem pinnedEdge_integral (m : Measure (ℝ × ℝ)) [SigmaFinite m]
    (a : Fin 2) (v : ℝ × ℝ → ℂ) (hv : Measurable v) (he : ∀ x, v (-x) = v x) :
    (∫ x : Fin 2 → ℝ × ℝ, v (x 0 - x 1)
      ∂(Measure.pi fun i => if i = a then Measure.dirac 0 else m)) = ∫ x, v x ∂m := by
  fin_cases a
  · have hm : (fun i : Fin 2 => if i = (0 : Fin 2) then Measure.dirac (0 : ℝ × ℝ) else m) =
        ![Measure.dirac 0, m] := by
      funext i
      fin_cases i <;> rfl
    change (∫ x : Fin 2 → ℝ × ℝ, v (x 0 - x 1) ∂(Measure.pi fun i => if i = (0 : Fin 2) then Measure.dirac 0 else m)) = _
    rw [hm]
    let F (x : (ℝ × ℝ) × (ℝ × ℝ)) := v (x.1 - x.2)
    have hF : Measurable F := hv.comp (measurable_fst.sub measurable_snd)
    calc
      _ = ∫ z, F z ∂(Measure.dirac 0).prod m :=
        (measurePreserving_finTwoArrow_vec (Measure.dirac 0) m).integral_comp' F
      _ = _ := by
        rw [Measure.dirac_prod]
        have hm : Measurable (Prod.mk (0 : ℝ × ℝ) : (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) :=
          measurable_const.prodMk measurable_id
        calc
          _ = ∫ x, F (0, x) ∂m := integral_map hm.aemeasurable hF.aestronglyMeasurable
          _ = _ := by simp [F, he]
  · have hm : (fun i : Fin 2 => if i = (1 : Fin 2) then Measure.dirac (0 : ℝ × ℝ) else m) =
        ![m, Measure.dirac 0] := by
      funext i
      fin_cases i <;> rfl
    change (∫ x : Fin 2 → ℝ × ℝ, v (x 0 - x 1)
      ∂(Measure.pi fun i => if i = (1 : Fin 2) then Measure.dirac 0 else m)) = _
    rw [hm]
    let F (x : (ℝ × ℝ) × (ℝ × ℝ)) := v (x.1 - x.2)
    have hF : Measurable F := hv.comp (measurable_fst.sub measurable_snd)
    calc
      _ = ∫ z, F z ∂m.prod (Measure.dirac 0) :=
        (measurePreserving_finTwoArrow_vec m (Measure.dirac 0)).integral_comp' F
      _ = _ := by
        rw [Measure.prod_dirac]
        have hm : Measurable (fun x : ℝ × ℝ => (x, (0 : ℝ × ℝ))) :=
          measurable_id.prodMk measurable_const
        calc
          _ = ∫ x, F (x, 0) ∂m := integral_map hm.aemeasurable hF.aestronglyMeasurable
          _ = _ := by simp [F]

private noncomputable def bareQuarticConstant
    (s : ↥(referenceUV_bareSelections 1 0 4)) (j : Fin 4 ⊕ Fin 0) : ℂ :=
  (referencePlanar_bareSelection Fin.elim0 s j).bandLogDensity (fun _ _ => 0) 0

private theorem bareQuarticBandLogDensity_eq_constant
    (s : ↥(referenceUV_bareSelections 1 0 4)) (j : Fin 4 ⊕ Fin 0)
    (K : Bool → ℝ × ℝ → ℂ) (x : ReferenceUVBarePositions 1 0) :
    (referencePlanar_bareSelection Fin.elim0 s j).bandLogDensity K x = bareQuarticConstant s j := by
  let a := referencePlanar_bareSelection Fin.elim0 s j
  have hcount : 2*a.contractedPairs + 4 = 4*1+2*0 :=
    referenceUV_bareSelectedCoefficient_count 1 (fun _ => 0) Fin.elim0 s j
  have hc : a.contractedPairs = 0 := by omega
  change a.bandLogDensity K x = a.bandLogDensity (fun _ _ => 0) 0
  have hcov : referenceUV_bandOccurrenceCovariance K a.blackChirality a.whiteChirality
      (a.blackPosition x) (a.whitePosition x) =
    referenceUV_bandOccurrenceCovariance (fun _ _ => 0) a.blackChirality a.whiteChirality
      (a.blackPosition 0) (a.whitePosition 0) := by
    ext i k
    have hi := i.isLt
    omega
  unfold ReferenceUVSelectedCoefficient.bandLogDensity
  rw [hcov]
  rfl

private theorem torusCellPotential_integral
    (w t : ℝ) (hw : 0 < w) (ht : 0 < t) [Fact (0 < w*t)] (ht1 : 1 ≤ t) :
    (∫ x, referencePlanar_widthPeriodicLift w (w*t) x
      ∂(volume.restrict (Metric.closedBall 0 (w*t/2)))) = 1 := by
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  let : Fact (0 < t) := ⟨ht⟩
  let v := referencePlanar_widthTorusPotential t w ht hw
  have hv := (hpot t ht ht1).continuous
  have hl := referenceUV_squareCellLift_preserving (w*t)
  rw [← referencePlanar_widthTorusPotential_lift t w ht hw, ← hl.map_eq,
    integral_map hl.measurable.aemeasurable
      (hv.measurable.comp (referenceUV_toSquareTorus_measurable _)).aestronglyMeasurable]
  simp only [Function.comp_apply, referenceUV_squareCellLift_quotient]
  have H := referencePlanar_widthTorusPotential_fourier t w ht hw (0 : ℤ × ℤ)
  simpa [referenceUV_potentialFourier, referenceUV_densityPhase,
    TiltedIsing.Impl.Reference.GMT20Parameters.gaussianWeight] using H

private theorem torusOrderedBareQuartic_mass
    (w t : ℝ) (hw : 0 < w) (ht : 0 < t) (ht1 : 1 ≤ t)
    (M n : ℕ) (h : ℤ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referenceUV_torusOrderedCoefficient (r := 1) (w*t) (mul_pos hw ht)
      (referencePlanar_widthTorusPotential t w ht hw) Fin.elim0 α M h n j univ =
      ∑ s ∈ Finset.univ.filter (fun s : ↥(referenceUV_bareSelections 1 0 4) =>
        referenceUV_bareRetainedWord Fin.elim0 s = α), bareQuarticConstant s j := by
  classical
  let : Fact (0 < t) := ⟨ht⟩
  let : Fact (0 < w*t) := ⟨mul_pos hw ht⟩
  have hwL : w ≤ w*t := le_mul_of_one_le_right hw.le ht1
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  let V := referencePlanar_widthPeriodicLift w (w*t)
  have hVr : V = referencePlanar_widthTorusPotential t w ht hw ∘
      referenceUV_toSquareTorus (w*t) :=
    (referencePlanar_widthTorusPotential_lift t w ht hw).symm
  have hVm : Measurable V := by
    rw [hVr]
    exact (hpot t ht ht1).continuous.measurable.comp (referenceUV_toSquareTorus_measurable _)
  have hVe : ∀ x, V (-x) = V x := by
    intro x
    rw [hVr]
    have hneg : referenceUV_toSquareTorus (w*t) (-x) = -referenceUV_toSquareTorus (w*t) x := by
      simp [referenceUV_toSquareTorus]
    simp only [Function.comp_apply, hneg, (hpot t ht ht1).even]
  unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, one_smul,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [referencePlanar_widthAnchoredLog_eq_lifted w t hw ht ht1 M h n Fin.elim0 s j]
  let out := referenceUV_reanchor j ∘ fun x : ReferenceUVBarePositions 1 0 =>
    fun i => x (referenceUV_bareOutputSite s i)
  have hout : Measurable out := (referenceUV_reanchor_measurable j).comp
    (Measurable.of_eval fun i => measurable_pi_apply _)
  rw [VectorMeasure.map_apply _ hout MeasurableSet.univ, preimage_univ, withDensityᵥ_apply
    (referencePlanar_widthLiftedDensity_integrable w (w*t) hw (mul_pos hw ht) hwL M h n Fin.elim0 s j)
    MeasurableSet.univ, Measure.restrict_univ]
  unfold referencePlanar_widthLiftedDensity
  have hm : MeasurableSet (referencePlanar_centralConfigs (w*t) (referenceUV_bareOutputSite s j)) := by
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  rw [integral_indicator hm, ← referencePlanar_torusPinned_eq_restrict]
  simp_rw [bareQuarticBandLogDensity_eq_constant]
  rw [integral_mul_const]
  have hp : (fun x : Fin 2 → ℝ × ℝ => referencePlanar_barePotential (r := 1) (q := 0) V x) =
      fun x => V (x 0-x 1) := by
    funext x
    simp [referencePlanar_barePotential, referenceUV_barePair]
  rw [hp]
  change (∫ x : Fin 2 → ℝ × ℝ, V (x 0-x 1)
    ∂(Measure.pi fun i => if i = referenceUV_bareOutputSite s j then Measure.dirac 0
      else volume.restrict (Metric.closedBall 0 (w*t/2)))) * _ = _
  rw [pinnedEdge_integral _ _ V hVm hVe, torusCellPotential_integral w t hw ht ht1, one_mul]

private theorem torusBareQuartic_mass_independent
    (w t u : ℝ) (hw : 0 < w) (ht : 0 < t) (hu : 0 < u) (ht1 : 1 ≤ t) (hu1 : 1 ≤ u)
    (M M' : ℕ) (h h' : ℤ) (n n' : ℕ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referenceUV_torusCoefficient (r := 1) (w*t) (mul_pos hw ht)
      (referencePlanar_widthTorusPotential t w ht hw) Fin.elim0 α M h n j univ =
    referenceUV_torusCoefficient (r := 1) (w*u) (mul_pos hw hu)
      (referencePlanar_widthTorusPotential u w hu hw) Fin.elim0 α M' h' n' j univ := by
  classical
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply]
  apply congrArg (fun z : ℂ => (((4 : ℕ).factorial : ℂ) * ((0 : ℕ).factorial : ℂ))⁻¹ • z)
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hX : Measurable (fun x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ => x ∘ (p.sumCongr q)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  simp only [VectorMeasure.map_apply _ hX MeasurableSet.univ, preimage_univ,
    Subsingleton.elim ((Fin.elim0 : Fin 0 → Bool) ∘ q.symm) Fin.elim0,
    torusOrderedBareQuartic_mass w t hw ht ht1, torusOrderedBareQuartic_mass w u hw hu hu1]

/-- The order-one quartic constant readouts agree exactly at any pair of cutoffs
for the normalized potential. There are no internal contractions,
and the only interaction edge has integral one in both volumes. -/
theorem referencePlanar_p115_bareQuarticMass_eq
    (w t : ℝ) (hw : 0 < w) (ht : 0 < t) (ht1 : 1 ≤ t)
    (M : ℕ) (h : ℤ) (n : ℕ) (h' : ℤ) (n' : ℕ)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referenceUV_torusCoefficient (r := 1) (w*t) (mul_pos hw ht)
      (referencePlanar_widthTorusPotential t w ht hw) Fin.elim0 α M h n j univ =
    referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α h' n' j univ := by
  let P := referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α h' n' j
  let T := referenceUV_torusCoefficient (r := 1) (w*t) (mul_pos hw ht)
    (referencePlanar_widthTorusPotential t w ht hw) Fin.elim0 α M h n j
  let M' := (h'+(n' : ℤ)).toNat
  have H := referencePlanar_widthCoefficient_tendsto (r := 1) w hw M' h' n'
    (Int.self_le_toNat _) Fin.elim0 α j
  suffices ‖P univ - T univ‖ₑ ≤ 0 from
    (sub_eq_zero.mp (enorm_eq_zero.mp (le_antisymm this bot_le))).symm
  apply ge_of_tendsto H
  filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
  let u := referencePlanar_side k / w
  have hu : 0 < u := div_pos (referencePlanar_side_pos k) hw
  let Q := referenceUV_torusCoefficient (r := 1) (w*u) (mul_pos hw hu)
    (referencePlanar_widthTorusPotential u w hu hw) Fin.elim0 α M' h' n' j
  have hz : T univ = Q univ :=
    torusBareQuartic_mass_independent w t u hw ht hu ht1 ((one_le_div hw).2 hk) M M' h h' n n' α j
  rw [hz, ← sub_apply]
  exact VectorMeasure.enorm_measure_le_variation (P-Q) univ

end TiltedIsing.Impl.RG
