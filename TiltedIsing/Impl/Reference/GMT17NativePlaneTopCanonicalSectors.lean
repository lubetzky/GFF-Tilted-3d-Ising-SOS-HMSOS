-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourReadout
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourProbe
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopReadoutLimits
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourSummability
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopLeadingOrders
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Canonical contours for the actual low-order readout

The determinant and shuffle transport is applied at the incoming
degrees selected by the bare power. The scalar weights retain the
bare activities, the outgoing factorial and the insertion factorial.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

private theorem fixedDegree_one {m k : ℕ} (D : PlaneWickDatum 1 m) :
    D.degree 0 = k ↔ D.degree = fun _ => k := by
  refine ⟨fun h => funext fun i => ?_, fun h => congrFun h 0⟩
  rwa [Subsingleton.elim i 0]

private theorem fixedDegree_pair {m : ℕ} (D : PlaneWickDatum 2 m) :
    D.degree 0 = 1 ∧ D.degree 1 = 1 ↔ D.degree = fun _ => 1 := by
  refine ⟨fun h => funext fun i => ?_, fun h => ⟨congrFun h 0, congrFun h 1⟩⟩
  fin_cases i
  · exact h.1
  · exact h.2

private theorem planeTopSector_summable {ι : Type*} {m : ℕ}
    (probe : ι → Fin (2 * (m + 1)) → Leg) (wt : ι → ℂ)
    {s k : ℕ} (degree : Fin (s + 1) → ℕ) (hd : ∑ i, degree i = k)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hmajor : Summable (fun i : PlaneTopReadoutDatum ι m =>
      ρ ^ (planeWickBarePower i.2.2 - k) * ‖planeTopReadoutDatumCoeff probe wt i‖)) :
    Summable (fun i : ι × PlaneWickDatum (s + 1) m => if i.2.degree = degree then
      wt i.1 * planeWickTerm (planeCovariance 0 0) planeBareUnit (probe i.1) i.2
      else 0) := by
  let e (i : ι × PlaneWickDatum (s + 1) m) : PlaneTopReadoutDatum ι m :=
    (i.1, ⟨s, i.2⟩)
  have he : Function.Injective e := by
    rintro ⟨x, D⟩ ⟨y, E⟩ h
    obtain ⟨rfl, hDE⟩ := Prod.mk.inj h
    cases Sigma.mk.inj hDE |>.2
    rfl
  apply Summable.of_norm
  refine ((hmajor.comp_injective he).mul_left ((s + 1).factorial : ℝ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  rintro ⟨x, D⟩
  by_cases hD : D.degree = degree
  · have hp : planeWickBarePower D = k := by rw [planeWickBarePower, hD, hd]
    have hfac : ((s + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    change ‖(if D.degree = degree then _ else _)‖ ≤
      ((s + 1).factorial : ℝ) * (ρ ^ (planeWickBarePower D - k) *
        ‖planeTopReadoutDatumCoeff probe wt (x, ⟨s, D⟩)‖)
    simp only [ite_eq_left hD, hp, Nat.sub_self, pow_zero, one_mul, planeTopReadoutDatumCoeff,
      norm_mul, norm_inv, Complex.norm_natCast]
    apply le_of_eq
    rw [← mul_assoc, mul_left_comm ((s + 1).factorial : ℝ),
      mul_inv_cancel₀ hfac, mul_one]
  · simp only [ite_eq_right hD, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hρ.le _) (norm_nonneg _))

private theorem planeTopSector_tsum {ι κ : Type*} (f : ι → κ → ℂ) (p : κ → Prop) [DecidablePred p]
    (hs : Summable (fun i : ι × κ => if p i.2 then f i.1 i.2 else 0)) :
    (∑' x, ∑' d, if p d then f x d else 0) = ∑' i : ι × Subtype p, f i.1 i.2 := by
  let e : ι × Subtype p → ι × κ := fun i => (i.1, i.2.val)
  have he : Function.Injective e := fun _ _ h =>
    Prod.ext (congrArg (fun v : ι × κ => v.1) h)
      (Subtype.ext (congrArg (fun v : ι × κ => v.2) h))
  have hh := hs.comp_injective he
  have hf : Summable (fun i : ι × Subtype p => f i.1 i.2) := by
    apply hh.congr
    intro i
    exact ite_eq_left i.2.property
  rw [hf.tsum_prod]
  apply tsum_congr
  intro x
  calc
    _ = ∑' d : κ, ({d | p d} : Set κ).indicator (f x) d := by
      apply tsum_congr
      intro d
      by_cases hd : p d <;> simp [Set.indicator, hd]
    _ = _ := (tsum_subtype {d | p d} (f x)).symm

/-- The canonical plaquette contour in the slot order of the bare action. -/
def planeTopPlaquetteOffsets (s : ℕ) : PlaneSlot (fun _ : Fin (s + 1) => 1) → Position :=
  fun b => plaquetteOffset b.2

private theorem planeTopPlaquetteBare_restored (s : ℕ) (i : Fin (s + 1))
    (v : Fin 4 → Leg) :
    planeBareUnit 1 v * (∏ j, fermiPhase (v j).2 (v j).1) =
      (-1 / 16 : ℂ) *
        planeTopRestoredBareContour (fun b => planeTopPlaquetteOffsets s ⟨i, b⟩) 0 v := by
  have hunit : bareCoordinate (plaquetteParameter 1) = 1 :=
    bareCoordinate_plaquetteParameter (by norm_num)
  simp only [planeBareUnit, planeBare, hunit, planeBareQuarticKernel, plaquetteActivity,
    Complex.ofReal_one, planeTopRestoredBareContour, planeTopPlaquetteOffsets]
  ring

private theorem kineticLeadingRestricted :
    planeTopLinearRatioCoeff =
      ∑' i : Position × {D : PlaneWickDatum 1 0 // D.degree = fun _ => 1},
        planeTopKineticWeight i.1 *
          planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopKineticProbe i.1) i.2.val := by
  obtain ⟨ρ, hρ, hk, _⟩ := planeTopReadouts_has_summable_majorants
  have hsum := planeTopSector_summable (m := 0) planeTopKineticProbe planeTopKineticWeight
    (s := 0) (k := 1) (fun _ => 1) (by simp) hρ hk
  let f (x : Position) (D : PlaneWickDatum 1 0) := planeTopKineticWeight x *
    planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopKineticProbe x) D
  calc
    _ = ∑' x : Position, ∑' D : PlaneWickDatum 1 0, if D.degree 0 = 1 then f x D else 0 :=
      planeTopLinearRatioCoeff_eq_onePlaquette
    _ = ∑' x : Position, ∑' D : PlaneWickDatum 1 0,
        if D.degree = (fun _ => 1) then f x D else 0 :=
      tsum_congr (fun x => tsum_congr (fun D => if_congr (fixedDegree_one D) rfl rfl))
    _ = _ := planeTopSector_tsum f (fun D => D.degree = fun _ => 1) hsum

private theorem kineticLeadingContourMass :
    Summable (fun q : PlaneTopContourDatum (fun _ : Fin 1 => 1) 0 =>
      planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 0)
        planeTopOrderedKineticWeight (fun _ => 1) q) :=
  (planeTopContourOne_norm_summable (m := 0) (planeCovariance 0 0)
    (planeTopPlaquetteOffsets 0) planeTopOrderedKineticWeight
    planeTopOrderedKineticWeight_zero_of_unpinned).of_norm

/-- The actual linear kinetic coefficient as a canonical one-plaquette
sum. The outgoing factorial remains as the factor one half. -/
theorem planeTopLinearRatioCoeff_eq_canonical :
    planeTopLinearRatioCoeff = (-1 / 32 : ℂ) *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 1) 0,
        planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 0)
          planeTopOrderedKineticWeight (fun _ => 1) q := by
  rw [kineticLeadingRestricted]
  have h := planeTopContourReadout_hasSum_of_summable (s := 0) (m := 0) (degree := fun _ => 1)
    (planeCovariance 0 0) (planeCovariance_skew_of_norm_lt_one 0 (by simp)) planeBareUnit
    (planeTopPlaquetteOffsets 0) (fun _ => by exact (show Function.Injective plaquetteOffset by decide))
    (fun _ => -1 / 16) (planeTopPlaquetteBare_restored 0) (by decide)
    planeTopKineticProbe planeTopKineticProbe_injective planeTopKineticWeight planeTopOrderedKineticWeight
    planeTopOrderedKineticWeight_eq planeTopOrderedKineticWeight_zero_of_not_probe kineticLeadingContourMass
  rw [h.tsum_eq]
  congr 1
  norm_num [Fin.prod_univ_one, Nat.factorial]

/-- The two-plaquette sector of the actual quadratic quartic coefficient,
with its insertion factorial and outgoing factorial. -/
theorem planeTopPairEllCoeff_eq_canonical :
    (∑' x : PlaneTopQuarticProbe, ∑' D : PlaneWickDatum 2 1,
      if D.degree 0 = 1 ∧ D.degree 1 = 1 then planeTopQuarticWeight x * (2 : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D else 0) =
    ((2 * 16 ^ 2 * 24 : ℂ)⁻¹) *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 1)
          planeTopOrderedQuarticWeight (fun _ => 1) q := by
  obtain ⟨ρ, hρ, _, hq⟩ := planeTopReadouts_has_summable_majorants
  have hsum := planeTopSector_summable (m := 1) planeTopQuarticProbe planeTopQuarticWeight
    (s := 1) (k := 2) (fun _ => 1) (by simp) hρ hq
  let f (x : PlaneTopQuarticProbe) (D : PlaneWickDatum 2 1) := planeTopQuarticWeight x *
    planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D
  have hr := planeTopSector_tsum f
    (fun D : PlaneWickDatum 2 1 => D.degree = fun _ => 1) hsum
  calc
    _ = (2 : ℂ)⁻¹ *
      ∑' x : PlaneTopQuarticProbe, ∑' D : PlaneWickDatum 2 1,
        if D.degree = (fun _ => 1) then f x D else 0 := by
      simp only [← tsum_mul_left]
      apply tsum_congr
      intro x
      apply tsum_congr
      intro D
      rw [if_congr (fixedDegree_pair D) rfl rfl]
      split_ifs <;> simp only [f, mul_zero] <;> ring
    _ = _ := ?_
  rw [hr]
  have h := planeTopContourReadout_hasSum_of_summable (s := 1) (m := 1) (degree := fun _ => 1)
    (planeCovariance 0 0) (planeCovariance_skew_of_norm_lt_one 0 (by simp)) planeBareUnit
    (planeTopPlaquetteOffsets 1) (fun _ => by exact (show Function.Injective plaquetteOffset by decide))
    (fun _ => -1 / 16) (planeTopPlaquetteBare_restored 1) (by decide)
    planeTopQuarticProbe planeTopQuarticProbe_injective planeTopQuarticWeight planeTopOrderedQuarticWeight
    planeTopOrderedQuarticWeight_eq planeTopOrderedQuarticWeight_zero_of_not_probe
    ((planeTopContourTwoPlaquettes_norm_summable (planeTopPlaquetteOffsets 1)
      planeTopOrderedQuarticWeight planeTopOrderedQuarticWeight_zero_of_unpinned
      1 planeTopOrderedQuarticWeight_norm_le).of_norm)
  rw [h.tsum_eq]
  rw [← mul_assoc]
  congr 1
  norm_num [Fin.prod_univ_two, Nat.factorial]

end TiltedIsing.Impl.Reference.GMT17Native
