-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftFinitePatch
public import TiltedIsing.External.BoundedBirkhoff

import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# Almost sure sublinear growth of the canonical lozenge lift

Route B for `lem:positive-density-proper-lift#sublinear-growth`,
the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. The only external ingredient is the bounded
one-dimensional Birkhoff convergence input, imported from its frozen declaration.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open Filter
open TiltedIsing.Impl.Dimers
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The arithmetic average used in the bounded Birkhoff input. -/
noncomputable def boundedBirkhoffAverage
    (S : Dimers.PlaneHoneycombMatching → Dimers.PlaneHoneycombMatching)
    (h : Dimers.PlaneHoneycombMatching → ℝ) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) : ℝ :=
  birkhoffAverage ℝ S h n M

/-- The canonical diagonal translation action, with the sign convention of
`LiftMeanSlope.lean`. -/
def liftShift (k : HexCoord) : Dimers.PlaneHoneycombMatching → Dimers.PlaneHoneycombMatching :=
  translatePlaneMatching (-k)

private theorem canonicalLift_origin (M : Dimers.PlaneHoneycombMatching) :
    diagonalLiftHeight M (0, 0) = 0 := by
  have h := diagonalLiftHeight_integer M (0, 0)
  have hh : matchingHeight M (0, 0) = 0 := by
    change matchingHeight M 0 = 0
    exact matchingHeight_zero M
  simpa [diagonalPointOfHexCoord, hh] using h

private theorem canonicalLift_lipschitz
    (M : Dimers.PlaneHoneycombMatching) (t s : DiagonalPoint) :
    |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤ 15 * periodDistance true t s := by
  have ht := (diagonalSurfacePoint_spec M t).1
  have hs := (diagonalSurfacePoint_spec M s).1
  have hl := steppedSurface_lipschitz (matchingSurface_monotone M) ht hs
  rw [(diagonalSurfacePoint_spec M t).2, (diagonalSurfacePoint_spec M s).2] at hl
  have hcoord : |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| ≤
      ∑ i : Fin 3, |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i| :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin 3 => |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hheight : |diagonalLiftHeight M t - diagonalLiftHeight M s| =
      |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| := by
    simp [diagonalLiftHeight]
  rw [hheight]
  exact hcoord.trans hl

/-- A fixed lattice increment of the normalized lift, based at the origin. -/
noncomputable def liftDirectionObservable (v : HexCoord)
    (M : Dimers.PlaneHoneycombMatching) : ℝ :=
  diagonalLiftHeight M (diagonalPointOfHexCoord v)

/-- The one-step observable is the normalized lift increment from the origin. -/
theorem liftDirectionObservable_eq_increment (v : HexCoord)
    (M : Dimers.PlaneHoneycombMatching) :
    liftDirectionObservable v M = diagonalLiftIncrement M (0, 0) v := by
  unfold liftDirectionObservable diagonalLiftIncrement
  rw [canonicalLift_origin, sub_zero]
  have hz : ((0, 0) : DiagonalPoint) + diagonalPointOfHexCoord v =
      diagonalPointOfHexCoord v := zero_add _
  rw [hz]

/-- The normalized lift along a lattice ray. -/
noncomputable def liftRayValue (v : HexCoord) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) : ℝ :=
  diagonalLiftHeight M (diagonalPointOfHexCoord (n • v))

/-- The lattice ray average of the normalized lift. -/
noncomputable def liftRayAverage (v : HexCoord) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) : ℝ :=
  if n = 0 then 0 else liftRayValue v n M / n

/-- A shifted ray average, with a positive denominator for every natural index. -/
noncomputable def liftDirectionalAverage (v : HexCoord) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) : ℝ :=
  liftRayValue v (n + 1) M / (n + 1)

private theorem measurable_liftShift (k : HexCoord) :
    Measurable (liftShift k) := by
  have hpi : Measurable (fun M : Dimers.PlaneHoneycombMatching =>
      fun v : HexVertex => M.val (translateHex (-(-k)) v)) :=
    measurable_pi_iff.mpr fun v =>
      (measurable_pi_apply (translateHex (-(-k)) v)).comp measurable_subtype_coe
  unfold liftShift translatePlaneMatching
  exact hpi.subtype_mk

private theorem liftShift_measurePreserving (L : StationaryErgodicLozengeLaw)
    (k : HexCoord) : MeasurePreserving (liftShift k) L.measure L.measure := by
  refine ⟨measurable_liftShift k, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (measurable_liftShift k) hA]
  exact L.stationary_set k A hA

private theorem liftShift_add (k l : HexCoord) (M : Dimers.PlaneHoneycombMatching) :
    liftShift k (liftShift l M) = liftShift (k + l) M := by
  apply Subtype.ext
  funext v
  change M.val (translateHex (-(-l)) (translateHex (-(-k)) v)) =
    M.val (translateHex (-(-(k + l))) v)
  congr 1
  ext <;> simp [translateHex] <;> ring

private theorem liftShift_iterate (v : HexCoord) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) :
    (liftShift v)^[n] M = liftShift (n • v) M := by
  induction n with
  | zero =>
      ext v
      simp [liftShift, translatePlaneMatching, translateHex]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [ih, liftShift_add]
      congr 1
      ext <;> simp [nsmul_eq_mul, add_mul] <;> ring

/-- The difference-coordinate chart respects lattice addition. -/
theorem diagonalPointOfHexCoord_add (k l : HexCoord) :
    diagonalPointOfHexCoord (k + l) =
      diagonalPointOfHexCoord k + diagonalPointOfHexCoord l := by
  ext <;> simp [diagonalPointOfHexCoord] <;> ring

/-- The canonical height transforms by the additive lift cocycle under every lattice shift. -/
theorem liftShift_height (M : Dimers.PlaneHoneycombMatching) (k : HexCoord)
    (t : DiagonalPoint) :
    diagonalLiftHeight (liftShift k M) t =
      diagonalLiftHeight M (t + diagonalPointOfHexCoord k) -
        diagonalLiftHeight M (diagonalPointOfHexCoord k) := by
  rw [liftShift, diagonalLiftHeight_translate]
  rw [← diagonalLiftHeight_integer M k]

/-- The lattice-ray height is the Birkhoff sum of its one-step height observable. -/
theorem liftRayValue_eq_birkhoffSum (v : HexCoord) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) :
    liftRayValue v n M =
      birkhoffSum (liftShift v) (liftDirectionObservable v) n M := by
  induction n with
  | zero =>
      simp [liftRayValue, diagonalPointOfHexCoord, canonicalLift_origin]
  | succ n ih =>
      rw [liftRayValue, birkhoffSum_succ_apply, ← ih]
      have hstep := liftShift_height M (n • v) (diagonalPointOfHexCoord v)
      have hpoint : diagonalPointOfHexCoord (n • v + v) =
          diagonalPointOfHexCoord (n • v) + diagonalPointOfHexCoord v := by
        exact diagonalPointOfHexCoord_add _ _
      have hsucc : (n + 1) • v = n • v + v := by
        calc
          (n + 1) • v = n • v + 1 • v := by rw [add_nsmul]
          _ = n • v + v := by simp
      have hcomm : diagonalPointOfHexCoord v + diagonalPointOfHexCoord (n • v) =
          diagonalPointOfHexCoord (n • v) + diagonalPointOfHexCoord v := by
        abel
      rw [hcomm] at hstep
      rw [hsucc, hpoint]
      rw [liftShift_iterate]
      dsimp [liftDirectionObservable]
      rw [hstep]
      simp only [liftRayValue]
      ring

/-- The shifted ray average is the Birkhoff average of the one-step observable. -/
theorem liftDirectionalAverage_eq_birkhoffAverage (v : HexCoord) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) :
    liftDirectionalAverage v n M =
      birkhoffAverage ℝ (liftShift v) (liftDirectionObservable v) (n + 1) M := by
  rw [liftDirectionalAverage, liftRayValue_eq_birkhoffSum]
  simp [birkhoffAverage, div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- Measurability of a fixed lattice-direction observable. -/
theorem liftDirectionObservable_measurable (v : HexCoord) :
    Measurable (liftDirectionObservable v) := by
  exact diagonalLiftHeight_measurable (diagonalPointOfHexCoord v)

/-- Measurability of every shifted ray average. -/
theorem liftDirectionalAverage_measurable (v : HexCoord) (n : ℕ) :
    Measurable (liftDirectionalAverage v n) := by
  change Measurable (fun M : Dimers.PlaneHoneycombMatching =>
    diagonalLiftHeight M (diagonalPointOfHexCoord ((n + 1) • v)) / (n + 1))
  exact (diagonalLiftHeight_measurable _).div_const _

private theorem abs_birkhoffAverage_le {Ω : Type} [MeasurableSpace Ω]
    (S : Ω → Ω) (h : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ω, |h ω| ≤ C) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    |birkhoffAverage ℝ S h n ω| ≤ C := by
  have hsum : |birkhoffSum S h n ω| ≤ (n : ℝ) * C := by
    unfold birkhoffSum
    calc
      |∑ k ∈ Finset.range n, h ((S^[k]) ω)| ≤
          ∑ k ∈ Finset.range n, |h ((S^[k]) ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, C := by
        apply Finset.sum_le_sum
        intro k hk
        exact hbound ((S^[k]) ω)
      _ = (n : ℝ) * C := by simp [nsmul_eq_mul]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [birkhoffAverage, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hnR)]
  calc
    (n : ℝ)⁻¹ * |birkhoffSum S h n ω| ≤
        (n : ℝ)⁻¹ * ((n : ℝ) * C) := by
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C := by field_simp

/-- Uniform bound on all ray averages from the one-step cocycle bound. -/
theorem liftDirectionalAverage_bound (v : HexCoord) (C : ℝ)
    (hC : 0 ≤ C)
    (hbound : ∀ M : Dimers.PlaneHoneycombMatching,
      |liftDirectionObservable v M| ≤ C) (n : ℕ)
    (M : Dimers.PlaneHoneycombMatching) :
    |liftDirectionalAverage v n M| ≤ C := by
  rw [liftDirectionalAverage_eq_birkhoffAverage]
  exact abs_birkhoffAverage_le (liftShift v) (liftDirectionObservable v) C hC
    hbound (n + 1) (Nat.succ_pos n) M

/-- The limsup of the normalized lift along a lattice ray. -/
noncomputable def liftDirectionalLimsup (v : HexCoord)
    (M : Dimers.PlaneHoneycombMatching) : ℝ :=
  Filter.limsup (fun n : ℕ => liftDirectionalAverage v n M) atTop

/-- Translating a matching changes a ray average by a bounded endpoint term. -/
theorem liftDirectionalAverage_shift_bound (L : StationaryErgodicLozengeLaw)
    (v k : HexCoord) (n : ℕ) (M : Dimers.PlaneHoneycombMatching) :
    |liftDirectionalAverage v n (liftShift k M) - liftDirectionalAverage v n M| ≤
      (15 * periodDistance true (0, 0) (diagonalPointOfHexCoord k) * 2) / (n + 1) := by
  let t := diagonalPointOfHexCoord ((n + 1) • v)
  let p := diagonalPointOfHexCoord k
  have htrans : diagonalLiftHeight (liftShift k M) t =
      diagonalLiftHeight M (t + p) - diagonalLiftHeight M p := by
    simpa [t, p] using liftShift_height M k t
  have hdist : periodDistance true (t + p) t = periodDistance true p (0, 0) := by
    simp [periodDistance, triangularDistanceSq]
  have hLip := canonicalLift_lipschitz M (t + p) t
  rw [hdist] at hLip
  have hkp := (positive_density_proper_lift_mean_slope L).1 M (0, 0) k
  have hkp' : |diagonalLiftHeight M p| ≤ 15 * periodDistance true (0, 0) p := by
    have hp0 : ((0, 0) : DiagonalPoint) + diagonalPointOfHexCoord k =
        diagonalPointOfHexCoord k := zero_add _
    rw [diagonalLiftIncrement, hp0, canonicalLift_origin, sub_zero] at hkp
    simpa [p, periodDistance, triangularDistanceSq] using hkp
  have hnum : |diagonalLiftHeight M (t + p) - diagonalLiftHeight M p -
      diagonalLiftHeight M t| ≤ 15 * periodDistance true (0, 0) p * 2 := by
    have hsum : |diagonalLiftHeight M (t + p) - diagonalLiftHeight M p -
        diagonalLiftHeight M t| ≤
        |diagonalLiftHeight M (t + p) - diagonalLiftHeight M t| +
          |diagonalLiftHeight M p| := by
      have heq : diagonalLiftHeight M (t + p) - diagonalLiftHeight M p -
          diagonalLiftHeight M t =
          (diagonalLiftHeight M (t + p) - diagonalLiftHeight M t) -
            diagonalLiftHeight M p := by ring
      rw [heq]
      simpa [abs_neg] using abs_sub_le
        (diagonalLiftHeight M (t + p) - diagonalLiftHeight M t) 0
        (diagonalLiftHeight M p)
    calc
      _ ≤ 15 * periodDistance true (0, 0) p + 15 * periodDistance true (0, 0) p := by
        have hLip' : |diagonalLiftHeight M (t + p) - diagonalLiftHeight M t| ≤
            15 * periodDistance true (0, 0) p := by
          have hsym : periodDistance true p (0, 0) = periodDistance true (0, 0) p := by
            simp [periodDistance, triangularDistanceSq]
          rw [hsym] at hLip
          exact hLip
        exact hsum.trans (add_le_add hLip' hkp')
      _ = _ := by ring
  rw [liftDirectionalAverage, liftDirectionalAverage, liftRayValue, liftRayValue, htrans]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hnR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  change |(diagonalLiftHeight M (t + p) - diagonalLiftHeight M p) /
      (n + 1 : ℝ) - diagonalLiftHeight M t / (n + 1 : ℝ)| ≤ _
  rw [← sub_div, abs_div]
  rw [abs_of_pos hnR]
  exact div_le_div_of_nonneg_right hnum (le_of_lt hnR)

/-- Each fixed-direction limsup is unchanged by a lattice shift. -/
theorem liftDirectionalLimsup_shift (L : StationaryErgodicLozengeLaw)
    (v k : HexCoord) (M : Dimers.PlaneHoneycombMatching) :
    liftDirectionalLimsup v (liftShift k M) = liftDirectionalLimsup v M := by
  let u : ℕ → ℝ := fun n => liftDirectionalAverage v n (liftShift k M)
  let w : ℕ → ℝ := fun n => liftDirectionalAverage v n M
  let d : ℕ → ℝ := fun n => u n - w n
  let C := 15 * periodDistance true (0, 0) (diagonalPointOfHexCoord v)
  have hC : 0 ≤ C := by dsimp [C, periodDistance]; positivity
  have hb : ∀ n, |u n| ≤ C ∧ |w n| ≤ C := by
    intro n
    constructor
    · exact liftDirectionalAverage_bound v C hC (by
        intro M'
        rw [liftDirectionObservable_eq_increment]
        simpa [C, periodDistance, triangularDistanceSq] using
          (positive_density_proper_lift_mean_slope L).1 M' (0, 0) v) n
        (liftShift k M)
    · exact liftDirectionalAverage_bound v C hC (by
        intro M'
        rw [liftDirectionObservable_eq_increment]
        simpa [C, periodDistance, triangularDistanceSq] using
          (positive_density_proper_lift_mean_slope L).1 M' (0, 0) v) n M
  let K := 15 * periodDistance true (0, 0) (diagonalPointOfHexCoord k) * 2
  have hK : 0 ≤ K := by dsimp [K, periodDistance]; positivity
  have hupper : Tendsto (fun n : ℕ => K / (n + 1)) atTop (nhds 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat K).comp
      (tendsto_add_atTop_nat 1)
    have heq : (fun n : ℕ => K / (n + 1)) =
        fun n => K / ((n + 1 : ℕ) : ℝ) := by
      funext n
      push_cast
      ring
    rw [heq]
    exact hcomp
  have hlower : Tendsto (fun n : ℕ => -K / (n + 1)) atTop (nhds 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat (-K)).comp
      (tendsto_add_atTop_nat 1)
    have heq : (fun n : ℕ => -K / (n + 1)) =
        fun n => -K / ((n + 1 : ℕ) : ℝ) := by
      funext n
      push_cast
      ring
    rw [heq]
    exact hcomp
  have hdiff : Tendsto d atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [] with n
      have hh := liftDirectionalAverage_shift_bound L v k n M
      dsimp [d, u, w, K]
      simpa [neg_div] using (abs_le.mp hh).1
    · filter_upwards [] with n
      have hh := liftDirectionalAverage_shift_bound L v k n M
      dsimp [d, u, w, K]
      exact (abs_le.mp hh).2
  have hbound (D : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ D) :
      IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f := by
    constructor
    · exact Filter.isBoundedUnder_of ⟨D, fun n => (abs_le.mp (hf n)).2⟩
    · exact Filter.isBoundedUnder_of ⟨-D, fun n => (abs_le.mp (hf n)).1⟩
  have hu := hbound C u (fun n => (hb n).1)
  have hw := hbound C w (fun n => (hb n).2)
  have hdBound : ∀ n, |d n| ≤ 2 * C := by
    intro n
    dsimp [d, u, w]
    calc
      |liftDirectionalAverage v n (liftShift k M) - liftDirectionalAverage v n M| ≤
          |liftDirectionalAverage v n (liftShift k M)| +
            |liftDirectionalAverage v n M| := abs_sub _ _
      _ ≤ C + C := add_le_add (hb n).1 (hb n).2
      _ = 2 * C := by ring
  have hlimd := hdiff.limsup_eq
  have hlimneg := hdiff.neg.limsup_eq
  have h1 : Filter.limsup u atTop ≤ Filter.limsup w atTop := by
    have hdb := hbound (2 * C) d hdBound
    calc
      Filter.limsup u atTop = Filter.limsup (fun n => w n + d n) atTop := by
        congr 1
        funext n
        dsimp [d]
        ring
      _ ≤ Filter.limsup w atTop + Filter.limsup d atTop :=
        limsup_add_le hw.2 hw.1 hdb.2.isCoboundedUnder_le hdb.1
      _ = Filter.limsup w atTop := by rw [hlimd]; simp
  have h2 : Filter.limsup w atTop ≤ Filter.limsup u atTop := by
    have hnegBound : ∀ n, |-d n| ≤ 2 * C := by
      intro n
      simpa [abs_neg] using hdBound n
    have hdb := hbound (2 * C) (fun n => -d n) hnegBound
    calc
      Filter.limsup w atTop = Filter.limsup (fun n => u n + (-d n)) atTop := by
        congr 1
        funext n
        dsimp [d]
        ring
      _ ≤ Filter.limsup u atTop + Filter.limsup (fun n => -d n) atTop :=
        limsup_add_le hu.2 hu.1 hdb.2.isCoboundedUnder_le hdb.1
      _ = Filter.limsup u atTop := by rw [hlimneg]; simp
  have heq : Filter.limsup u atTop = Filter.limsup w atTop := le_antisymm h1 h2
  exact heq

/-- The bounded Birkhoff input gives a directional almost-sure limit. -/
theorem liftDirection_ae_convergent (L : StationaryErgodicLozengeLaw)
    (hB : BoundedBirkhoffInput) (v : HexCoord) :
    ∀ᵐ M ∂L.measure, ∃ ℓ : ℝ,
      Tendsto (fun n : ℕ => liftDirectionalAverage v n M) atTop (nhds ℓ) := by
  letI := L.probability
  let C := 15 * periodDistance true (0, 0)
    ((0, 0) + diagonalPointOfHexCoord v)
  have hC : 0 ≤ C := by
    dsimp [C, periodDistance]
    positivity
  have hbound : ∀ M : Dimers.PlaneHoneycombMatching,
      |liftDirectionObservable v M| ≤ C := by
    intro M
    rw [liftDirectionObservable_eq_increment]
    simpa [C] using (positive_density_proper_lift_mean_slope L).1 M (0, 0) v
  have hBirkhoff := hB Dimers.PlaneHoneycombMatching L.measure
    (liftShift v) (liftDirectionObservable v)
    (liftShift_measurePreserving L v) (liftDirectionObservable_measurable v)
    ⟨C, hC, Filter.Eventually.of_forall hbound⟩
  filter_upwards [hBirkhoff] with M hM
  rcases hM with ⟨ℓ, hℓ⟩
  refine ⟨ℓ, ?_⟩
  have hEq : (fun n : ℕ => liftDirectionalAverage v n M) =
      fun n => birkhoffAverage ℝ (liftShift v) (liftDirectionObservable v) (n + 1) M := by
    funext n
    exact liftDirectionalAverage_eq_birkhoffAverage v n M
  rw [hEq]
  exact hℓ.comp (tendsto_add_atTop_nat 1)

/-- The directional limsup is a measurable function of the matching. -/
theorem liftDirectionalLimsup_measurable (v : HexCoord) :
    Measurable (liftDirectionalLimsup v) := by
  exact Measurable.limsup fun n => liftDirectionalAverage_measurable v n

/-- Joint ergodicity makes every measurable shift-invariant directional limsup constant almost
surely. -/
theorem liftDirectionalLimsup_ae_constant (L : StationaryErgodicLozengeLaw)
    (v : HexCoord) :
    ∃ c : ℝ, liftDirectionalLimsup v =ᵐ[L.measure] fun _ => c := by
  classical
  let g : Dimers.PlaneHoneycombMatching → ℝ := liftDirectionalLimsup v
  have hg : Measurable g := liftDirectionalLimsup_measurable v
  have hinv (k : HexCoord) : g ∘ liftShift k = g := by
    funext M
    exact liftDirectionalLimsup_shift L v k M
  have hsep : ∀ U : Set ℝ, MeasurableSet U →
      (∀ᵐ M ∂L.measure, g M ∈ U) ∨ (∀ᵐ M ∂L.measure, g M ∉ U) := by
    intro U hU
    let A := g ⁻¹' U
    have hA : MeasurableSet A := hg hU
    have hAi : ∀ k : HexCoord, (liftShift k) ⁻¹' A = A := by
      intro k
      ext M
      change g (liftShift k M) ∈ U ↔ g M ∈ U
      have h : g (liftShift k M) = g M := by
        simpa only [Function.comp_apply] using congrFun (hinv k) M
      exact Iff.of_eq (congrArg (fun x : ℝ => x ∈ U) h)
    rcases L.ergodic A hA hAi with hzero | hconull
    · change L.measure {M | g M ∈ U} = 0 at hzero
      right
      rw [ae_iff]
      simpa using hzero
    · change L.measure {M | g M ∉ U} = 0 at hconull
      left
      rw [ae_iff]
      simpa using hconull
  have hconst := exists_eventuallyEq_const_of_forall_separating
    (l := ae L.measure) MeasurableSet hsep
  rcases hconst with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  filter_upwards [hc] with M hM
  simpa [g] using hM

/-- The mean of each shifted ray average is the mean slope in that direction. -/
theorem liftDirectionalAverage_integral (L : StationaryErgodicLozengeLaw)
    (v : HexCoord) (n : ℕ) :
    (∫ M, liftDirectionalAverage v n M ∂L.measure) =
      (v.1 : ℝ) * (meanLiftSlope L).1 + (v.2 : ℝ) * (meanLiftSlope L).2 := by
  let k : HexCoord := (n + 1) • v
  let r : ℝ := (n + 1 : ℕ)
  have hpoint : diagonalPointOfHexCoord k = (r * (v.1 : ℝ), r * (v.2 : ℝ)) := by
    dsimp [k, r, diagonalPointOfHexCoord]
    ext <;> simp [nsmul_eq_mul] <;> push_cast <;> ring
  have hzero : meanDiagonalLift L (0, 0) = 0 := by
    unfold meanDiagonalLift
    have hfun : (fun M : Dimers.PlaneHoneycombMatching =>
        diagonalLiftHeight M (0, 0)) = fun _ => (0 : ℝ) := by
      funext M
      exact canonicalLift_origin M
    rw [hfun, integral_zero]
  have hmean := (positive_density_proper_lift_mean_slope L).2.2.2.1 (0, 0) k
  have hmean' : meanDiagonalLift L (diagonalPointOfHexCoord k) =
      meanDiagonalLift L (0, 0) + (k.1 : ℝ) * (meanLiftSlope L).1 +
        (k.2 : ℝ) * (meanLiftSlope L).2 := by
    have hp0 : ((0, 0) : DiagonalPoint) + diagonalPointOfHexCoord k =
        diagonalPointOfHexCoord k := zero_add _
    rw [hp0] at hmean
    exact hmean
  have hfun : (fun M : Dimers.PlaneHoneycombMatching => liftDirectionalAverage v n M) =
      fun M => r⁻¹ * diagonalLiftHeight M (diagonalPointOfHexCoord k) := by
    funext M
    simp [liftDirectionalAverage, liftRayValue, k, r, div_eq_mul_inv, mul_comm]
  calc
    (∫ M, liftDirectionalAverage v n M ∂L.measure) =
        r⁻¹ * meanDiagonalLift L (diagonalPointOfHexCoord k) := by
      rw [hfun, integral_const_mul]
      rfl
    _ = (v.1 : ℝ) * (meanLiftSlope L).1 + (v.2 : ℝ) * (meanLiftSlope L).2 := by
      rw [hmean', hzero]
      have hk1 : (k.1 : ℝ) = (r * (v.1 : ℝ)) := by
        simpa [diagonalPointOfHexCoord] using congrArg Prod.fst hpoint
      have hk2 : (k.2 : ℝ) = (r * (v.2 : ℝ)) := by
        simpa [diagonalPointOfHexCoord] using congrArg Prod.snd hpoint
      rw [hk1, hk2]
      have hr : r ≠ 0 := by dsimp [r]; positivity
      field_simp
      ring

/-- The ray averages converge almost surely to their mean slope. This combines directional
Birkhoff convergence, pointwise shift invariance of the limsup, ergodicity, and dominated
convergence. -/
theorem liftDirectionalAverage_ae_tendsto_slope (L : StationaryErgodicLozengeLaw)
    (hB : BoundedBirkhoffInput) (v : HexCoord) :
    ∀ᵐ M ∂L.measure,
      Tendsto (fun n : ℕ => liftDirectionalAverage v n M) atTop
        (nhds ((v.1 : ℝ) * (meanLiftSlope L).1 + (v.2 : ℝ) * (meanLiftSlope L).2)) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let C := 15 * periodDistance true (0, 0)
    ((0, 0) + diagonalPointOfHexCoord v)
  have hC : 0 ≤ C := by dsimp [C, periodDistance]; positivity
  have hbound : ∀ M : Dimers.PlaneHoneycombMatching,
      |liftDirectionObservable v M| ≤ C := by
    intro M
    rw [liftDirectionObservable_eq_increment]
    simpa [C, periodDistance, triangularDistanceSq] using
      (positive_density_proper_lift_mean_slope L).1 M (0, 0) v
  obtain ⟨c, hconst⟩ := liftDirectionalLimsup_ae_constant L v
  have hconvC : ∀ᵐ M ∂L.measure,
      Tendsto (fun n : ℕ => liftDirectionalAverage v n M) atTop (nhds c) := by
    filter_upwards [hconst, liftDirection_ae_convergent L hB v] with M hconstM hconv
    rcases hconv with ⟨ℓ, hℓ⟩
    have hlim : liftDirectionalLimsup v M = ℓ := hℓ.limsup_eq
    have hcl : ℓ = c := hlim.symm.trans hconstM
    simpa [hcl] using hℓ
  have hDCT := tendsto_integral_of_dominated_convergence
    (fun _ : Dimers.PlaneHoneycombMatching => C)
    (fun n => (liftDirectionalAverage_measurable v n).aestronglyMeasurable)
    (integrable_const C)
    (by
      intro n
      filter_upwards [] with M
      rw [Real.norm_eq_abs]
      exact liftDirectionalAverage_bound v C hC hbound n M)
    hconvC
  have hconstant_integral : (∫ _ : Dimers.PlaneHoneycombMatching, c ∂L.measure) = c := by
    simp
  have hconstSeq : Tendsto
      (fun n => ∫ M, liftDirectionalAverage v n M ∂L.measure) atTop (nhds c) := by
    simpa [hconstant_integral] using hDCT
  have hmeanSeq : (fun n => ∫ M, liftDirectionalAverage v n M ∂L.measure) =
      fun _ => (v.1 : ℝ) * (meanLiftSlope L).1 + (v.2 : ℝ) * (meanLiftSlope L).2 := by
    funext n
    exact liftDirectionalAverage_integral L v n
  have hc : c = (v.1 : ℝ) * (meanLiftSlope L).1 +
      (v.2 : ℝ) * (meanLiftSlope L).2 := by
    have h1 := hconstSeq
    rw [hmeanSeq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  filter_upwards [hconvC] with M hM
  simpa [hc] using hM

/-- All integer-ray averages converge simultaneously outside one null set. -/
theorem liftDirectionalAverage_all_ae_tendsto_slope
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure, ∀ v : HexCoord,
      Tendsto (fun n : ℕ => liftDirectionalAverage v n M) atTop
        (nhds ((v.1 : ℝ) * (meanLiftSlope L).1 +
          (v.2 : ℝ) * (meanLiftSlope L).2)) := by
  rw [ae_all_iff]
  exact fun v => liftDirectionalAverage_ae_tendsto_slope L hB v

private theorem eventually_forall_finset {ι : Type*} (D : Finset ι)
    (p : ι → ℕ → Prop)
    (hp : ∀ v ∈ D, ∀ᶠ n : ℕ in atTop, p v n) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ D, p v n := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      filter_upwards [] with n v hv
      simp at hv
  | @insert a D ha ih =>
      have haEv := hp a (Finset.mem_insert_self a D)
      have hD : ∀ v ∈ D, ∀ᶠ n : ℕ in atTop, p v n := by
        intro v hv
        exact hp v (Finset.mem_insert_of_mem hv)
      have hDEv := ih hD
      filter_upwards [haEv, hDEv] with n haBound hDBound v hv
      rcases Finset.mem_insert.mp hv with h | h
      · simpa [h] using haBound
      · exact hDBound v h

/-- A Lipschitz height with sublinear remainders along every integer ray is uniformly sublinear.
The proof uses a finite grid of integer directions and rounds each point to a multiple of one grid
direction. -/
private theorem uniformSublinearity_of_integer_ray_limits
    (f : DiagonalPoint → ℝ) (m₁ m₂ : ℝ)
    (hLip : ∀ t s, |f t - f s| ≤ 15 * periodDistance true t s)
    (hdir : ∀ v : HexCoord,
      Tendsto (fun n : ℕ =>
        (f (diagonalPointOfHexCoord ((n + 1) • v)) -
          m₁ * ((n + 1 : ℕ) : ℝ) * (v.1 : ℝ) -
          m₂ * ((n + 1 : ℕ) : ℝ) * (v.2 : ℝ)) /
            ((n + 1 : ℕ) : ℝ)) atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ t, diagonalRadius t ≤ R →
        |f t - m₁ * t.1 - m₂ * t.2| ≤ ε * R := by
  intro ε hε
  let A := 30 + |m₁| + |m₂|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((A + 1) / ε)
  have hNpos : 0 < N := by
    have hRatioPos : 0 < (A + 1) / ε := div_pos (by linarith [hA]) hε
    have hNcast : (0 : ℝ) < (N : ℝ) :=
      lt_trans hRatioPos hN
    exact_mod_cast hNcast
  let Nℝ : ℝ := N
  let B : ℤ := (3 : ℤ) * (N : ℤ)
  let D : Finset HexCoord := (Finset.Icc (-B) B).product (Finset.Icc (-B) B)
  let δ : ℝ := min 1 (ε / 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 1 := by dsimp [δ]; exact min_le_left _ _
  have hdirBound : ∀ v ∈ D, ∀ᶠ j : ℕ in atTop,
      |f (diagonalPointOfHexCoord ((j + 1) • v)) -
          m₁ * ((j + 1 : ℕ) : ℝ) * (v.1 : ℝ) -
          m₂ * ((j + 1 : ℕ) : ℝ) * (v.2 : ℝ)| ≤ δ * ((j + 1 : ℕ) : ℝ) := by
    intro v hv
    have hlim := hdir v
    filter_upwards [hlim.eventually
      (Ioo_mem_nhds (by linarith : -δ < (0 : ℝ)) hδ)] with j hj
    have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have habs : |(f (diagonalPointOfHexCoord ((j + 1) • v)) -
        m₁ * ((j + 1 : ℕ) : ℝ) * (v.1 : ℝ) -
        m₂ * ((j + 1 : ℕ) : ℝ) * (v.2 : ℝ)) /
          ((j + 1 : ℕ) : ℝ)| < δ := by
      apply abs_lt.mpr
      exact hj
    rw [abs_div, abs_of_pos hjpos] at habs
    rw [div_lt_iff₀ hjpos] at habs
    exact le_of_lt habs
  have hdirEventually := eventually_forall_finset D _ hdirBound
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hdirEventually
  let R₀ : ℝ := 2 * Nℝ * (J + 3)
  refine ⟨max 1 R₀, le_max_left _ _, ?_⟩
  intro R hR t ht
  have hR0 : R₀ ≤ R := le_trans (le_max_right _ _) hR
  have hNreal : 0 < Nℝ := by dsimp [Nℝ]; exact_mod_cast hNpos
  have hratioLower : (J + 2 : ℝ) ≤ R / Nℝ := by
    dsimp [R₀, Nℝ] at hR0
    dsimp [R₀, Nℝ]
    have hJnonneg : (0 : ℝ) ≤ J := by positivity
    have hNcast : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    apply (le_div_iff₀ hNcast).2
    nlinarith
  let n : ℕ := Nat.floor (R / Nℝ)
  let nℝ : ℝ := n
  have hnNat : J + 2 ≤ n := by
    dsimp [n]
    have hratioNat : ((J + 2 : ℕ) : ℝ) ≤ R / Nℝ := by
      push_cast
      exact hratioLower
    exact Nat.le_floor hratioNat
  have hnFloor : (nℝ : ℝ) ≤ R / Nℝ := by
    dsimp [nℝ, n]
    have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR0
    exact Nat.floor_le (div_nonneg hRpos.le hNreal.le)
  have hnSucc : R / Nℝ < nℝ + 1 := by
    dsimp [nℝ, n]
    exact Nat.lt_floor_add_one _
  have hnLower : R / (2 * Nℝ) ≤ nℝ := by
    have hlarge : 2 ≤ R / Nℝ := by linarith [hratioLower]
    have hfloorLower : R / Nℝ - 1 < nℝ := by linarith [hnSucc]
    have hhalf : (R / Nℝ) / 2 ≤ R / Nℝ - 1 := by linarith
    have hEq : R / (2 * Nℝ) = (R / Nℝ) / 2 := by
      field_simp [ne_of_gt hNreal]
    rw [hEq]
    linarith
  have hnPos : 0 < nℝ := by
    have : 0 < R / (2 * Nℝ) := by
      have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hR0
      positivity
    linarith
  have hRdiv : R / nℝ ≤ 2 * Nℝ := by
    apply (div_le_iff₀ hnPos).2
    have hprod : R ≤ (R / (2 * Nℝ)) * (2 * Nℝ) := by
      rw [div_mul_cancel₀ _ (by positivity)]
    calc
      R ≤ (R / (2 * Nℝ)) * (2 * Nℝ) := hprod
      _ ≤ nℝ * (2 * Nℝ) := mul_le_mul_of_nonneg_right hnLower (by positivity)
      _ = (2 * Nℝ) * nℝ := by ring
  have hRscale : nℝ * Nℝ ≤ R := by
    have := hnFloor
    apply (le_div_iff₀ hNreal).mp at this
    linarith
  let v : HexCoord := (Int.floor (t.1 / nℝ), Int.floor (t.2 / nℝ))
  let q : HexCoord := n • v
  have ht1 : |t.1| ≤ R := by
    exact (le_max_left |t.1| |t.2|).trans ht
  have ht2 : |t.2| ≤ R := by
    exact (le_max_right |t.1| |t.2|).trans ht
  have hv1 : |t.1 / nℝ| ≤ 2 * Nℝ := by
    calc
      |t.1 / nℝ| = |t.1| / nℝ := by rw [abs_div, abs_of_pos hnPos]
      _ ≤ R / nℝ := div_le_div_of_nonneg_right ht1 hnPos.le
      _ ≤ 2 * Nℝ := hRdiv
  have hv2 : |t.2 / nℝ| ≤ 2 * Nℝ := by
    calc
      |t.2 / nℝ| = |t.2| / nℝ := by rw [abs_div, abs_of_pos hnPos]
      _ ≤ R / nℝ := div_le_div_of_nonneg_right ht2 hnPos.le
      _ ≤ 2 * Nℝ := hRdiv
  have hfloor1lo : -B ≤ v.1 := by
    have hxlo : ((-B : ℤ) : ℝ) ≤ t.1 / nℝ := by
      have h := (abs_le.mp hv1).1
      dsimp [B, Nℝ] at *
      push_cast at *
      nlinarith
    change -B ≤ Int.floor (t.1 / nℝ)
    exact Int.le_floor.mpr hxlo
  have hfloor1hi : v.1 ≤ B := by
    have hfloor := Int.floor_le (t.1 / nℝ)
    have h := (abs_le.mp hv1).2
    dsimp [v, B]
    have hcast : ((Int.floor (t.1 / nℝ) : ℤ) : ℝ) ≤
        (((3 : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
      calc
        _ ≤ t.1 / nℝ := hfloor
        _ ≤ 2 * Nℝ := h
        _ ≤ 3 * Nℝ := by nlinarith [hNreal]
        _ = (((3 : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
          dsimp [Nℝ]
          push_cast
          ring
    exact Int.cast_le.mp hcast
  have hfloor2lo : -B ≤ v.2 := by
    have hxlo : ((-B : ℤ) : ℝ) ≤ t.2 / nℝ := by
      have h := (abs_le.mp hv2).1
      dsimp [B, Nℝ] at *
      push_cast at *
      nlinarith
    change -B ≤ Int.floor (t.2 / nℝ)
    exact Int.le_floor.mpr hxlo
  have hfloor2hi : v.2 ≤ B := by
    have hfloor := Int.floor_le (t.2 / nℝ)
    have h := (abs_le.mp hv2).2
    dsimp [v, B]
    have hcast : ((Int.floor (t.2 / nℝ) : ℤ) : ℝ) ≤
        (((3 : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
      calc
        _ ≤ t.2 / nℝ := hfloor
        _ ≤ 2 * Nℝ := h
        _ ≤ 3 * Nℝ := by nlinarith [hNreal]
        _ = (((3 : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
          dsimp [Nℝ]
          push_cast
          ring
    exact Int.cast_le.mp hcast
  have hvD : v ∈ D := by
    simp [D, Finset.mem_product, Finset.mem_Icc, hfloor1lo, hfloor1hi,
      hfloor2lo, hfloor2hi]
  have hq1 : (q.1 : ℝ) = nℝ * (v.1 : ℝ) := by
    dsimp [q, nℝ]
    simp [nsmul_eq_mul]
  have hq2 : (q.2 : ℝ) = nℝ * (v.2 : ℝ) := by
    dsimp [q, nℝ]
    simp [nsmul_eq_mul]
  have hq1lo : (q.1 : ℝ) ≤ t.1 := by
    rw [hq1]
    change nℝ * (Int.floor (t.1 / nℝ) : ℝ) ≤ t.1
    calc
      _ ≤ nℝ * (t.1 / nℝ) := mul_le_mul_of_nonneg_left (Int.floor_le _) hnPos.le
      _ = t.1 := by field_simp [ne_of_gt hnPos]
  have hq1hi : t.1 < (q.1 : ℝ) + nℝ := by
    have hf : t.1 / nℝ < (v.1 : ℝ) + 1 := by
      dsimp [v]
      exact Int.lt_floor_add_one _
    have hm := (div_lt_iff₀ hnPos).mp hf
    rw [hq1]
    calc
      t.1 < ((v.1 : ℝ) + 1) * nℝ := hm
      _ = nℝ * (v.1 : ℝ) + nℝ := by ring
  have hq2lo : (q.2 : ℝ) ≤ t.2 := by
    rw [hq2]
    change nℝ * (Int.floor (t.2 / nℝ) : ℝ) ≤ t.2
    calc
      _ ≤ nℝ * (t.2 / nℝ) := mul_le_mul_of_nonneg_left (Int.floor_le _) hnPos.le
      _ = t.2 := by field_simp [ne_of_gt hnPos]
  have hq2hi : t.2 < (q.2 : ℝ) + nℝ := by
    have hf : t.2 / nℝ < (v.2 : ℝ) + 1 := by
      dsimp [v]
      exact Int.lt_floor_add_one _
    have hm := (div_lt_iff₀ hnPos).mp hf
    rw [hq2]
    calc
      t.2 < ((v.2 : ℝ) + 1) * nℝ := hm
      _ = nℝ * (v.2 : ℝ) + nℝ := by ring
  have hres1 : |t.1 - (q.1 : ℝ)| ≤ nℝ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hq1lo)]
    linarith
  have hres2 : |t.2 - (q.2 : ℝ)| ≤ nℝ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hq2lo)]
    linarith
  have hdist : periodDistance true t (diagonalPointOfHexCoord q) ≤ 2 * nℝ := by
    have hcomp := (periodDistance_comparison true t (diagonalPointOfHexCoord q)).2
    have hcoord : coordinateLength (t - diagonalPointOfHexCoord q) ≤ 2 * nℝ := by
      dsimp [coordinateLength, diagonalPointOfHexCoord]
      calc
        |t.1 - (q.1 : ℝ)| + |t.2 - (q.2 : ℝ)| ≤ nℝ + nℝ := add_le_add hres1 hres2
        _ = 2 * nℝ := by ring
    exact hcomp.trans hcoord
  let j : ℕ := n - 1
  have hj : J ≤ j := by
    dsimp [j]
    omega
  have hray := hJ j hj v hvD
  have hqEq : (j + 1) • v = q := by
    have hjn : j + 1 = n := by dsimp [j]; omega
    simp [q, hjn]
  have hqRem :
      |f (diagonalPointOfHexCoord q) -
        m₁ * ((n : ℕ) : ℝ) * (v.1 : ℝ) -
        m₂ * ((n : ℕ) : ℝ) * (v.2 : ℝ)| ≤ δ * nℝ := by
    have hjn : j + 1 = n := by dsimp [j]; omega
    rw [hjn] at hray
    simpa [q, nℝ] using hray
  have hqremTerm : |f (diagonalPointOfHexCoord q) - m₁ * (q.1 : ℝ) -
      m₂ * (q.2 : ℝ)| ≤ δ * nℝ := by
    simpa [hq1, hq2, nℝ, mul_assoc] using hqRem
  have hfdiff : |f t - f (diagonalPointOfHexCoord q)| ≤ 30 * nℝ := by
    calc
      |f t - f (diagonalPointOfHexCoord q)| ≤
          15 * periodDistance true t (diagonalPointOfHexCoord q) := hLip t _
      _ ≤ 15 * (2 * nℝ) := mul_le_mul_of_nonneg_left hdist (by norm_num)
      _ = 30 * nℝ := by ring
  have hlinear : |m₁ * (t.1 - (q.1 : ℝ)) + m₂ * (t.2 - (q.2 : ℝ))| ≤
      (|m₁| + |m₂|) * nℝ := by
    calc
      _ ≤ |m₁ * (t.1 - (q.1 : ℝ))| + |m₂ * (t.2 - (q.2 : ℝ))| := abs_add_le _ _
      _ = |m₁| * |t.1 - (q.1 : ℝ)| + |m₂| * |t.2 - (q.2 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ |m₁| * nℝ + |m₂| * nℝ := by
        gcongr <;> assumption
      _ = _ := by ring
  have hdecomp : f t - m₁ * t.1 - m₂ * t.2 =
      (f t - f (diagonalPointOfHexCoord q)) +
        (f (diagonalPointOfHexCoord q) - m₁ * (q.1 : ℝ) - m₂ * (q.2 : ℝ)) -
        (m₁ * (t.1 - (q.1 : ℝ)) + m₂ * (t.2 - (q.2 : ℝ))) := by
    dsimp [diagonalPointOfHexCoord]
    ring
  have htotal : |f t - m₁ * t.1 - m₂ * t.2| ≤ (A + δ) * nℝ := by
    calc
      _ = |(f t - f (diagonalPointOfHexCoord q)) +
          (f (diagonalPointOfHexCoord q) - m₁ * (q.1 : ℝ) - m₂ * (q.2 : ℝ)) -
          (m₁ * (t.1 - (q.1 : ℝ)) + m₂ * (t.2 - (q.2 : ℝ)))| := by rw [hdecomp]
      _ ≤ |f t - f (diagonalPointOfHexCoord q)| +
          |f (diagonalPointOfHexCoord q) - m₁ * (q.1 : ℝ) - m₂ * (q.2 : ℝ)| +
          |m₁ * (t.1 - (q.1 : ℝ)) + m₂ * (t.2 - (q.2 : ℝ))| := by
        calc
          _ ≤ |(f t - f (diagonalPointOfHexCoord q)) +
              (f (diagonalPointOfHexCoord q) - m₁ * (q.1 : ℝ) - m₂ * (q.2 : ℝ))| +
              |m₁ * (t.1 - (q.1 : ℝ)) + m₂ * (t.2 - (q.2 : ℝ))| := abs_sub _ _
          _ ≤ _ := by
            calc
              _ ≤ (|f t - f (diagonalPointOfHexCoord q)| +
                |f (diagonalPointOfHexCoord q) - m₁ * (q.1 : ℝ) - m₂ * (q.2 : ℝ)|) +
                |m₁ * (t.1 - (q.1 : ℝ)) + m₂ * (t.2 - (q.2 : ℝ))| :=
                  add_le_add (abs_add_le _ _) le_rfl
              _ = _ := by ring
      _ ≤ 30 * nℝ + δ * nℝ + (|m₁| + |m₂|) * nℝ := by linarith [hfdiff, hqremTerm, hlinear]
      _ = (A + δ) * nℝ := by dsimp [A]; ring
  have hcoeff : A + δ ≤ ε * Nℝ := by
    have hN' : A + 1 < ε * Nℝ := by
      have hn : (A + 1) / ε < Nℝ := by simpa [Nℝ] using hN
      have hh := (div_lt_iff₀ hε).mp hn
      simpa [mul_comm] using hh
    calc
      A + δ = δ + A := by ring
      _ ≤ 1 + A := by nlinarith [hδle]
      _ = A + 1 := by ring
      _ ≤ ε * Nℝ := hN'.le
  have htotal' : |f t - m₁ * t.1 - m₂ * t.2| ≤ ε * R := by
    calc
      _ ≤ (A + δ) * nℝ := htotal
      _ ≤ (ε * Nℝ) * nℝ := mul_le_mul_of_nonneg_right hcoeff hnPos.le
      _ = ε * (nℝ * Nℝ) := by ring
      _ ≤ ε * R := mul_le_mul_of_nonneg_left hRscale hε.le
  exact htotal'

/-- Almost-sure uniform sublinearity of the canonical lift. This is a route to
`lem:positive-density-proper-lift#sublinear-growth`, conditional on the bounded
one-dimensional Birkhoff input.
The conclusion is the source's pathwise max-norm formulation, with the mean slope identified by
`positive_density_proper_lift_mean_slope`. -/
theorem positive_density_proper_lift_sublinear_growth
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) := by
  have hmean := (positive_density_proper_lift_mean_slope L).2.2.2.2.2
  have hmean1 : (meanLiftSlope L).1 = -lozengeOrientationDensity L 0 :=
    congrArg Prod.fst hmean
  have hmean2 : (meanLiftSlope L).2 = -lozengeOrientationDensity L 1 :=
    congrArg Prod.snd hmean
  filter_upwards [liftDirectionalAverage_all_ae_tendsto_slope L hB] with M hM
  have hdir : ∀ v : HexCoord,
      Tendsto (fun n : ℕ =>
        (diagonalLiftHeight M (diagonalPointOfHexCoord ((n + 1) • v)) -
          (meanLiftSlope L).1 * ((n + 1 : ℕ) : ℝ) * (v.1 : ℝ) -
          (meanLiftSlope L).2 * ((n + 1 : ℕ) : ℝ) * (v.2 : ℝ)) /
            ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    intro v
    have havg := hM v
    let s := (v.1 : ℝ) * (meanLiftSlope L).1 +
      (v.2 : ℝ) * (meanLiftSlope L).2
    have hzero : Tendsto (fun n : ℕ => liftDirectionalAverage v n M - s)
        atTop (nhds 0) := by
      simpa [s] using havg.sub_const s
    have hseq : (fun n : ℕ =>
        (diagonalLiftHeight M (diagonalPointOfHexCoord ((n + 1) • v)) -
          (meanLiftSlope L).1 * ((n + 1 : ℕ) : ℝ) * (v.1 : ℝ) -
          (meanLiftSlope L).2 * ((n + 1 : ℕ) : ℝ) * (v.2 : ℝ)) /
            ((n + 1 : ℕ) : ℝ)) =
        fun n => liftDirectionalAverage v n M - s := by
      funext n
      have hp : diagonalPointOfHexCoord ((n + 1) • v) =
          (((n + 1 : ℕ) : ℝ) * (v.1 : ℝ),
            ((n + 1 : ℕ) : ℝ) * (v.2 : ℝ)) := by
        dsimp [diagonalPointOfHexCoord]
        ext <;> simp [nsmul_eq_mul] <;> push_cast <;> ring
      simp only [liftDirectionalAverage, liftRayValue]
      rw [hp]
      field_simp
      dsimp [s]
      push_cast
      ring
    rw [hseq]
    exact hzero
  have hsub := uniformSublinearity_of_integer_ray_limits
    (diagonalLiftHeight M) (meanLiftSlope L).1 (meanLiftSlope L).2
    (canonicalLift_lipschitz M) hdir
  intro ε hε
  obtain ⟨R₀, hR₀, hbound⟩ := hsub ε hε
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR t ht
  have h := hbound R hR t ht
  have hrewrite : diagonalLiftRemainder (diagonalLiftHeight M)
      (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) t =
      diagonalLiftHeight M t - (meanLiftSlope L).1 * t.1 -
        (meanLiftSlope L).2 * t.2 := by
    simp [diagonalLiftRemainder, hmean1, hmean2]
  rw [hrewrite]
  exact h

/-! **Statement — `lem:positive-density-proper-lift#sublinear-growth`.**

The declaration above is `positive_density_proper_lift_sublinear_growth`.

Lean statement (verbatim):

```lean
theorem positive_density_proper_lift_sublinear_growth
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1)
```

- Source hypothesis, stationary ergodic law with positive orientation densities: `L`.
- Source hypothesis, canonical lift geometry: `diagonalLiftHeight` and its proved Lipschitz bound
  `canonicalLift_lipschitz`.
- The bounded Birkhoff input: `hB : BoundedBirkhoffInput` is the sole conditional premise.
- Source quantifier “almost surely”: `∀ᵐ M ∂L.measure`.
- The source proof's simultaneous rational-rectangle step is replaced internally by the all-integer-direction limit `liftDirectionalAverage_all_ae_tendsto_slope`; the node conclusion is the final uniform sublinearity.
- Source conclusion, uniform sublinear deviation with mean slope
  `m = (-ρ₁,-ρ₂)`: `LiftHasSublinearRemainder ... (density L 0) (density L 1)`.

Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/

/-- The a.s. proper-fiber and physical-plane conclusions of
`lem:positive-density-proper-lift#fibers-height`, with densities supplied by the stationary law.
Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/
theorem positive_density_proper_lift_fibers_height
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      (∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
      (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
        fiber i (matchingSurface M) c z = decide (z < h)) ∧
      IsGraphConfiguration (matchingSurface M) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
        |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
          K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
          max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
            |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
              (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let ρ : Fin 3 → ℝ := lozengeOrientationDensity L
  have hρpos : ∀ i, 0 < ρ i := fun i => L.density_positive i
  have hpart := sum_measureReal_preimage_singleton (μ := L.measure)
    (Finset.univ : Finset (Fin 3))
    (fun i _ => orientation_event_measurable (blackVertex (0, 0)) i)
  have hρsum : ∑ i : Fin 3, ρ i = 1 := by
    simpa [ρ, lozengeOrientationDensity, Set.preimage] using hpart
  have hsub := positive_density_proper_lift_sublinear_growth L hB
  filter_upwards [hsub] with M hsubM
  exact positive_density_proper_lift_fibers_height_all_of_sublinear
    M ρ hρpos hρsum hsubM

/-! **Statement — `lem:positive-density-proper-lift#fibers-height`.**

The declaration above is `positive_density_proper_lift_fibers_height`.

Lean statement (verbatim):

```lean
theorem positive_density_proper_lift_fibers_height
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      (∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
      (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
        fiber i (matchingSurface M) c z = decide (z < h)) ∧
      IsGraphConfiguration (matchingSurface M) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
        |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
          K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
          max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
            |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
              (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)
```

- Source hypothesis, stationary ergodic law and its positive orientation densities: `L`.
- The bounded Birkhoff input, needed for the sublinear-growth dependency: `hB`.
- Source quantifier “almost surely”: `∀ᵐ M ∂L.measure`.
- Source quantifiers over all coordinate directions and fibers: `∀ i` and `∀ i c`.
- Source conclusion, occupied and vacant ends plus a single transition: the first two conjuncts.
- Source conclusion, finite vertical height with linear growth: `IsGraphConfiguration` and the `∃ K` clause.
- Source conclusion, the reference-plane estimate uniformly on balls: the final `∀ ε, ∃ R₀, ∀ R, ∀ z` clause.
- The third density and `∑ i, ρ i = 1` are obtained from the matching-valued partition into its three orientations; they are not added assumptions.

Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/

/-- Almost-sure finite-patch determination after marking one horizontal face. Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/
theorem positive_density_proper_lift_finite_patch
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      ∃ hgraphM : IsGraphConfiguration (matchingSurface M),
        ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
          M.val (blackVertex root) = 2 →
            ∃ W : Finset HexCoord,
              root ∈ W ∧
              (∀ z ∈ F,
                Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
              (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
              (∀ N : Dimers.PlaneHoneycombMatching,
                liftedDiagonalPatchAgreement M N W →
                  ∀ z ∈ F,
                    TiltedIsing.columnHeight (matchingSurface N) z =
                      TiltedIsing.columnHeight (matchingSurface M) z) := by
  filter_upwards [positive_density_proper_lift_fibers_height L hB] with M hfib
  refine ⟨hfib.2.2.1, ?_⟩
  intro F root hroot
  exact positive_density_proper_lift_finite_patch_of_fiber_conclusions M
    hfib.2.2.1 F root hroot

/-! **Statement — `lem:positive-density-proper-lift#finite-patch`.**

The declaration above is `positive_density_proper_lift_finite_patch`.

Lean statement (verbatim):

```lean
theorem positive_density_proper_lift_finite_patch
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      ∃ hgraphM : IsGraphConfiguration (matchingSurface M),
        ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
          M.val (blackVertex root) = 2 →
            ∃ W : Finset HexCoord,
              root ∈ W ∧
              (∀ z ∈ F,
                Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
              (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
              (∀ N : Dimers.PlaneHoneycombMatching,
                liftedDiagonalPatchAgreement M N W →
                  ∀ z ∈ F,
                    TiltedIsing.columnHeight (matchingSurface N) z =
                      TiltedIsing.columnHeight (matchingSurface M) z)
```

- Printed source hypothesis, stationary ergodic law with positive orientation densities: `L`; its sampled matching and canonical lifted surface are `M` and `matchingSurface M` under `∀ᵐ M`.
- The bounded Birkhoff input is the conditional proof input `hB`, not an additional source premise.
- Source quantifier “after marking one horizontal face”: `root` with `hroot`.
- Source quantifier, any fixed finite set of physical base squares (Lemma 6.5 [`lem:positive-density-proper-lift`]): `F`.
- The finite, configuration-dependent patch: the witness `W : Finset HexCoord`, with the root and every selected horizontal-face anchor in `W`.
- The patch paths: `DiagonalPatchConnectedWithin W root anchor`, which carries an actual finite path whose vertices lie in `W`.
- Agreement of the lifted patch: `liftedDiagonalPatchAgreement M N W`, quantified only over anchors in the finite support `W`.
- Source conclusion, heights over every square in `F` agree: the final `∀ z ∈ F` clause.
- `hgraphM` comes from the fibers-height conclusion for `M`. The comparison `N` is any plane matching, hence its surface is monotone; its common horizontal face fixes the unique transition in the selected column.

Source: the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. -/

/-- The positive-density proper-lift conclusion assembled from its almost-sure sublinear,
fiber, and finite-patch steps. The finite-patch clause allows any comparison plane matching.
Source: Lemma 6.5 [`lem:positive-density-proper-lift`]. -/
theorem positive_density_proper_lift
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) ∧
      ((∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
        (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
          fiber i (matchingSurface M) c z = decide (z < h)) ∧
        IsGraphConfiguration (matchingSurface M) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
          |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
            K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
          ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
            max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
              |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
                (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)) ∧
      (∃ hgraphM : IsGraphConfiguration (matchingSurface M),
        ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
          M.val (blackVertex root) = 2 →
            ∃ W : Finset HexCoord,
              root ∈ W ∧
              (∀ z ∈ F,
                Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
              (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
              (∀ N : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching,
                liftedDiagonalPatchAgreement M N W →
                  ∀ z ∈ F,
                    TiltedIsing.columnHeight (matchingSurface N) z =
                      TiltedIsing.columnHeight (matchingSurface M) z)) := by
  filter_upwards [positive_density_proper_lift_sublinear_growth L hB,
    positive_density_proper_lift_fibers_height L hB,
    positive_density_proper_lift_finite_patch L hB] with M hsub hfib hpatch
  exact ⟨hsub, hfib, hpatch⟩

/-! **Statement — `lem:positive-density-proper-lift`.**

The declaration above is `positive_density_proper_lift`.

Lean statement (verbatim):

```lean
theorem positive_density_proper_lift
    (L : StationaryErgodicLozengeLaw) (hB : BoundedBirkhoffInput) :
    ∀ᵐ M ∂L.measure,
      LiftHasSublinearRemainder (diagonalLiftHeight M)
        (lozengeOrientationDensity L 0) (lozengeOrientationDensity L 1) ∧
      ((∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
        (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
          fiber i (matchingSurface M) c z = decide (z < h)) ∧
        IsGraphConfiguration (matchingSurface M) ∧
        (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
          |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
            K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
          ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
            max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
              |physicalReferencePlaneDeviation (lozengeOrientationDensity L)
                (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R)) ∧
      (∃ hgraphM : IsGraphConfiguration (matchingSurface M),
        ∀ F : Finset (ℤ × ℤ), ∀ root : HexCoord,
          M.val (blackVertex root) = 2 →
            ∃ W : Finset HexCoord,
              root ∈ W ∧
              (∀ z ∈ F,
                Classical.choose (horizontalFace_diagonalAnchor M hgraphM z) ∈ W) ∧
              (∀ z ∈ F, DiagonalPatchConnectedWithin W root
                (Classical.choose (horizontalFace_diagonalAnchor M hgraphM z))) ∧
              (∀ N : TiltedIsing.Impl.Lozenge.PlaneHoneycombMatching,
                liftedDiagonalPatchAgreement M N W →
                  ∀ z ∈ F,
                    TiltedIsing.columnHeight (matchingSurface N) z =
                      TiltedIsing.columnHeight (matchingSurface M) z))
```

- Source hypothesis, stationary ergodic law with positive densities: `L`.
- Bounded Birkhoff input for the proof of sublinear growth: `hB`.
- Source quantifier “almost surely”: `∀ᵐ M ∂L.measure`.
- Source normalization “after fixing one lifted vertex”: `diagonalLiftHeight M (0, 0) = 0`, proved as `canonicalLift_origin`.
- Source lift asymptotic to the plane normal to the density vector: the first conjunct,
  `LiftHasSublinearRemainder`.
- Source proper fibers, finite vertical height, and `eq:physical-reference-plane`: the second conjunct.
- Source finite-patch determination after a marked horizontal face: the final quantified clause.
- The finite-patch clause gives a finite patch containing the marked anchor and target anchors, path connectivity inside that patch, and agreement only on its support; monotonicity makes the shared horizontal face fix each target column height.

Source: Lemma 6.5 [`lem:positive-density-proper-lift`]. -/

end TiltedIsing.Impl.Transfer

end
