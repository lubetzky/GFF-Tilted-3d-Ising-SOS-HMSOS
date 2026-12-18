-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalFourier
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
public import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Lattice mass for the absorbed correction before periodization -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ContDiff

/-- The local Fourier data used in periodizing the two effective site
covariances follow from rescaled Gevrey control. The same decay exponent
and mass prefactor apply on the given family of outer charts, before
choosing a period, twist, or a pair of site lifts. -/
theorem physicalVacuumLocalCorrection_latticeData_of_rescaledJets
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData)
    (P : ι → PhysicalDispersionSetup) (j : Fin 2)
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, infraredScale (O i).shell 0 ≤ 1)
    (hseam : ∀ i, Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi)
    (hreg : ∀ i w,
      ContDiff ℝ ∞ (physicalTorusUVLocalCorrection (P i) (O i) j w) ∧
      ∀ q ∈ Function.support (physicalTorusUVLocalCorrection (P i) (O i) j w),
        momentumNorm ((O i).A q) ≤ 2 * infraredScale (O i).shell 0)
    (hjets : ∀ i w, ShellRescaledGevreyJets (physicalTorusUVLocalCorrection (P i) (O i) j w)
      (infraredScale (O i).shell 0) A B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i w,
      let s := infraredScale (O i).shell 0
      let R := Real.sqrt 2 * (s * (2*I))
      let g := physicalTorusUVLocalCorrection (P i) (O i) j w
      let f (x : HexCoord) := shellInverseFourierInterpolation g (x.1,x.2)
      let mass (x : HexCoord) := Real.exp (c * Real.sqrt (s * momentumNorm (x.1,x.2))) * ‖f x‖
      R < Real.pi ∧ Continuous g ∧ (∀ q, R < momentumNorm q → g q = 0) ∧
        Summable (fun x => ‖f x‖) ∧ Summable mass ∧ (∑' x, mass x) ≤ C / s := by
  obtain ⟨M,a,hM,ha,hdec⟩ := physicalTorusUVLocalCorrection_pointwise_of_rescaledJets
    O P j I A B hI hA hB hinv hreg hjets 0 0
  obtain ⟨K,hK,hmass⟩ := infraredWeightedL1_le_of_decay a 1 ha one_pos
  refine ⟨K*M,a/2,by positivity,by positivity,?_⟩
  intro i w s R g f mass
  have hs : 0 < s := div_pos (O i).shell.dStar.property (by positivity)
  have hd (x : HexCoord) : ‖f x‖ ≤ M*s *
      Real.exp (-a * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
    simpa only [f, g, shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      Nat.add_zero, pow_one] using hdec i w (x.1,x.2)
  obtain ⟨hfs, hfm⟩ := hmass s (M*s) hs (hscale i) (by positivity) f hd
  obtain ⟨hball, _⟩ := localCorrection_support_radius (O i) I hI (hinv i) (hreg i w).2
  have hz (q : ℝ × ℝ) (hq : R < momentumNorm q) : g q = 0 := by
    by_contra! hn
    have hq' := hball (Function.mem_support.mpr hn)
    rw [Metric.mem_closedBall, dist_zero_right] at hq'
    exact hq.not_ge ((momentumNorm_le_sqrt_two_mul_productNorm q).trans
      (mul_le_mul_of_nonneg_left hq' (Real.sqrt_nonneg _)))
  refine ⟨hseam i, (hreg i w).1.continuous, hz, ?_, hfs, hfm.trans_eq ?_⟩
  · apply hfs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  · field_simp [hs.ne']

/-- The absolute images of a marked native entry on a short common
lift spend their own spatial reserve. The bound is for the entry
before multiplication by the grouped cofactor. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumNativeSiteImage_mass_le_of_shortLift
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (w b : HexCoord)
    {a B L : ℝ} (ha : 0 ≤ a)
    (hperiod : ∀ γ : torusFirstStepModePeriodLattice T, γ ≠ 0 →
      B + L ≤ momentumNorm (γ.val.1, γ.val.2))
    (hshort : let x := torusFirstStepModeCoordinates w - torusFirstStepModeCoordinates b
      momentumNorm (x.1,x.2) ≤ B) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let G (t : HexCoord) := firstIntegrationSpatialWeight a t * ‖f t‖
    Summable G →
    let row (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :=
      ‖physicalVacuumNativeSiteImage S O j w b γ.val‖
    Summable row ∧ (∑' γ, row γ) ≤ Real.exp (-a * Real.sqrt L) * ∑' t, G t := by
  intro f G hG row
  let Γ := torusFirstStepModePeriodLattice T
  let Z := {γ : Γ // γ ≠ 0}
  let x := torusFirstStepModeCoordinates w - torusFirstStepModeCoordinates b
  let z (γ : Z) := x + γ.val.val
  let E := Real.exp (-a * Real.sqrt L)
  have hinj : Function.Injective z :=
    fun _ _ h => Subtype.ext (Subtype.ext (add_left_cancel h))
  have hsum : Summable (fun γ => E * G (z γ)) := (hG.comp_injective hinj).mul_left E
  have hgauge : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hterm (γ : Z) : row γ ≤ E * G (z γ) := by
    have ht : momentumNorm (((z γ + (-x)).1 : ℝ), ((z γ + (-x)).2 : ℝ)) ≤
        momentumNorm ((z γ).1,(z γ).2) + momentumNorm (((-x).1 : ℝ), ((-x).2 : ℝ)) := by
      simpa only [Prod.fst_add, Prod.snd_add, Int.cast_add, Prod.mk_add_mk] using
        firstIntegration_momentumNorm_add_le ((z γ).1,(z γ).2) (((-x).1 : ℝ), ((-x).2 : ℝ))
    have hx' : z γ + (-x) = γ.val.val := by unfold z; abel
    have hneg : momentumNorm (((-x).1 : ℝ), ((-x).2 : ℝ)) =
        momentumNorm (x.1,x.2) := by simp [momentumNorm]
    rw [hx', hneg] at ht
    change momentumNorm (x.1,x.2) ≤ B at hshort
    have hp := hperiod γ.val γ.property
    have hL : L ≤ momentumNorm ((z γ).1,(z γ).2) := by linarith only [hp, ht, hshort]
    have hweight : 1 ≤ E * firstIntegrationSpatialWeight a (z γ) := by
      rw [show E = Real.exp (-a * Real.sqrt L) from rfl, firstIntegrationSpatialWeight, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [Real.sqrt_le_sqrt hL, ha])
    have hnorm : row γ = ‖f (z γ)‖ := by
      simp [row, physicalVacuumNativeSiteImage, torusFirstTreesWhiteSiteGauge,
        torusFirstTreesBlackSiteGauge, torusFirstStepOrientationCharacter_norm, hgauge, f, z, x]
    rw [hnorm, show E * G (z γ) = (E * firstIntegrationSpatialWeight a (z γ)) * ‖f (z γ)‖ by
      unfold G
      ring]
    exact le_mul_of_one_le_left (norm_nonneg _) hweight
  have h := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  refine ⟨h, (h.tsum_le_tsum hterm hsum).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hG (fun t =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg (f t))) hinj) (Real.exp_pos _).le

end TiltedIsing.Impl.RG.Packet3

