-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCutoffs
import Mathlib.Tactic

/-! # The reduced resolvents converge on the selected member at both cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge MeasureTheory Transfer Weak51
open scoped Topology Matrix

/-- The first section diagonal is the actual native correction symbol. -/
theorem vacuumPlanarSpatial_sectionDiagonal_zero (O : AdaptedInfraredCutoffData) :
    vacuumPlanarSectionDiagonal O 0 = movingNativeCorrectionSymbol O := by
  funext w q
  simp only [vacuumPlanarSectionDiagonal, movingNativeCorrectionSymbol,
    movingNativeCorrectionNumerator, ite_true]

/-- Each unabsorbed diagonal is continuous, including across the
plateaux where the totalized dispersion denominator vanishes. -/
theorem vacuumPlanarSpatial_sectionDiagonal_continuous
    (O : AdaptedInfraredCutoffData) (j w : Fin 2) :
    Continuous (vacuumPlanarSectionDiagonal O j w) := by
  fin_cases j
  · change Continuous (vacuumPlanarSectionDiagonal O 0 w)
    rw [vacuumPlanarSpatial_sectionDiagonal_zero]
    exact (movingNativeCorrection_regular O w).1.continuous
  · change Continuous (vacuumPlanarSectionDiagonal O 1 w)
    rw [show vacuumPlanarSectionDiagonal O 1 w =
        fun q => vacuumPlanarSectionDiagonal O 0 w q +
          adaptedInfraredShellMultiplier (physicalNativeShellChart (movingNativeChart O)) 0 w q from
        funext fun q => (vacuumPlanarSectionDiagonal_zero_add_firstShell O w q).symm,
      vacuumPlanarSpatial_sectionDiagonal_zero]
    exact (movingNativeCorrection_regular O w).1.continuous.add
      (adaptedInfraredShellMultiplier_contDiff (physicalNativeShellChart (movingNativeChart O)) 0 w).continuous

private theorem vacuumPlanarSpatial_sectionJet_continuous (P : PhysicalDispersionSetup) (w : Fin 2) :
    Continuous (vacuumPlanarSectionJet P w) := by
  unfold vacuumPlanarSectionJet
  split <;> fun_prop [physicalDispersionJetPlus, physicalDispersionJetMinus]

private theorem vacuumPlanarSpatial_sectionDiagonal_active
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (j w : Fin 2)
    (q : ℝ × ℝ) (h : vacuumPlanarSectionDiagonal O j w q ≠ 0) :
    ‖q‖ < Real.pi := by
  have hB : physicalTorusUVLocalCorrection P O j w q ≠ 0 :=
    (vacuumPlanarSectionDiagonal_absorb P O j w q) ▸ div_ne_zero h ((hM j w).1 q)
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt ((hM j w).2.1 q hB)

private theorem vacuumPlanarSpatial_sectionDiagonal_hasCompactSupport
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (j w : Fin 2) :
    HasCompactSupport (vacuumPlanarSectionDiagonal O j w) := by
  unfold HasCompactSupport tsupport
  refine (isCompact_closedBall (0 : ℝ × ℝ) Real.pi).of_isClosed_subset isClosed_closure
    (closure_minimal (fun q h => ?_) Metric.isClosed_closedBall)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (vacuumPlanarSpatial_sectionDiagonal_active P O hM j w q h).le

/-- Every differentiated white line used by the onsite compensator is
integrable on the same Fourier band. -/
theorem vacuumPlanarSpatial_sectionDiagonal_white_integrable
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (j w : Fin 2) (a : Option (Fin 2)) :
    Integrable (fun q => jetLegMultiplier (jetWhiteLabel w)
      (a.elim JetMultiIndex.zero JetMultiIndex.unit) q * vacuumPlanarSectionDiagonal O j w q)
      (volume.prod volume) := by
  have h : Continuous (jetLegMultiplier (jetWhiteLabel w)
      (a.elim JetMultiIndex.zero JetMultiIndex.unit)) := by
    unfold jetLegMultiplier
    apply continuous_finset_prod
    intro i _
    unfold jetMomentumCoordinate
    split <;> fun_prop
  exact (h.mul (vacuumPlanarSpatial_sectionDiagonal_continuous O j w)).integrable_of_hasCompactSupport
    (vacuumPlanarSpatial_sectionDiagonal_hasCompactSupport P O hM j w).mul_left

/-- The reduced section resolvents have the physical absorbed Fourier
limit. The support and the seam hypotheses follow from the nonzero
denominator and the band of the absorbed covariance. -/
theorem vacuumPlanarSpatial_selectedReducedLine_tendsto
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : VacuumPlanarMemberInverseReserves P O M) (j w : Fin 2) :
    let C := vacuumPlanarSectionDiagonal O j w
    let A (q : ℝ × ℝ) := C q * vacuumPlanarSectionJet P w q
    let B := physicalTorusUVLocalCorrection P O j w
    let a (x : Pt) := shellInverseFourierInterpolation A (rgIntegerDisplacement x)
    let b (x : Pt) := shellInverseFourierInterpolation C (rgIntegerDisplacement x)
    let v (x : Pt) := shellInverseFourierInterpolation B (rgIntegerDisplacement x)
    let R (V : Finset Pt) (x y : V) :=
      ((1 + Matrix.of (fun z z' : V => a (z.val-z'.val)))⁻¹ *ᵥ
        (fun z : V => b (z.val-y.val))) x
    Integrable B (volume.prod volume) ∧
    ∀ x y : Pt, Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then if hy : y ∈ V then R V ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0)
      atTop (𝓝 (v (x-y))) := by
  classical
  intro C A B a b v R
  obtain ⟨hfactor,hBand,ha,hrow,hb,hv,_⟩ := hM j w
  have hC := vacuumPlanarSpatial_sectionDiagonal_continuous O j w
  have hJ := vacuumPlanarSpatial_sectionJet_continuous P w
  have hA : Continuous A := hC.mul hJ
  have hBs : B = fun q => C q / (1 + A q) :=
    funext fun q => (vacuumPlanarSectionDiagonal_absorb P O j w q).symm
  have hBc : Continuous B := hBs ▸ hC.div (continuous_const.add hA) hfactor
  have hBsup : HasCompactSupport B := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) Real.pi)
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((le_add_of_nonneg_left (norm_nonneg (O.shell.p w))).trans_lt (hBand q hq)).le
  have hBi := hBc.integrable_of_hasCompactSupport (μ := volume.prod volume) hBsup
  have hAB := (hA.mul hBc).integrable_of_hasCompactSupport (μ := volume.prod volume)
    hBsup.mul_left
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1/2 ≤ |x i|) : infraredUnitChart A x = 0 := by
    obtain ⟨i,hi⟩ := hx
    let q := (2*Real.pi*x 0, 2*Real.pi*x 1)
    have hq : Real.pi ≤ ‖q‖ := by
      have he : Real.pi ≤ 2*Real.pi*|x i| := by nlinarith [Real.pi_pos]
      have hπ : |2*Real.pi| = 2*Real.pi := abs_of_nonneg (by positivity)
      fin_cases i
      · change Real.pi ≤ 2*Real.pi*|x 0| at he
        exact he.trans (by simpa only [q, Real.norm_eq_abs, abs_mul, hπ] using (norm_fst_le q))
      · change Real.pi ≤ 2*Real.pi*|x 1| at he
        exact he.trans (by simpa only [q, Real.norm_eq_abs, abs_mul, hπ] using (norm_snd_le q))
    have hz : C q = 0 := by
      by_contra hn
      exact (not_lt_of_ge hq) (vacuumPlanarSpatial_sectionDiagonal_active P O hM j w q hn)
    change C q * vacuumPlanarSectionJet P w q = 0
    rw [hz, zero_mul]
  have hband' (q : ℝ × ℝ) (hq : B q ≠ 0) : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi := by
    have hq' := (le_add_of_nonneg_left (norm_nonneg (O.shell.p w))).trans_lt (hBand q hq)
    exact ⟨(le_of_eq (Real.norm_eq_abs q.1).symm).trans ((norm_fst_le q).trans hq'.le),
      (le_of_eq (Real.norm_eq_abs q.2).symm).trans ((norm_snd_le q).trans hq'.le)⟩
  constructor
  · exact hBi
  intro x y
  let e (z : Pt) := (Equiv.neg Pt).trans (Equiv.addLeft z)
  have hsmall (z : Pt) : (∑' u, ‖a (z-u)‖) ≤ 1/2 :=
    ((e z).tsum_eq (fun u => ‖a u‖)).trans_le hrow
  have hLimit := (vacuumPlanar_spatialInverse_tendsto_of_rowMass (fun z u => a (z-u))
    (fun u => b (u-y)) (fun u => v (u-y)) (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
    hM₀ (fun z => ((e z).summable_iff).mpr ha) hsmall
    (fun u => hb (u-y)) (fun u => hv (u-y))
    (fun z => vacuumPlanar_spatialAbsorption_eq_resolvent_of_fourier P O j w hfactor
      hA hseam hband' ha hBi hAB z y)).2 x
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop ({y} : Finset Pt)] with V hy
  have hy' : y ∈ V := hy (Finset.mem_singleton_self y)
  by_cases hx : x ∈ V <;> simp [R, hx, hy'] <;> rfl

/-- The correction and first native shell produce the two unabsorbed
pairings used in the common spatial exhaustion. -/
theorem vacuumPlanarSpatial_sectionPairing_eq_correction_and_native
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (j : Fin 2)
    (l r : JetLeg × Pt) :
    let N := movingNativeChart O
    let H := adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let g := sourceRGShellPairing N H
    (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O j)).value l r =
      if j = 0 then gc.value l r else gc.value l r + g.value l r := by
  intro N H gc g
  fin_cases j
  · change (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value l r = gc.value l r
    rw [vacuumPlanarSpatial_sectionDiagonal_zero]
  · change (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 1)).value l r =
      gc.value l r + g.value l r
    have hC (w : Fin 2) (q : ℝ × ℝ) (h : vacuumPlanarSectionDiagonal O 0 w q ≠ 0) :
        ‖q‖ ≤ Real.pi :=
      (vacuumPlanarSpatial_sectionDiagonal_active P O hM 0 w q h).le
    have hH (w : Fin 2) (q : ℝ × ℝ) (h : H w q ≠ 0) : ‖q‖ ≤ Real.pi := by
      by_contra! hn
      have h₀ : vacuumPlanarSectionDiagonal O 0 w q = 0 := by
        by_contra hne
        exact (not_lt_of_ge hn.le) (vacuumPlanarSpatial_sectionDiagonal_active P O hM 0 w q hne)
      have h₁ : vacuumPlanarSectionDiagonal O 1 w q = 0 := by
        by_contra hne
        exact (not_lt_of_ge hn.le) (vacuumPlanarSpatial_sectionDiagonal_active P O hM 1 w q hne)
      apply h
      have hEq := vacuumPlanarSectionDiagonal_zero_add_firstShell O w q
      rwa [h₀, h₁, zero_add] at hEq
    have he := vacuumPlanarSpatial_cutoffs_add_firstShell_of_support O Real.pi
      (vacuumPlanarSpatial_sectionDiagonal_continuous O 0)
      (fun w => (adaptedInfraredShellMultiplier_contDiff (physicalNativeShellChart N) 0 w).continuous)
      hC hH l r
    simpa only [gc, g, H, N, vacuumPlanarSpatial_sectionDiagonal_zero] using he.symm

end TiltedIsing.Impl.RG.Packet3

