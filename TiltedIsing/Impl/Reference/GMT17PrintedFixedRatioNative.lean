-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSine
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioEndpointFamily
import Mathlib.Tactic

/-! # The folded bare endpoint in the prescribed native pencil -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Metric
open scoped ENNReal

/-- Place the printed prescription `4u` in the two-site cell with coefficient `2u`.
The top ratio is fixed at zero and each positive incoming ratio occupies its own slot. -/
@[expose] def chartTwoStartUnitQuarticPrefix {J : ℕ}
    (u z : Fin (J + 1) → ℂ) : Item4PhysicalHistory J :=
  (2 * u 0, fun k => ((0, 0, 2 * u k.succ), z k.succ))

/-- The ordered cell coordinates have the prescribed quartic and incoming ratio. -/
theorem chartTwoStartUnitQuarticPrefix_history {J : ℕ}
    (u z : Fin (J + 1) → ℂ) (hz : z 0 = 0) (k : Fin (J + 1)) :
    item4PhysicalHistory (chartTwoStartUnitQuarticPrefix u z) k.val =
      ((0, 0, 2 * u k), z k) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [item4PhysicalHistory, Item4Coordinates.history, chartTwoStartUnitQuarticPrefix,
      Fin.val_zero, hz]
  · simp only [item4PhysicalHistory, Item4Coordinates.history, chartTwoStartUnitQuarticPrefix,
      Fin.val_succ, dite_eq_left i.isLt, Fin.eta]

/-- Small quartic and ratio coordinates fit in one ball, at every prefix length. -/
theorem chartTwoStartUnitQuarticPrefix_mem_ball {J : ℕ}
    (u z : Fin (J + 1) → ℂ) {ε : ℝ} (hε : 0 < ε)
    (hu : ∀ k, 2 * ‖u k‖ < ε) (hz : ∀ k, ‖z k‖ < ε) :
    chartTwoStartUnitQuarticPrefix u z ∈ ball 0 ε := by
  rw [mem_ball_zero_iff]
  have hq (k : Fin (J + 1)) : ‖2 * u k‖ < ε := by
    simpa only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] using hu k
  change max ‖2 * u 0‖ ‖fun k : Fin J => ((0, 0, 2 * u k.succ), z k.succ)‖ < ε
  refine max_lt (hq 0) ((pi_norm_lt_iff hε).mpr fun k => ?_)
  exact max_lt (max_lt (by simpa using hε) (max_lt (by simpa using hε) (hq k.succ))) (hz k.succ)

/-- The initial printed activity parameter fits the same smallness
budget as the prescribed per-site quartic. -/
theorem abs_plaquetteParameter_four_mul_le {u : ℝ} (hu : |u| ≤ 4) :
    |plaquetteParameter (4 * u)| ≤ |u| / 4 := by
  let x := 1 - u / 8
  have hx : 1 / 2 ≤ x := by dsimp [x]; linarith [le_abs_self u]
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlog : plaquetteParameter (4 * u) = Real.log x := by
    unfold plaquetteParameter x
    congr 1
    ring
  rw [hlog, abs_le]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hx₀)
    rw [show 1 - x⁻¹ = (x - 1) / x by field_simp [hx₀.ne']]
    apply (le_div_iff₀ hx₀).mpr
    have h := mul_le_mul_of_nonneg_left hx (abs_nonneg u)
    dsimp only [x]
    dsimp only [x] at h
    linarith [le_abs_self u]
  · exact (Real.log_le_sub_one_of_pos hx₀).trans (by dsimp [x]; linarith [neg_abs_le u, abs_nonneg u])

/-- The item-4 signed derivative and birth-shell bounds apply to the
actual folded bare action. The amplitude used in the pencil is `A * e`,
where `e` bounds the plaquette parameter. The radius and `A` precede the
depth and the history. -/
theorem chartTwoStartUnit_barePrescribedCovariance (D : InfraredShellData) :
    let K := chartTwoStartUnitCandidate D
    ∃ (Qin : JetKernelTreeNormParameters) (Qout : ℕ → JetKernelTreeNormParameters)
      (s A κ b C r : ℝ),
      0 < s ∧ 2 < A ∧ 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < r ∧ r < 1 ∧
      (∀ J, 0 < (Qout J).κ ∧ 1 ≤ (Qout J).ρ ∧ (Qout J).s = infraredScale D (J + 1)) ∧
      ∀ (e a : ℝ), 0 < e → e ≤ s → |a| ≤ e → ∀ J : ℕ,
      ∃ B R : Item4PhysicalHistory J → JetKernelTreeFullSpace K.p (Qout J),
        ∀ x ∈ ball (0 : Item4PhysicalHistory J) (A * e),
          let h := item4PhysicalHistory x
          (B x).val = K.step (j := J) (fun i => h i.val) (K.prescribed (chartCellBare a) h J) ∧
          (R x).val = K.rem (J + 1) (B x).val ∧
          HasFDerivAt B (fderiv ℂ B x) x ∧ HasFDerivAt R (fderiv ℂ R x) x ∧
          ∀ (v : Item4PhysicalHistory J) (η : ℕ → ℝ), (∀ k, 0 < η k) →
            (∀ k, ‖(item4PhysicalHistory v k).2‖ ≤ η k) →
            let p : Item4Pencil K := ⟨JetKernel.zero K.p, h,
              chartTwoStartUnit_prescribedTangent (item4PhysicalHistory v) h, η, A * e, 0⟩
            ∃ (y : Item4EndpointCoordinates K.p Qin J) (L : Item4Lift K Qin (Qout J) J),
              let d := item4PhysicalPrefixDirection (Q := Qin) v (A * e) η
              y.endpoint.smul ((A * e : ℝ) : ℂ) = chartCellBare a ∧ y.2 = 0 ∧ y ∈ ball 0 r ∧
              HasSum (fun i => L.marked i y d) (fderiv ℂ B x v) ∧
              HasSum (fun i => L.trimMarked i y d) (fderiv ℂ R x v) ∧
              (∀ i, (L.marked i y d).val = p.mark y d i ∧
                (L.trimMarked i y d).val = K.rem (J + 1) (p.mark y d i)) ∧
              ∀ k : Fin (J + 1), p.RestrictedMass y d 0 κ b C k := by
  intro K
  obtain ⟨cap, hcap, Q, Qin, Qout, ε₀, κ, b, C, rWide, r, R₀, hε₀, hεguard, hκ, hb,
    hC, hr, hrr, hrWide, hR₀, hQs, hQc, hOut, H⟩ := chartTwoStartUnit_prescribedCovariance D
  obtain ⟨s₀, M, hs₀, hM, hBare⟩ :=
    chartTwoStartUnit_bare_joinedBound_of_scaleCeiling D.dStar hcap (le_max_left 1 Q.ρ)
  let A : ℝ := 3 + 2 * M / R₀
  have hA : 2 < A := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3)
    (le_add_of_nonneg_right (by positivity))
  have hA₀ : 0 < A := (by norm_num : (0 : ℝ) < 2).trans hA
  refine ⟨Qin, Qout, min (s₀ / 2) (ε₀ / A), A, κ, b, C, r,
    lt_min (by positivity) (by positivity), hA, hκ, hb, hC, hr, hrr.trans hrWide, hOut, ?_⟩
  intro e a he hes ha J
  have hsmall : A * e ≤ ε₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hA₀).mp (hes.trans (min_le_right _ _))
  let ε : ConditionalRGDegreeParameter := ⟨A * e, mul_pos hA₀ he,
    hsmall.trans_lt (hεguard.trans_lt (by norm_num))⟩
  have har : |a| < s₀ := (ha.trans (hes.trans (min_le_left _ _))).trans_lt (by linarith)
  obtain ⟨hp, hnorm⟩ := hBare D le_rfl Q hQc (le_max_right _ _) hQs a har
  have hlt : M * |a| < ε.val * R₀ := by
    refine (mul_le_mul_of_nonneg_left ha hM.le).trans_lt ?_
    change M * e < (A * e) * R₀
    rw [show A * e * R₀ = (3 * R₀ + 2 * M) * e by dsimp only [A]; field_simp]
    exact mul_lt_mul_of_pos_right (by linarith) he
  exact H (chartPhysicalBare a) hp ε hsmall (chartCellBare a)
    (hnorm.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos ε.property.1 hR₀)).mpr hlt)) J

end TiltedIsing.Impl.Reference.GMT17Native
