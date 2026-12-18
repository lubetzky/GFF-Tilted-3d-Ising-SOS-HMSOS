-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceResidual
public import TiltedIsing.Impl.Transfer.LastModeMovingReciprocalGrid
public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellHaar
import all TiltedIsing.Impl.Transfer.LastModeMovingResidualCell
import TiltedIsing.Impl.Transfer.WitnessLastModeResidualCell
import TiltedIsing.Impl.Transfer.WitnessLastModeResidualGrid
import TiltedIsing.Impl.Transfer.DeletedDeterminantUnitCell
import Mathlib.Tactic

/-! # Complex centered-cell comparison for the native kinetic residual -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Set MeasureTheory
open scoped ContDiff

/-- Periodic continuation of the native residual from the chart centered
at the physical zero of the given flavour. -/
@[expose] noncomputable def physicalT3NativePeriodicKineticResidual
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ)
    (w : Fin 2) (k : FourierTorus) : ℂ :=
  physicalT3NativeKineticResidual D j z Z w
    (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p w)))

private noncomputable def nativeCenteredError (T : RGTorusShape)
    (f : FourierTorus → ℂ) (x : ℝ × ℝ) : ℂ :=
  (∫ e in rgClosedUnitCell,
    f (rgFourierProjection (x + rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis) e))) -
      f (rgFourierProjection x)

private theorem nativeCenteredError_far_le
    (T : RGTorusShape) {H : ℝ} (hH : 0 ≤ H) (hshape : rgTorusShapeNorm T ≤ H)
    (hN : 2 * H < (T.scale : ℝ)) (f : FourierTorus → ℂ) (p : FourierTorus)
    (x : ℝ × ℝ) {B : ℝ} (hB : 0 ≤ B) (hf : Continuous f)
    (hdiff : ∀ q, rgFourierProjection q ≠ p →
      ContDiffAt ℝ ∞ (fun q => f (rgFourierProjection q)) q)
    (hessian : ∀ (v : ℝ × ℝ) (t : ℝ), rgFourierProjection (x + t • v) ≠ p →
      ‖iteratedDeriv 2 (fun s : ℝ => f (rgFourierProjection (x + s • v))) t‖ ≤
        B * ‖v‖^2 / dist (rgFourierProjection (x + t • v)) p) :
    let _F := fun q => f (rgFourierProjection q)
    let d := dist (rgFourierProjection x) p
    let ρ := 2 * Real.pi * H / (T.scale : ℝ)
    2 * ρ < d →
    ‖nativeCenteredError T f x‖ ≤ 2 * B * ρ^2 / d := by
  intro F d ρ hd
  let A := rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis)
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρπ : ρ < Real.pi := by
    have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    apply (div_lt_iff₀ hNpos).mpr
    nlinarith [mul_lt_mul_of_pos_left hN Real.pi_pos]
  have hd₀ : 0 < d := (mul_nonneg (by norm_num) hρ₀).trans_lt hd
  have hx : rgFourierProjection x ≠ p := dist_pos.mp hd₀
  have hF : Continuous F :=
    hf.comp (continuous_quotient_mk'.comp continuous_fst |>.prodMk
      (continuous_quotient_mk'.comp continuous_snd))
  have hL := ((hdiff x hx).differentiableAt (by simp)).hasFDerivAt
  change ‖(∫ e in rgClosedUnitCell, F (x + A e)) - F x‖ ≤ _
  apply witnessLastMode_residual_centeredCell_le F A x _ (hF.comp (by fun_prop)).continuousOn hL
  intro e he
  let v := A e
  have hv : ‖v‖ ≤ ρ := rgCenteredReciprocalCLM_norm_le (rgKasteleynModeTorus T)
    ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) he
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      d / 2 ≤ dist (rgFourierProjection (x + t • v)) p := by
    have ht' : ‖t • v‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
    have hdist := rgFourierProjection_dist_eq_norm_of_le_pi x (t • v) (ht'.trans hρπ.le)
    have htri := dist_triangle (rgFourierProjection x) (rgFourierProjection (x + t • v)) p
    rw [dist_comm (rgFourierProjection x) (rgFourierProjection (x + t • v)), hdist] at htri
    change d ≤ _ at htri
    linarith
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      rgFourierProjection (x + t • v) ≠ p :=
    dist_pos.mp ((half_pos hd₀).trans_le (hline t ht))
  have hsm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 2 (fun s : ℝ => F (x + s • v)) t := by
    change ContDiffAt ℝ 2 (F ∘ fun s : ℝ => x + s • v) t
    have hF' : ContDiffAt ℝ 2 F (x + t • v) :=
      (hdiff _ (hne t ht)).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    exact ContDiffAt.comp t hF' (by fun_prop)
  refine ⟨fun t ht => (hsm t ht).contDiffWithinAt, fun t ht => ?_⟩
  change ‖iteratedDerivWithin 2 (fun s : ℝ => F (x + s • v)) (Icc 0 1) t‖ ≤ _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hsm t ht) ht]
  refine (hessian v t (hne t ht)).trans ?_
  calc
    _ ≤ B * ρ^2 / (d / 2) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hB)
        (half_pos hd₀) (hline t ht)
    _ = _ := by ring

private theorem nativeGrid_sub_integral_eq_neg_errors
    (T : RGTorusShape) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H)
    (hN : 2 * H < (T.scale : ℝ)) (y : Fin 3 → ℂ)
    (f : FourierTorus → ℂ) (hf : Continuous f)
    (x : FourierTorus → ℝ × ℝ) (hx : ∀ k, rgFourierProjection (x k) = k) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
    (∑ k ∈ G, f k) - ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∫ k, f k =
      -(∑ k ∈ G, nativeCenteredError T f (x k)) := by
  intro _ G
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let T' := rgKasteleynModeTorus T
  let A := rgCenteredReciprocalCLM T'.basis
  let σ : ℝ := (2 * Real.pi)^2 / rgTorusVolume T
  let a k := ∫ e in rgClosedUnitCell, f (rgFourierProjection (x k + A e))
  have hv : rgTorusVolume T' = rgTorusVolume T := rgKasteleynModeBasis_volume T.basis
  have hfc : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfa (k : FourierTorus) :
      IntegrableOn (fun e => f (rgFourierProjection (x k + A e))) rgClosedUnitCell := by
    have hc : Continuous (fun e => f (rgFourierProjection (x k + A e))) :=
      hf.comp (by
        unfold rgFourierProjection
        have hproj : Continuous (fun q : ℝ × ℝ => x k + A q) :=
          continuous_const.add A.continuous
        exact (continuous_quotient_mk'.comp hproj.fst).prodMk
          (continuous_quotient_mk'.comp hproj.snd))
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hlinear (l : ℂ →L[ℝ] ℝ) :
      l (∫ k, f k) = σ * ∑ k ∈ G, l (a k) := by
    let g := l ∘ f
    have hg : Continuous g := l.continuous.comp hf
    rw [← l.integral_comp_comm hfc]
    change (∫ k, g k) = _
    rw [rgIntegral_eq_sum_centeredFourierCells T'.basis
      (rgKasteleynModeShift T y) g
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h := rgIntegral_centeredFourierCell_eq_unitAverage T'
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hN (x k) g hg.measurable
    rw [hx, hv] at h
    rw [h]
    dsimp only [σ, g, a, Function.comp_apply]
    rw [l.integral_comp_comm (hfa k)]
  have hsum : (∫ k, f k) = (σ : ℂ) * ∑ k ∈ G, a k := by
    apply Complex.ext
    · change Complex.reCLM (∫ k, f k) = Complex.reCLM (σ • ∑ k ∈ G, a k)
      rw [map_smul, map_sum]
      exact hlinear _
    · change Complex.imCLM (∫ k, f k) = Complex.imCLM (σ • ∑ k ∈ G, a k)
      rw [map_smul, map_sum]
      exact hlinear _
  have hvol : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hcancel : ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2) * σ = 1 := by
    dsimp only [σ]
    field_simp [hvol.ne', Real.pi_ne_zero]
  rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, hcancel, Complex.ofReal_one, one_mul]
  have herror (k : FourierTorus) : nativeCenteredError T f (x k) = a k - f k := by
    change a k - f (rgFourierProjection (x k)) = _
    rw [hx]
  simp_rw [herror, Finset.sum_sub_distrib, neg_sub]

/-- Centered-cell comparison for the full complex native residual on one
flavour grid. The pointwise and directional estimates apply around the
physical zero, while the support bound controls the exterior cells. -/
theorem physicalT3_nativeResidualGrid_le_of_periodicJets
    (H lo Imax : ℝ) (hH : 0 < H) (hlo : 0 < lo) (hI : 0 ≤ Imax) :
    ∃ C > 0, ∀ (T : RGTorusShape) (y : Fin 3 → ℂ)
      (f : FourierTorus → ℂ) (p : FourierTorus) (s α : ℝ),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      0 ≤ s → 0 ≤ α → lo ≤ (T.scale : ℝ) * s →
      Continuous f →
      (∀ q, rgFourierProjection q ≠ p →
        ContDiffAt ℝ ∞ (fun q => f (rgFourierProjection q)) q) →
      (∀ k, ‖f k‖ ≤ α * dist k p) →
      (∀ k, Imax * s < dist k p → f k = 0) →
      (∀ (x v : ℝ × ℝ) (t : ℝ), rgFourierProjection (x + t • v) ≠ p →
        ‖iteratedDeriv 2 (fun r : ℝ => f (rgFourierProjection (x + r • v))) t‖ ≤
          α * ‖v‖^2 / dist (rgFourierProjection (x + t • v)) p) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      ‖(∑ k ∈ G, f k) - ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∫ k, f k‖ ≤
        C * α * s := by
  let B := 2 * Real.pi * H
  let R := 2 * B + 1
  let L := Imax + 1 + B / lo
  let M := 2 * (R + B) + 2 * B^2
  let d := min (Real.pi / (3 * H)) Real.pi
  have hB : 0 < B := by dsimp [B]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hd : 0 < d := lt_min (by positivity) Real.pi_pos
  have hL : 1 ≤ L := by dsimp [L]; linarith [show 0 ≤ B / lo by positivity]
  have hM : 0 < M := by dsimp [M]; positivity
  let Q := (((R + d) / d)^2 / lo + 2 * ((2 + d / R) / d)^2)
  refine ⟨M * L * Q, by dsimp [Q]; positivity, ?_⟩
  intro T y f p s α hshape hsize hs hα hstop hf hdiff hpoint hout hess _ G
  classical
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let x (k : FourierTorus) := ((AddCircle.equivIco (2 * Real.pi) 0 k.1).val,
    (AddCircle.equivIco (2 * Real.pi) 0 k.2).val)
  have hx (k : FourierTorus) : rgFourierProjection (x k) = k := by
    apply Prod.ext
    · exact (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply k.1
    · exact (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply k.2
  let N := (T.scale : ℝ)
  have hN : 0 < N := by
    change (0 : ℝ) < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.pos
  let A := rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis)
  let e k := nativeCenteredError T f (x k)
  have hdist (k : FourierTorus) (v : ℝ × ℝ) (hv : v ∈ rgClosedUnitCell) :
      dist (rgFourierProjection (x k + A v)) k ≤ B / N := by
    have h := lastMode_modeCell_dist_le T hshape hsize (x k) hv
    rwa [hx k] at h
  have hvol : volume rgClosedUnitCell = 1 := by
    rw [rgClosedUnitCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hNear (k : FourierTorus) (hk : N * dist k p ≤ R) : ‖e k‖ ≤ M * α / N := by
    have hk' : dist k p ≤ R / N := (le_div_iff₀ hN).mpr (by rwa [mul_comm])
    have hval (v : ℝ × ℝ) (hv : v ∈ rgClosedUnitCell) :
        ‖f (rgFourierProjection (x k + A v))‖ ≤ α * ((R+B) / N) := by
      refine (hpoint _).trans (mul_le_mul_of_nonneg_left ?_ hα)
      exact (dist_triangle _ k p).trans ((add_le_add (hdist k v hv) hk').trans_eq (by ring))
    have hint := norm_setIntegral_le_of_norm_le_const
      (show volume rgClosedUnitCell < ⊤ by simp [hvol]) hval
    rw [Measure.real_def, hvol, ENNReal.toReal_one, mul_one] at hint
    have hctr : ‖f k‖ ≤ α * ((R+B) / N) :=
      (hpoint _).trans (mul_le_mul_of_nonneg_left
        (hk'.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) hN.le)) hα)
    change ‖(∫ v in rgClosedUnitCell, f (rgFourierProjection (x k + A v))) -
      f (rgFourierProjection (x k))‖ ≤ _
    rw [hx]
    refine (norm_sub_le _ _).trans ((add_le_add hint hctr).trans ?_)
    rw [show α * ((R + B) / N) + α * ((R + B) / N) = (2 * (R + B)) * α / N by ring]
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hα
  have hFar (k : FourierTorus) (hk : R < N * dist k p) :
      ‖e k‖ ≤ (M * α / N) * (N * dist k p)⁻¹ := by
    have hk' : 2 * (B / N) < dist k p := by
      rw [← mul_div_assoc, div_lt_iff₀ hN, mul_comm (dist k p)]
      exact (lt_add_one _).trans hk
    have hh := nativeCenteredError_far_le T hH.le hshape hsize f p (x k) hα hf hdiff
      (hess (x k))
    dsimp only at hh
    rw [hx k] at hh
    refine (hh hk').trans ?_
    have hk₀ : 0 < dist k p := (by positivity : 0 ≤ 2 * (B / N)).trans_lt hk'
    have hcoeff : 2 * B^2 * α ≤ M * α :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hα
    change 2 * α * (B / N)^2 / dist k p ≤ _
    calc
      _ = (2 * B^2 * α / N) * (N * dist k p)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoeff hN.le)
        (by positivity)
  have hOut (k : FourierTorus) (hk : N * (L * s) < N * dist k p) : e k = 0 := by
    have hr : (B / N) ≤ (B / lo) * s := by
      apply (div_le_iff₀ hN).mpr
      calc
        B = (B / lo) * lo := by field_simp
        _ ≤ (B / lo) * (N * s) := mul_le_mul_of_nonneg_left hstop (by positivity)
        _ = _ := by ring
    have hout' : Imax * s + B / N < dist k p := by
      refine (add_le_add le_rfl hr).trans_lt ((show Imax * s + B / lo * s ≤ L * s from by
        dsimp [L]; nlinarith only [hs]).trans_lt ((mul_lt_mul_iff_of_pos_left hN).mp hk))
    have hctr := hout k ((le_add_of_nonneg_right (by positivity : 0 ≤ B / N)).trans_lt hout')
    have hzero (v : ℝ × ℝ) (hv : v ∈ rgClosedUnitCell) :
        f (rgFourierProjection (x k + A v)) = 0 := by
      apply hout
      have hh := dist_triangle k (rgFourierProjection (x k + A v)) p
      rw [dist_comm k (rgFourierProjection (x k + A v))] at hh
      linarith [hdist k v hv]
    change (∫ v in rgClosedUnitCell, f (rgFourierProjection (x k + A v))) -
      f (rgFourierProjection (x k)) = 0
    rw [hx, hctr, sub_zero]
    calc
      _ = ∫ _ : ℝ × ℝ in rgClosedUnitCell, (0 : ℂ) :=
        setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hzero
      _ = 0 := integral_zero _ _
  have hv := witnessLastMode_residualGrid_sum_le_of_cellErrors (rgKasteleynModeTorus T)
    hH ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hR (by positivity : 0 ≤ L * s)
    hlo (mul_nonneg hM.le hα)
    (show lo ≤ N * (L * s) from hstop.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hs hL) hN.le)) (rgKasteleynModeShift T y) p e
    (fun k _ hk => hNear k hk) (fun k _ hk _ => hFar k hk) (fun k _ _ hk => hOut k hk)
  rw [nativeGrid_sub_integral_eq_neg_errors T hshape hsize y f hf x hx, norm_neg]
  refine hv.trans_eq ?_
  change (M * α * (L * s)) * Q = M * L * Q * α * s
  ring

end TiltedIsing.Impl.RG.Packet3
