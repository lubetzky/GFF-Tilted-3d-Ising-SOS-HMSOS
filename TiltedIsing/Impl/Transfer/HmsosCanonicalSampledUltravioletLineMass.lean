-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletWinding
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShortLine
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # Summable winding marks of the moving sampled ultraviolet lines -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped Classical

private theorem sampledUV_period_productNorm_lower
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0) :
    (T.scale : ℝ) / (6 * A.shapeConstant * Real.sqrt 2) ≤ ‖rgIntegerDisplacement γ.val‖ := by
  let e := torusFirstStep_periodModeEquiv T
  let p := e.symm γ
  have hp : p.val ≠ 0 := by
    intro hz
    apply hγ
    calc
      γ = e p := (e.apply_symm_apply γ).symm
      _ = 0 := by rw [show p = 0 from Subtype.ext hz, map_zero]
  have hval : γ.val = torusFirstStepModeCoordinates p.val := by
    rw [← e.apply_symm_apply γ]
    rfl
  have hnorm : momentumNorm (rgIntegerDisplacement γ.val) = ‖jetShellSite p.val‖ := by
    rw [hval]
    simp [torusFirstStepModeCoordinates, rgIntegerDisplacement, momentumNorm, jetShellSite,
      Complex.norm_def, Complex.normSq_apply, pow_two]
  have hperiod := torusFirstStep_period_jetShellSite_lower A hT p.val p.property hp
  have hroot : 0 < Real.sqrt 2 := by positivity
  rw [div_mul_eq_div_div, div_le_iff₀ hroot, mul_comm ‖rgIntegerDisplacement γ.val‖]
  exact (hperiod.trans_eq hnorm.symm).trans (momentumNorm_le_sqrt_two_mul_productNorm _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual sampled UV tree lines and the planar lines on the chosen
lifts have a common positive majorant. On short lifts the normalized
winding mark also fits under it. The quotient mass has a common
stretched-exponential spatial weight, so marking a line does not cost
a torus-volume factor. This is the weighted tree-line part of
`lem:finite-size-source-kernels#periodized-difference-and-marks`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSiteCovariance_commonLineMass_of_uniformSpatialDecay
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (M c : ℝ) (hM : 0 < M) (hc : 0 < c) :
    ∃ κ a C : ℝ, 0 < κ ∧ 0 < a ∧ 0 < C ∧
      ∀ (F : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (∀ x : HexCoord, ‖dressedSourceFastSpatialMatrixElement F z x‖ ≤
          M * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) →
        ∀ (T : RGTorusShape), T ∈ A.tori → ∀ y : Fin 3 → ℂ,
        let Γ := torusFirstStepModePeriodLattice T
        let Q := HexCoord ⧸ Γ
        ∀ (lift : Q → HexCoord), (∀ q, (lift q : Q) = q) →
        let short (q : Q) := ‖rgIntegerDisplacement (lift q)‖ ≤
          (T.scale : ℝ) / (24 * A.shapeConstant * Real.sqrt 2)
        let t (b q : Q) := (torusFirstStepOrientationCharacter y (lift q) *
            (torusFirstStepModeGauge y)⁻¹) *
          hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
            (torusFirstStepBlackModeIndex T b) (torusFirstStepWhiteModeIndex T (b + q))
        let p (q : Q) := dressedSourceFastSpatialMatrixElement F z (lift q)
        ∃ B : Q → ℝ,
          (∀ b q, ‖t b q‖ ≤ B q ∧ ‖p q‖ ≤ B q) ∧
          (∀ b q, short q → ‖t b q - p q‖ ≤
            Real.exp (-a * Real.sqrt (T.scale : ℝ)) * B q) ∧
          (∑ q, B q * Real.exp (κ * Real.sqrt (finiteVolumeJetDistance Γ q))) ≤ C := by
  obtain ⟨K, hK, hmass⟩ := infraredWeightedL1_le_of_decay c 1 hc one_pos
  let κ := c / 4
  let a := κ / Real.sqrt (8 * A.shapeConstant * Real.sqrt 2)
  have hshape := A.shapeConstant_pos
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, a, 3 * (K * M), hκ, by dsimp [a]; positivity, by positivity, ?_⟩
  intro F z hdecay T hT y Γ Q lift hlift short t p
  let f := dressedSourceFastSpatialMatrixElement F z
  let τ := (torusFirstStepOrientationCharacter y)⁻¹
  let R := (T.scale : ℝ) / (24 * A.shapeConstant * Real.sqrt 2)
  let e := Real.exp (-a * Real.sqrt (T.scale : ℝ))
  let W (q : Q) := Real.exp (κ * Real.sqrt (finiteVolumeJetDistance Γ q))
  have hτ (x : HexCoord) : ‖τ x‖ = 1 :=
    torusFirstStepOrientationCharacter_norm y (-x)
  have hR : 0 < R := by dsimp [R]; positivity
  have ht (b q : Q) : t b q = infraredTorusImageCovariance Γ τ f (lift q) := by
    dsimp only [t]
    rw [hmsosSampledUVSiteCovariance_eq_localImage T y F z b (b + q) (lift q)
      (by rw [hlift, add_comm b, add_sub_cancel_right])]
    rw [infraredTorusImageCovariance_eq_image_sum]
    rfl
  obtain ⟨hs, hm⟩ := hmass 1 M one_pos le_rfl hM.le f
    (by simpa only [one_mul] using hdecay)
  have hs' : Summable (fun x => Real.exp
      ((c / 2) * Real.sqrt (momentumNorm (x.1, x.2))) * ‖f x‖) := by
    simpa only [one_mul] using hs
  have hm' : (∑' x, Real.exp ((c / 2) * Real.sqrt (momentumNorm (x.1, x.2))) * ‖f x‖) ≤ K * M := by
    simpa only [infraredWeightedL1, one_mul, one_pow, div_one] using hm
  have hdom {d : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c / 2) (x : HexCoord) :
      ‖f x‖ * jetKernelOneStepLineWeight d 1 x ≤
        Real.exp ((c / 2) * Real.sqrt (momentumNorm (x.1, x.2))) * ‖f x‖ := by
    rw [mul_comm ‖f x‖, jetKernelOneStepLineWeight, one_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (momentumProductNorm_le
      (rgIntegerDisplacement x))) hd).trans
        (mul_le_mul_of_nonneg_right hdc (Real.sqrt_nonneg _))
  have hw {d : ℝ} (hd : 0 ≤ d) (hdc : d ≤ c / 2) :
      Summable (fun x => ‖f x‖ * jetKernelOneStepLineWeight d 1 x) ∧
      (∑' x, ‖f x‖ * jetKernelOneStepLineWeight d 1 x) ≤ K * M := by
    have hs'' := hs'.of_nonneg_of_le (fun x => by unfold jetKernelOneStepLineWeight; positivity)
      (hdom hd hdc)
    exact ⟨hs'', (hs''.tsum_le_tsum (hdom hd hdc) hs').trans hm'⟩
  have hwκ := hw hκ.le (by dsimp [κ]; linarith)
  have hw₂κ := hw (add_nonneg hκ.le hκ.le) (by dsimp [κ]; linarith :
    κ + κ ≤ c / 2)
  have htMass : (∑ q, ‖t 0 q‖ * W q) ≤ K * M := by
    let fτ (x : HexCoord) := τ x * f x
    have hnorm (x : HexCoord) : ‖fτ x‖ = ‖f x‖ := by simp [fτ, hτ]
    have hsτ : Summable (fun x => ‖fτ x‖ * jetKernelOneStepLineWeight κ 1 x) := by
      simpa only [hnorm] using hwκ.1
    have hbound := finiteVolumeJet_periodization_line_le Γ (1 : AddChar HexCoord ℂ)
      (by simp) fτ κ 1 hκ.le zero_le_one hsτ
    simp only [AddChar.one_apply, one_mul, hnorm] at hbound
    have hnormT (q : Q) :
        ‖t 0 q‖ = ‖infraredTwistedPeriodization Γ (fun _ => 1) fτ q‖ := by
      rw [ht, infraredTorusImageCovariance, hlift, norm_mul, norm_inv, hτ, inv_one, one_mul]
    simp_rw [hnormT]
    exact (by simpa only [W, one_mul] using hbound :
      (∑ q, ‖infraredTwistedPeriodization Γ (fun _ => 1) fτ q‖ * W q) ≤ _).trans hwκ.2
  have hpMass : (∑ q, ‖p q‖ * W q) ≤ K * M := by
    let g (x : HexCoord) := ‖f x‖ * jetKernelOneStepLineWeight κ 1 x
    have hinj : Function.Injective lift := by
      intro q q' h
      rw [← hlift q, ← hlift q', h]
    have hpoint (q : Q) : ‖p q‖ * W q ≤ g (lift q) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [W, jetKernelOneStepLineWeight, one_mul]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ.le
      apply Real.sqrt_le_sqrt
      simpa only [hlift q] using finiteVolumeJetDistance_le_lift Γ (lift q)
    refine (Finset.sum_le_sum (fun q _ => hpoint q)).trans ?_
    have hb := (hwκ.1.comp_injective hinj).tsum_le_tsum_of_inj lift hinj
      (fun x _ => by dsimp [g, jetKernelOneStepLineWeight]; positivity) (fun _ => le_rfl) hwκ.1
    rw [tsum_fintype] at hb
    exact hb.trans hwκ.2
  have hfar (q : Q) (hq : short q) (γ : Γ) (hγ : γ ≠ 0) :
      3 * R ≤ ‖rgIntegerDisplacement (lift q + γ.val)‖ := by
    have hp := sampledUV_period_productNorm_lower A hT γ hγ
    have hR' : (T.scale : ℝ) / (6 * A.shapeConstant * Real.sqrt 2) = 4 * R := by
      dsimp [R]
      ring
    rw [hR'] at hp
    have hadd : rgIntegerDisplacement (lift q + γ.val) =
        rgIntegerDisplacement (lift q) + rgIntegerDisplacement γ.val := by
      ext <;> simp [rgIntegerDisplacement, Int.cast_add]
    have h := norm_sub_le (rgIntegerDisplacement (lift q + γ.val))
      (rgIntegerDisplacement (lift q))
    rw [hadd, add_sub_cancel_left, ← hadd] at h
    have hq' : ‖rgIntegerDisplacement (lift q)‖ ≤ R := hq
    linarith
  have hd := finiteVolumeBBF_shortImage_weighted_line_le Γ τ hτ f lift hlift short
    κ κ 1 (3 * R) hκ.le hκ.le zero_le_one
    (fun q hq => ((show ‖rgIntegerDisplacement (lift q)‖ ≤ R from hq)).trans_lt (by linarith))
    hfar hw₂κ.1
  have heq : Real.exp (-κ * Real.sqrt (1 * (3 * R))) = e := by
    dsimp only [e]
    rw [one_mul, show 3 * R = (T.scale : ℝ) / (8 * A.shapeConstant * Real.sqrt 2) by
      dsimp [R]
      ring, Real.sqrt_div (by positivity)]
    congr 1
    dsimp [a]
    ring
  rw [heq] at hd
  have hdMass : (∑ q, (if short q then ‖t 0 q - p q‖ else 0) * W q) ≤ e * (K * M) := by
    simp_rw [ht]
    exact (by simpa only [W, one_mul, p] using hd :
      (∑ q, (if short q then ‖infraredTorusImageCovariance Γ τ f (lift q) - p q‖ else 0) *
        W q) ≤ _).trans (mul_le_mul_of_nonneg_left hw₂κ.2 (Real.exp_pos _).le)
  obtain ⟨B, hB, hmark, hbound⟩ := finiteVolumeBBF_common_line_mass p (t 0) short W
    e (K * M) (K * M) (K * M) (Real.exp_pos _) hpMass htMass hdMass
  have hroot (b q : Q) : t b q = t 0 q := (ht b q).trans (ht 0 q).symm
  refine ⟨B, fun b q => ?_, fun b q hq => ?_, hbound.trans_eq (by ring)⟩
  · rw [hroot]
    exact (hB q).symm
  · rw [hroot]
    exact hmark q hq

/-- The common line mass is available for a moving UV family from its
uniform planar decay. The majorant on the quotient is shared by every
black site, and every twist satisfies the estimate, including twists
with vanishing slow eigenvalues (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSiteCovariance_commonLineMass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (F : DressedDispersionSourceFastFamily) :
    ∃ κ a C : ℝ, 0 < κ ∧ 0 < a ∧ 0 < C ∧
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape), T ∈ A.tori → ∀ y : Fin 3 → ℂ,
        let Γ := torusFirstStepModePeriodLattice T
        let Q := HexCoord ⧸ Γ
        ∀ (lift : Q → HexCoord), (∀ q, (lift q : Q) = q) →
        let short (q : Q) := ‖rgIntegerDisplacement (lift q)‖ ≤
          (T.scale : ℝ) / (24 * A.shapeConstant * Real.sqrt 2)
        let t (b q : Q) := (torusFirstStepOrientationCharacter y (lift q) *
            (torusFirstStepModeGauge y)⁻¹) *
          hmsosSampledUVSiteCovariance T y (sourceFastSetup F z)
            (torusFirstStepBlackModeIndex T b) (torusFirstStepWhiteModeIndex T (b + q))
        let p (q : Q) := dressedSourceFastSpatialMatrixElement F z (lift q)
        ∃ B : Q → ℝ,
          (∀ b q, ‖t b q‖ ≤ B q ∧ ‖p q‖ ≤ B q) ∧
          (∀ b q, short q → ‖t b q - p q‖ ≤
            Real.exp (-a * Real.sqrt (T.scale : ℝ)) * B q) ∧
          (∑ q, B q * Real.exp (κ * Real.sqrt (finiteVolumeJetDistance Γ q))) ≤ C := by
  obtain ⟨M, c, hM, hc, hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨κ, a, C, hκ, ha, hC, hline⟩ :=
    hmsosSampledUVSiteCovariance_commonLineMass_of_uniformSpatialDecay A M c hM hc
  exact ⟨κ, a, C, hκ, ha, hC, fun z => hline F z (hdecay z)⟩

end TiltedIsing.Impl.Transfer
end
