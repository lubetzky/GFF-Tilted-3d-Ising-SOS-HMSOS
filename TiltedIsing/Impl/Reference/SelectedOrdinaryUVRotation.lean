-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import all TiltedIsing.Impl.Reference.SelectedOrdinaryRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinarySlopeSymmetry
public import TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import all TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRestart
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.SelectedOrdinaryModePhase
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.C3QuarticBareReadout
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticCancellation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import Mathlib.Tactic

/-! # Quarter-turn symmetry at the native UV endpoint -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped Topology

private theorem nativePotential_fourier_quarterTurn (v : GMT20NativePotential) (q : ℝ × ℝ) :
    v.fourier (-q.2,q.1) = v.fourier q := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))
  have he : MeasurePreserving e volume volume :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap
  unfold GMT20NativePotential.fourier
  rw [← he.integral_comp e.measurableEmbedding (fun x =>
    (v.toFun x : ℂ) * Complex.exp (-Complex.I * (dot (-q.2,q.1) x : ℂ)))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hv : v.toFun (e x) = v.toFun x := by
    apply v.radial
    change planeNorm (-x.2,x.1) = planeNorm x
    simp [planeNorm, add_comm]
  have hd : dot (-q.2,q.1) (e x) = dot q x := by
    change (-q.2) * (-x.2) + q.1 * x.1 = q.1 * x.1 + q.2 * x.2
    ring
  simp only [hv, hd]

private theorem nativeUVCutoff_quarterTurn (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    profile.cutoff P L N (nativeQuarterTurn n) = profile.cutoff P L N n := by
  simp only [GMT20NativeUVProfile.cutoff, P.chartInv_modeMomentum, nativeQuarterTurn_planeNorm]

private theorem nativeUVVertex_quarterTurn (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) {L : ℝ} (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
    nativeQuarterTurnAction hb hL (gmt20NativeUVVertex P profile v g L N) =
      gmt20NativeUVVertex P profile v g L N := by
  classical
  intro b hb
  let e := nativeQuarterTurnPerm
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :=
    if profile.cutoff P L N n = 0 then 0 else phiMode b L p n w
  let f (a d k : ℤ × ℤ) := v.fourier (adaptedMode L a - adaptedMode L d) •
    (F true a 1 * F false d 1 * F true k (-1) * F false (a-d+k) (-1))
  let S := irModes b L
  have hF (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      nativeQuarterTurnAction hb hL (F p n w) =
        (if p then Complex.I * ((w : ℤ) : ℂ) else 1) • F p (e n) w := by
    simp only [F, e, nativeQuarterTurnPerm_apply, nativeUVCutoff_quarterTurn]
    by_cases h : profile.cutoff P L N n = 0
    · simp only [h, ite_true, map_zero, smul_zero]
    · simpa only [h, ite_false, nativeQuarterTurnAction, Equiv.refl_apply, nativeQuarterTurnPerm_apply] using
        nativeMomentumAction_phiMode nativeQuarterTurnPerm (nativeQuarterTurn_mem_irModes hb hL)
          (Equiv.refl ℤˣ) (fun w => Complex.I * ((w : ℤ) : ℂ)) p n w
  have hbalance (a d k : ℤ × ℤ) : e (a-d+k) = e a-e d+e k := by
    apply Prod.ext <;> simp [e, nativeQuarterTurnPerm_apply, nativeQuarterTurn] <;> ring
  have htransfer (a d : ℤ × ℤ) :
      v.fourier (adaptedMode L (e a) - adaptedMode L (e d)) =
        v.fourier (adaptedMode L a - adaptedMode L d) := by
    rw [show adaptedMode L (e a) - adaptedMode L (e d) =
        (-((adaptedMode L a - adaptedMode L d).2), (adaptedMode L a - adaptedMode L d).1) by
      simp only [e, nativeQuarterTurnPerm_apply, adaptedMode_nativeQuarterTurn]
      ext <;> simp <;> ring, nativePotential_fourier_quarterTurn]
  have hf (a d k : ℤ × ℤ) : nativeQuarterTurnAction hb hL (f a d k) =
      f (e a) (e d) (e k) := by
    simp only [f, map_smul, map_mul, hF, Bool.false_eq_true, ite_true, ite_false,
      one_smul, smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hbalance, htransfer]
    norm_num [Complex.I_mul_I]
  change nativeQuarterTurnAction hb hL ((g / (L : ℂ)^6) •
    ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, f a d k) = _
  simp only [map_smul, map_sum, hf]
  apply congrArg ((g / (L : ℂ)^6) • ·)
  have hm := nativeQuarterTurn_mem_irModes hb hL
  rw [sum_irModes_perm e hm (fun a => ∑ d ∈ S, ∑ k ∈ S, f a (e d) (e k))]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_irModes_perm e hm (fun d => ∑ k ∈ S, f a d (e k))]
  apply Finset.sum_congr rfl
  intro d _
  exact sum_irModes_perm e hm (f a d)

private theorem nativeUVCovariance_quarterTurn (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) (c : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
    ∀ a : Fin (irDim b L),
      let w := ((irEquiv b L).symm a).2
      (Complex.I * ((w : ℤ) : ℂ)) * gmt20NativeUVCovariance P profile c L N
        (nativeMomentumPerm nativeQuarterTurnPerm (nativeQuarterTurn_mem_irModes hb hL)
          (Equiv.refl ℤˣ) a) = gmt20NativeUVCovariance P profile c L N a := by
  intro b hb a
  obtain ⟨⟨⟨n, hn⟩, w⟩, rfl⟩ := (irEquiv b L).surjective a
  have hp : Complex.I * ((w : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or w with rfl | rfl <;> simp
  change (Complex.I * ((((irEquiv b L).symm (irEquiv b L (⟨n,hn⟩,w))).2 : ℤ) : ℂ)) *
      gmt20NativeUVCovariance P profile c L N
        (nativeMomentumPerm nativeQuarterTurnPerm (nativeQuarterTurn_mem_irModes hb hL)
          (Equiv.refl ℤˣ) (irEquiv b L (⟨n,hn⟩,w))) =
      gmt20NativeUVCovariance P profile c L N (irEquiv b L (⟨n,hn⟩,w))
  rw [Equiv.symm_apply_apply, nativeMomentumPerm_apply nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes hb hL) (Equiv.refl ℤˣ) n hn w]
  dsimp only [b] at hn ⊢
  simp only [gmt20NativeUVCovariance, Equiv.symm_apply_apply, Equiv.refl_apply,
    nativeQuarterTurnPerm_apply, nativeUVCutoff_quarterTurn, irCutoff,
    nativeQuarterTurn_planeNorm, native_dispersion_nativeQuarterTurn]
  rw [div_mul_eq_div_div_swap, mul_comm (Complex.I * ((w : ℤ) : ℂ)), div_mul_cancel₀ _ hp]

private theorem nativeRestrictModes_momentumAction {b c L : ℝ}
    (hc : 0 < c) (hbc : c ≤ b) (hL : 0 < L) (u : Equiv.Perm (ℤ × ℤ))
    (huC : ∀ n, u n ∈ irModes c L ↔ n ∈ irModes c L)
    (huB : ∀ n, u n ∈ irModes b L ↔ n ∈ irModes b L)
    (χ : Equiv.Perm ℤˣ) (phase : ℤˣ → ℂ) (X : Alg (irDim b L)) :
    nativeMomentumAction u huC χ phase (gmt20NativeRestrictModes b c L X) =
      gmt20NativeRestrictModes b c L (nativeMomentumAction u huB χ phase X) := by
  classical
  have hb := hc.trans_le hbc
  have hsub : irModes c L ⊆ irModes b L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hbc.trans (le_planeNorm_of_not_mem_irModes hb hL hm)))
      (Finset.mem_filter.mp hn).2
  change ((nativeMomentumAction u huC χ phase).comp (gmt20NativeRestrictModes b c L)) X =
    ((gmt20NativeRestrictModes b c L).comp (nativeMomentumAction u huB χ phase)) X
  apply DFunLike.congr_fun
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (4 * irDim b L))).ext
  intro k
  rw [← single_eq_basisFun]
  change nativeMomentumAction u huC χ phase (gmt20NativeRestrictModes b c L (gen k)) =
    gmt20NativeRestrictModes b c L (nativeMomentumAction u huB χ phase (gen k))
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi k
  · let mode := (irEquiv b L).symm a
    have he : phiMode b L p mode.1.val mode.2 = gen (phiIdx a p) := by
      rw [phiMode, dite_eq_left mode.1.property]
      change gen (phiIdx ((irEquiv b L) mode) p) = _
      rw [show irEquiv b L mode = a from (irEquiv b L).apply_symm_apply a]
    rw [← he, restrictModes_phiMode b c L hsub]
    rw [nativeMomentumAction_phiMode u huC, nativeMomentumAction_phiMode u huB,
      map_smul, restrictModes_phiMode b c L hsub]
  · rw [nativeRestrictModes_xi, map_zero]
    change 0 = gmt20NativeRestrictModes b c L
      (phasedModeMap _ _ (gen (fieldIndex (true,a,p))))
    rw [phasedModeMap_gen, map_smul]
    change 0 = _ • gmt20NativeRestrictModes b c L (gen (xiIdx _ p))
    rw [nativeRestrictModes_xi, smul_zero]

private theorem nativeRestrictModes_quarterTurn {b c L : ℝ}
    (hc : 0 < c) (hbc : c ≤ b) (hL : 0 < L) (X : Alg (irDim b L)) :
    nativeQuarterTurnAction hc hL (gmt20NativeRestrictModes b c L X) =
      gmt20NativeRestrictModes b c L (nativeQuarterTurnAction (hc.trans_le hbc) hL X) :=
  nativeRestrictModes_momentumAction hc hbc hL nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes hc hL) (nativeQuarterTurn_mem_irModes (hc.trans_le hbc) hL)
    (Equiv.refl ℤˣ) (fun w => Complex.I * ((w : ℤ) : ℂ)) X

/-- The quarter-turn and its chiral phase preserve the actual normalized
finite UV logarithm, including restriction to the retained carrier. -/
theorem nativeUVLog_quarterTurn (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) (N : ℤ)
    (hb : c ≤ gmt20NativeUVRadius N) :
    let W := logNormalized (gmt20NativeUVWeight P profile c v g L N)
    nativeQuarterTurnAction hc hL W = W := by
  intro W
  have hact {t : ℝ} (ht : 0 < t) :
      phasedModeMap (nativeMomentumPerm nativeQuarterTurnPerm (nativeQuarterTurn_mem_irModes ht hL)
        (Equiv.refl ℤˣ)) (fun a => Complex.I * ((((irEquiv t L).symm a).2 : ℤ) : ℂ)) =
      nativeQuarterTurnAction ht hL := rfl
  simp only [W, nativeQuarterTurnAction, nativeMomentumAction, phasedModeMap_logNormalized]
  rw [hact hc, gmt20NativeUVWeight, nativeRestrictModes_quarterTurn hc hb hL]
  simp only [nativeQuarterTurnAction, nativeMomentumAction,
    phasedModeMap_partialWick _ _ _ (nativeUVCovariance_quarterTurn P profile c hL N),
    expTrunc, map_sum, map_smul, map_pow, phasedModeMap_substitute]
  rw [hact (hc.trans_le hb), nativeUVVertex_quarterTurn P profile v g hL N]

/-- The selected UV restart and every later actual native potential are
quarter-turn invariant on one complex disc and at every admissible period. -/
theorem nativeSelectedPotential_quarterTurn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L →
        ∀ j, let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L
        nativeQuarterTurnAction (by
          have h := (packet7C3_selectedTopCarrier D).1
          linarith only [h]) hL V = V := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Icc l (1 / 2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨γ,hγ,H⟩ := nativeOrdinaryUVRestart_coord_tendsto_and_hasSum_on_compact K isCompact_Icc hpos
  have hs : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨γ * s.val^2, mul_pos hγ hs, ?_⟩
  intro i g hg D Q c L hL hSide j
  have hcK : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hc : 0 < c := by
    have h : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
    linarith only [h]
  have hg' : ‖g / (Q.discriminant : ℂ)‖ < γ :=
    (norm_selected_div_discriminant_le P i g).trans_lt ((div_lt_iff₀ hs).mpr hg)
  let V := gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L
  let Z (N : ℤ) := logNormalized (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N)
  have hInv : nativeQuarterTurnAction hc hL V = V :=
    algHom_invariant_of_coord_tendsto (nativeQuarterTurnAction hc hL) V Z
      (fun S => (H D hcK L hL hSide g hg' S).1)
      ((eventually_le_nativeUVRadius c).mono fun N hN =>
        nativeUVLog_quarterTurn Q packet7C3UVProfile hc hL packet7Gaussian g N hN)
  exact nativePotential_quarterTurn_of_restart Q packet7C3UVProfile hc hL packet7Gaussian g hInv j

/-- On one selected complex disc, the actual prepared plus-chirality
gradient tends to zero at the restart and the first receiving shell. -/
theorem selectedNativeFirstTwoInputs_preparedGradPlus_tendsto_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ j ≤ 1, let z := nativeStepRatio D g j
        Tendsto (fun L : ℝ => (finiteLocalValues c L (gmt20NativeShellInput Q c L z
          (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L))).grad 1)
          atTop (𝓝 (0, 0)) := by
  obtain ⟨dR, hdR, HR⟩ := nativeSelectedPotential_quarterTurn P
  obtain ⟨d₀, hd₀, H₀⟩ := selectedNativeInitialShellInput_kinetic_tendsto_zero P
  obtain ⟨d₁, hd₁, H₁⟩ := selectedNativeFirstSuccessor_preparedGradTwo_tendsto_zero P
  refine ⟨min dR (min d₀ d₁), lt_min hdR (lt_min hd₀ hd₁), ?_⟩
  intro i g hg D Q c j hj z
  have hgR := hg.trans_le (min_le_left _ _)
  have hg₀ := hg.trans_le ((min_le_right dR (min d₀ d₁)).trans (min_le_left _ _))
  have hg₁ := hg.trans_le ((min_le_right dR (min d₀ d₁)).trans (min_le_right _ _))
  let G (L : ℝ) := (finiteLocalValues c L (gmt20NativeShellInput Q c L z
    (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L))).grad 1
  have h₂ : Tendsto (fun L => (G L).2) atTop (𝓝 0) := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · simpa only [G, z, gmt20NativePotential.eq_1, nativeKineticTestTwo_eq_grad] using H₀ i g hg₀
    · exact H₁ i g hg₁
  have hc : 0 < c := by
    have h : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
    linarith only [h]
  have hhalf : 0 < c/2 := half_pos hc
  have hv : ∀ᶠ L in atTop, -Complex.I * (G L).2 = (G L).1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (c/2)⁻¹,
      eventually_ge_atTop (2 * Real.pi / c)] with L hL hside hsize
    have hside' : 1 ≤ (c/2)*L := by rwa [← div_le_iff₀' hhalf, one_div]
    have hUV := HR i g hgR L hL hside' 0
    simpa only [G, Units.val_one, Int.cast_one, mul_one] using
      (nativePotential_preparedGrad_fst_of_quarterTurn_restart Q packet7C3UVProfile hc hL hsize
        packet7Gaussian g hUV j z 1).symm
  have h₁ : Tendsto (fun L => (G L).1) atTop (𝓝 0) := by
    simpa only [mul_zero] using (h₂.const_mul (-Complex.I)).congr' hv
  exact h₁.prodMk_nhds h₂

end TiltedIsing.Impl.Reference.Packet7R1
