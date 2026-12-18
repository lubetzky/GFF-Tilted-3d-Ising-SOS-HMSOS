-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalInversion
public import TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRestart
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import all TiltedIsing.Impl.Reference.C3QuarticBareReadout
import Mathlib.Tactic

/-! # Cancellation of the native ordinary constant quadratic jet

Central inversion negates one field in each slow pair and preserves both
the full quartic interaction and the scalar kinetic subtraction.
-/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

private theorem nativeUVCutoff_invert (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    χ.cutoff P L N (invertAntiperiodic n) = χ.cutoff P L N n := by
  simp only [GMT20NativeUVProfile.cutoff, P.chartInv_modeMomentum,
    adaptedMode_invertAntiperiodic, planeNorm_neg]

private theorem nativeUVVertex_inversion (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) {L : ℝ} (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    signedModeMap (irModeInversion (show 0 < b by unfold b gmt20NativeUVRadius; positivity) hL)
      (gmt20NativeUVVertex P χ v g L N) = gmt20NativeUVVertex P χ v g L N := by
  classical
  intro b
  have hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
  let e := invertAntiperiodic
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :=
    if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
  let f (a d k : ℤ × ℤ) := v.fourier (adaptedMode L a - adaptedMode L d) •
    (F true a 1 * F false d 1 * F true k (-1) * F false (a-d+k) (-1))
  let S := irModes b L
  have hF (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      signedModeMap (irModeInversion hb hL) (F p n w) =
        (if p then (-1 : ℂ) else 1) • F p (e n) w := by
    simp only [F, e, nativeUVCutoff_invert]
    by_cases h : χ.cutoff P L N n = 0
    · simp only [h, ite_true, map_zero, smul_zero]
    · simpa only [h, ite_false] using signedModeMap_phiMode hb hL p n w
  have hbalance (a d k : ℤ × ℤ) : e (a-d+k) = e a-e d+e k := by
    apply Prod.ext <;> simp [e, invertAntiperiodic] <;> ring
  have hf (a d k : ℤ × ℤ) : signedModeMap (irModeInversion hb hL) (f a d k) =
      f (e a) (e d) (e k) := by
    simp only [f, map_smul, map_mul, hF, Bool.false_eq_true, ite_true, ite_false,
      one_smul, neg_smul, neg_mul, mul_neg, neg_neg, hbalance]
    rw [show adaptedMode L (e a) - adaptedMode L (e d) = -(adaptedMode L a - adaptedMode L d) by
      simp only [e, adaptedMode_invertAntiperiodic, neg_sub_neg, neg_sub], nativePotential_fourier_neg]
  change signedModeMap (irModeInversion hb hL) ((g / (L : ℂ)^6) •
    ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, f a d k) = _
  simp only [map_smul, map_sum, hf]
  change (g / (L : ℂ)^6) • (∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, f (e a) (e d) (e k)) =
    (g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, f a d k
  apply congrArg ((g / (L : ℂ)^6) • ·)
  rw [sum_irModes_invertAntiperiodic hb hL (fun a => ∑ d ∈ S, ∑ k ∈ S, f a (e d) (e k))]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_irModes_invertAntiperiodic hb hL (fun d => ∑ k ∈ S, f a d (e k))]
  apply Finset.sum_congr rfl
  intro d _
  exact sum_irModes_invertAntiperiodic hb hL (f a d)

private theorem nativeUVCovariance_inversion (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    ∀ i : Fin (irDim b L),
      gmt20NativeUVCovariance P χ c L N
        (irModeInversion (show 0 < b by unfold b gmt20NativeUVRadius; positivity) hL i) =
        -gmt20NativeUVCovariance P χ c L N i := by
  intro b i
  let a := (irEquiv b L).symm i
  have hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
  have he : (irEquiv b L).symm (irModeInversion hb hL i) =
      (⟨invertAntiperiodic a.1.1, invertAntiperiodic_mem_irModes b hb hL a.1.2⟩, a.2) := by
    simp [irModeInversion, a]
  change (L : ℂ)^2 * ((χ.cutoff P L N ((irEquiv b L).symm (irModeInversion hb hL i)).1.val -
    P.irCutoff c 0 (adaptedMode L ((irEquiv b L).symm (irModeInversion hb hL i)).1.val) : ℝ) : ℂ) /
      P.dispersion ((irEquiv b L).symm (irModeInversion hb hL i)).2
        (P.modeMomentum L ((irEquiv b L).symm (irModeInversion hb hL i)).1.val) =
    -((L : ℂ)^2 * ((χ.cutoff P L N a.1.val - P.irCutoff c 0 (adaptedMode L a.1.val) : ℝ) : ℂ) /
      P.dispersion a.2 (P.modeMomentum L a.1.val))
  rw [he]
  simp only [nativeUVCutoff_invert]
  have hd : P.dispersion a.2 (P.modeMomentum L (invertAntiperiodic a.1.1)) =
      -P.dispersion a.2 (P.modeMomentum L a.1.1) := by
    simp only [modeMomentum, adaptedMode_invertAntiperiodic, dispersion_chart,
      Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg]
    ring
  rw [hd, div_neg]
  simp only [irCutoff, adaptedMode_invertAntiperiodic, planeNorm_neg]

/-- Central inversion preserves the actual native prepared input, including the
kinetic subtraction and the single field division. -/
theorem nativeShellInput_inversion_of_invariant (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (z : ℂ) (V : Alg (irDim c L))
    (hV : signedModeMap (irModeInversion hc hL) V = V) :
    signedModeMap (irModeInversion hc hL) (gmt20NativeShellInput P c L z V) =
      gmt20NativeShellInput P c L z V := by
  simp only [gmt20NativeShellInput, signedModeMap_rescaleEven, map_sub, hV]
  rw [show (fun _ : ℤˣ => (0 : ℂ)) = 0 from rfl, signedModeMap_localQuadratic hc hL]

/-- The actual native recursion preserves central inversion from any depth at
which the incoming finite potential is invariant. -/
theorem nativePotential_inversion_succ_of_invariant (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) (j : ℕ)
    (hV : signedModeMap (irModeInversion hc hL) (gmt20NativePotential P χ c v g j L) =
      gmt20NativePotential P χ c v g j L) :
    signedModeMap (irModeInversion hc hL) (gmt20NativePotential P χ c v g (j+1) L) =
      gmt20NativePotential P χ c v g (j+1) L := by
  simp only [gmt20NativePotential.eq_2]
  simp only [signedModeMap_logNormalized,
    signedModeMap_partialWick _ _ (P.shellCovariance_irModeInversion hc hL _ _),
    expTrunc, map_sum, map_smul, map_pow, signedModeMap_substitute,
    nativeShellInput_inversion_of_invariant P hc hL _ _ hV]

private theorem nativeRestrictModes_xi {b L : ℝ} (c : ℝ) (a : Fin (irDim b L)) (p : Bool) :
    gmt20NativeRestrictModes b c L (gen (xiIdx a p)) = 0 := by
  classical
  unfold gmt20NativeRestrictModes gen
  rw [ExteriorAlgebra.map_apply_ι, single_eq_basisFun, Module.Basis.constr_basis]
  have ha : ¬ (xiIdx a p).val < 2 * irDim b L := by
    change ¬ 2 * irDim b L + 2 * a.val + (if p then 1 else 0) < 2 * irDim b L
    omega
  rw [dite_eq_right ha, map_zero]

private theorem nativeRestrictModes_inversion {b c L : ℝ}
    (hc : 0 < c) (hbc : c ≤ b) (hL : 0 < L) (X : Alg (irDim b L)) :
    signedModeMap (irModeInversion hc hL) (gmt20NativeRestrictModes b c L X) =
      gmt20NativeRestrictModes b c L
        (signedModeMap (irModeInversion (hc.trans_le hbc) hL) X) := by
  classical
  have hb := hc.trans_le hbc
  have hsub : irModes c L ⊆ irModes b L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hbc.trans (le_planeNorm_of_not_mem_irModes hb hL hm)))
      (Finset.mem_filter.mp hn).2
  change ((signedModeMap (irModeInversion hc hL)).comp (gmt20NativeRestrictModes b c L)) X =
    ((gmt20NativeRestrictModes b c L).comp (signedModeMap (irModeInversion hb hL))) X
  apply DFunLike.congr_fun
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (4 * irDim b L))).ext
  intro k
  rw [← single_eq_basisFun]
  change signedModeMap (irModeInversion hc hL) (gmt20NativeRestrictModes b c L (gen k)) =
    gmt20NativeRestrictModes b c L (signedModeMap (irModeInversion hb hL) (gen k))
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi k
  · let u := (irEquiv b L).symm a
    have he : phiMode b L p u.1.val u.2 = gen (phiIdx a p) := by
      rw [phiMode, dite_eq_left u.1.property]
      change gen (phiIdx ((irEquiv b L) u) p) = _
      rw [show irEquiv b L u = a from (irEquiv b L).apply_symm_apply a]
    rw [← he, restrictModes_phiMode b c L hsub, signedModeMap_phiMode hc hL,
      signedModeMap_phiMode hb hL, map_smul, restrictModes_phiMode b c L hsub]
  · rw [nativeRestrictModes_xi, map_zero]
    change 0 = gmt20NativeRestrictModes b c L
      (signedModeMap (irModeInversion hb hL) (gen (fieldIndex (true,a,p))))
    rw [signedModeMap_gen, map_smul]
    change 0 = _ • gmt20NativeRestrictModes b c L (gen (xiIdx (irModeInversion hb hL a) p))
    rw [nativeRestrictModes_xi, smul_zero]

/-- Inversion holds for the normalized finite UV logarithm on its actual
retained carrier, once the outer radius encloses that carrier. -/
theorem nativeUVLog_inversion (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) (N : ℤ)
    (hb : c ≤ gmt20NativeUVRadius N) :
    let W := logNormalized (gmt20NativeUVWeight P χ c v g L N)
    signedModeMap (irModeInversion hc hL) W = W := by
  intro W
  change signedModeMap (irModeInversion hc hL)
    (logNormalized (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (partialWick _ (expTrunc (substitute _))))) = _
  simp only [W, gmt20NativeUVWeight, signedModeMap_logNormalized,
    nativeRestrictModes_inversion hc hb hL,
    signedModeMap_partialWick _ _ (nativeUVCovariance_inversion P χ c hL N),
    expTrunc, map_sum, map_smul, map_pow, signedModeMap_substitute,
    nativeUVVertex_inversion P χ v g hL N]

private theorem algHom_invariant_of_coord_tendsto {m : ℕ}
    (F : Alg m →ₐ[ℂ] Alg m) (V : Alg m) (W : ℤ → Alg m)
    (hV : ∀ S, Tendsto (fun N => (basis m).coord S (W N)) atTop (𝓝 ((basis m).coord S V)))
    (hInv : ∀ᶠ N in atTop, F (W N) = W N) : F V = V := by
  classical
  apply (basis m).repr.injective
  ext S
  change (basis m).coord S (F V) = (basis m).coord S V
  let f := ((basis m).coord S).comp F.toLinearMap
  have hsum (Y : Alg m) :
      (∑ U, (basis m).coord U Y * f (basis m U)) = f Y := by
    calc
      _ = f (∑ U, (basis m).repr Y U • basis m U) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro U _
        exact (map_smul f ((basis m).repr Y U) (basis m U)).symm
      _ = _ := congrArg f ((basis m).sum_repr Y)
  have hf : Tendsto (fun N => f (W N)) atTop (𝓝 (f V)) := by
    simpa only [hsum] using
      (tendsto_finsetSum Finset.univ (fun U _ => (hV U).mul_const (f (basis m U))))
  refine tendsto_nhds_unique hf ((hV S).congr' ?_)
  filter_upwards [hInv] with N hN
  change (basis m).coord S (W N) = (basis m).coord S (F (W N))
  rw [hN]

private theorem eventually_le_nativeUVRadius (c : ℝ) :
    ∀ᶠ N : ℤ in atTop, c ≤ gmt20NativeUVRadius N := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
  rw [← zpow_natCast] at hn
  rw [gmt20NativeUVRadius]
  exact hn.le.trans (zpow_le_zpow_right₀ (by norm_num) (hN.trans (by omega)))

private theorem nativeUVLog_eventually_invariant
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) :
    ∀ᶠ N : ℤ in atTop,
      signedModeMap (irModeInversion hc hL)
        (logNormalized (gmt20NativeUVWeight P χ c v g L N)) =
          logNormalized (gmt20NativeUVWeight P χ c v g L N) :=
  (eventually_le_nativeUVRadius c).mono (fun N hN => nativeUVLog_inversion P χ hc hL v g N hN)

/-- The constant diagonal quadratic jet of the actual finite native
potential vanishes on a common complex disc, at every receiving depth
and every period in the C.3 UV convergence regime. -/
theorem nativeSelectedPotential_nu_eq_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L →
        ∀ (j : ℕ) (w : ℤˣ),
          (finiteLocalValues c L
            (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L)).nu w = 0 := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Icc l (1 / 2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨γ,hγ,H⟩ := nativeOrdinaryUVRestart_coord_tendsto_and_hasSum_on_compact K isCompact_Icc hpos
  have hs : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨γ * s.val^2, mul_pos hγ hs, ?_⟩
  intro i g hg D Q c L hL hSide j w
  have hcK : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hcHalf : 0 < c/2 := hpos hcK
  have hc : 0 < c := by linarith only [hcHalf]
  have hg' : ‖g / (Q.discriminant : ℂ)‖ < γ :=
    (norm_selected_div_discriminant_le P i g).trans_lt ((div_lt_iff₀ hs).mpr hg)
  have hInv (k : ℕ) : signedModeMap (irModeInversion hc hL)
      (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g k L) =
        gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g k L := by
    induction k with
    | zero =>
      change signedModeMap (irModeInversion hc hL)
        (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L) = _
      let V := gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L
      let Z (N : ℤ) :=
        logNormalized (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N)
      exact algHom_invariant_of_coord_tendsto (signedModeMap (irModeInversion hc hL)) V Z
        (fun S => (H D hcK L hL hSide g hg' S).1)
        (nativeUVLog_eventually_invariant Q packet7C3UVProfile hc hL packet7Gaussian g)
    | succ k ih =>
      exact nativePotential_inversion_succ_of_invariant Q packet7C3UVProfile hc hL packet7Gaussian g k ih
  exact finiteLocalValues_nu_eq_zero_of_invariant hc hL _ (hInv j) w

/-- The thermodynamic constant quadratic jet is zero on the same
selected complex disc, at every receiving depth. -/
theorem nativeSelectedLimitLocalValues_nu_eq_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (j : ℕ) (w : ℤˣ),
        (limitLocalValues c
          (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j)).nu w = 0 := by
  obtain ⟨d, hd, H⟩ := nativeSelectedPotential_nu_eq_zero P
  refine ⟨d, hd, ?_⟩
  intro i g hg D Q c j w
  let t := c / 2
  obtain ⟨ht, _, _, _, _⟩ := packet7C3_selectedTopCarrier D
  let f (L : ℝ) := (finiteLocalValues c L
    (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L)).nu w
  have hzero : ∀ᶠ L : ℝ in atTop, (0 : ℂ) = f L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop t⁻¹] with L hL hlarge
    have hSide : 1 ≤ t*L := by
      rw [← div_le_iff₀' ht, one_div]
      exact hlarge
    exact (H i g hg L hL hSide j w).symm
  change limUnder atTop f = 0
  exact (tendsto_const_nhds.congr' hzero).limUnder_eq

end TiltedIsing.Impl.Reference.Packet7R1
