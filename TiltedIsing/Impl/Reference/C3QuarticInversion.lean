-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import all TiltedIsing.Impl.Reference.C3QuarticBareReadout
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff

/-! # Central inversion eliminates the native restart's quadratic value -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem nativeInversion_uvCovariance (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c L : ℝ) (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let f := gmt20NativeUVCovariance P χ c L N
    let hb : 0 < b := by change 0 < (2 : ℝ)^(N+1); positivity
    ∀ i, f (irModeInversion hb hL i) = -f i := by
  intro b f hb i
  let a := (irEquiv b L).symm i
  have he : (irEquiv b L).symm (irModeInversion hb hL i) =
      (⟨invertAntiperiodic a.1.val, invertAntiperiodic_mem_irModes b hb hL a.1.property⟩,a.2) := by
    simp [irModeInversion, a]
  change (L : ℂ)^2 * (↑(χ.cutoff P L N ((irEquiv b L).symm (irModeInversion hb hL i)).1.val -
    P.irCutoff c 0 (adaptedMode L ((irEquiv b L).symm (irModeInversion hb hL i)).1.val)) : ℂ) /
    P.dispersion ((irEquiv b L).symm (irModeInversion hb hL i)).2
      (P.modeMomentum L ((irEquiv b L).symm (irModeInversion hb hL i)).1.val) = -f i
  rw [he]
  have hd : P.dispersion a.2 (P.modeMomentum L (invertAntiperiodic a.1.val)) =
      -P.dispersion a.2 (P.modeMomentum L a.1.val) := by
    simp only [modeMomentum, adaptedMode_invertAntiperiodic, dispersion_chart, Prod.fst_neg, Prod.snd_neg,
      Complex.ofReal_neg]
    ring
  simp only [hd, div_neg, f, gmt20NativeUVCovariance, a, b, GMT20NativeUVProfile.cutoff,
    chartInv_modeMomentum, irCutoff, adaptedMode_invertAntiperiodic, planeNorm_neg]

private theorem nativeInversion_uvVertex (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by change 0 < (2 : ℝ)^(N+1); positivity
    signedModeMap (irModeInversion hb hL) (gmt20NativeUVVertex P χ v g L N) =
      gmt20NativeUVVertex P χ v g L N := by
  classical
  intro b hb
  let f (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
  let e := invertAntiperiodic
  have hχ (n : ℤ × ℤ) : χ.cutoff P L N (e n) = χ.cutoff P L N n := by
    simp only [e, GMT20NativeUVProfile.cutoff, chartInv_modeMomentum, adaptedMode_invertAntiperiodic,
      planeNorm_neg]
  have hf (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      signedModeMap (irModeInversion hb hL) (f p n w) =
        (if p then (-1 : ℂ) else 1) • f p (e n) w := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [f, hχ, h, ite_true, map_zero, smul_zero]
    · simp only [f, hχ, h, ite_false, e, signedModeMap_phiMode hb hL]
  have hbalance (n m k : ℤ × ℤ) : e (n-m+k) = e n - e m + e k := by
    apply Prod.ext <;> simp [e,invertAntiperiodic] <;> ring
  have hv (n m : ℤ × ℤ) :
      v.fourier (adaptedMode L (e n) - adaptedMode L (e m)) =
        v.fourier (adaptedMode L n - adaptedMode L m) := by
    simp only [e, adaptedMode_invertAntiperiodic]
    rw [show -adaptedMode L n - -adaptedMode L m = -(adaptedMode L n - adaptedMode L m) by abel,
      nativePotential_fourier_neg]
  let S := irModes b L
  let F (a d k : ℤ × ℤ) := v.fourier (adaptedMode L a - adaptedMode L d) •
    (f true a 1 * f false d 1 * f true k (-1) * f false (a-d+k) (-1))
  let q := g / (L : ℂ)^6
  change signedModeMap (irModeInversion hb hL) (q • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, F a d k) =
    q • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, F a d k
  have hF (a d k : ℤ × ℤ) :
      signedModeMap (irModeInversion hb hL) (F a d k) = F (e a) (e d) (e k) := by
    simp only [F, map_smul, map_mul, hf, Bool.false_eq_true, ite_false, ite_true, one_smul,
      neg_smul, neg_mul, mul_neg, neg_neg, hbalance, hv]
  simp only [map_smul, map_sum, hF]
  apply congrArg (q • ·)
  rw [sum_irModes_invertAntiperiodic hb hL (fun a => ∑ d ∈ S, ∑ k ∈ S, F a (e d) (e k))]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_irModes_invertAntiperiodic hb hL (fun d => ∑ k ∈ S, F a d (e k))]
  apply Finset.sum_congr rfl
  intro d _
  exact sum_irModes_invertAntiperiodic hb hL (F a d)

private theorem nativeInversion_restrict (b c L : ℝ) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (hcb : irModes c L ⊆ irModes b L) (V : Alg (irDim b L)) :
    signedModeMap (irModeInversion hc hL) (gmt20NativeRestrictModes b c L V) =
      gmt20NativeRestrictModes b c L (signedModeMap (irModeInversion hb hL) V) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (4*irDim b L))).ext
  intro i
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
  · let u := (irEquiv b L).symm a
    have hφ : ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ _) (phiIdx a p)) = phiMode b L p u.1.val u.2 := by
      rw [phiMode, dite_eq_left u.1.property, Pi.basisFun_apply]
      change phi p a = phi p (irEquiv b L u)
      rw [show irEquiv b L u = a from (irEquiv b L).apply_symm_apply a]
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hφ,
      restrictModes_phiMode b c L hcb, signedModeMap_phiMode hc hL, signedModeMap_phiMode hb hL,
      map_smul]
  · have hx (a' : Fin (irDim b L)) :
        gmt20NativeRestrictModes b c L (gen (xiIdx a' p)) = 0 := by
      rw [← packet7C3UVRetainedGenerator_map, gen, ExteriorAlgebra.map_apply_ι, packet7C3UVRetainedGenerator,
        nativeUVRestrictGen, single_eq_basisFun, Module.Basis.constr_basis, dite_eq_right]
      · exact map_zero _
      · change ¬ 2*irDim b L+2*a'.val+(if p then 1 else 0) < 2*irDim b L
        omega
    have he := signedModeMap_gen (irModeInversion hb hL) true a p
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Pi.basisFun_apply]
    change signedModeMap (irModeInversion hc hL) (gmt20NativeRestrictModes b c L (gen (xiIdx a p))) =
      gmt20NativeRestrictModes b c L (signedModeMap (irModeInversion hb hL) (gen (xiIdx a p)))
    rw [hx, map_zero]
    rw [show signedModeMap (irModeInversion hb hL) (gen (xiIdx a p)) =
      (if p then (-1 : ℂ) else 1) • gen (xiIdx (irModeInversion hb hL a) p) from he,
      map_smul, hx, smul_zero]

/-- Central inversion fixes the actual finite UV weight. The signed
field permutation accounts for the odd propagator. -/
theorem packet7C3NativeUVWeight_inversion (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (hc : 0 < c) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L) :
    signedModeMap (irModeInversion hc hL) (gmt20NativeUVWeight P χ c v g L N) =
      gmt20NativeUVWeight P χ c v g L N := by
  have hb : 0 < gmt20NativeUVRadius N := by unfold gmt20NativeUVRadius; positivity
  unfold gmt20NativeUVWeight
  rw [nativeInversion_restrict _ c L hb hc hL hcb,
    signedModeMap_partialWick _ _ (nativeInversion_uvCovariance P χ c L hL N)]
  simp only [expTrunc, map_sum, map_smul, map_pow, signedModeMap_substitute,
    nativeInversion_uvVertex P χ v g L hL N]

private theorem nativeInversion_coordinateLimit {m : ℕ} (e : Equiv.Perm (Fin m))
    (V : ℤ → Alg m) (v : Alg m)
    (hV : ∀ᶠ N in atTop, signedModeMap e (V N) = V N)
    (hLim : ∀ u, Tendsto (fun N => (basis m).coord u (V N)) atTop (𝓝 ((basis m).coord u v))) :
    signedModeMap e v = v := by
  classical
  let b := basis m
  have hLinear (l : Alg m →ₗ[ℂ] ℂ) : Tendsto (fun N => l (V N)) atTop (𝓝 (l v)) := by
    have he (X : Alg m) : l X = ∑ u, b.coord u X * l (b u) := by
      conv_lhs => rw [← b.sum_repr X]
      simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    have h : Tendsto (fun N => ∑ u, b.coord u (V N) * l (b u)) atTop
        (𝓝 (∑ u, b.coord u v * l (b u))) :=
      tendsto_finsetSum Finset.univ fun u _ => (hLim u).mul_const _
    rw [← he v] at h
    exact h.congr (fun N => (he (V N)).symm)
  apply b.ext_elem_iff.mpr
  intro u
  let f := b.coord u
  have h := hLinear (f.comp (signedModeMap e).toLinearMap)
  have hCongr : (fun N => f (V N)) =ᶠ[atTop] (fun N => (f.comp (signedModeMap e).toLinearMap) (V N)) :=
    hV.mono (fun N hN => (congrArg f hN).symm)
  exact tendsto_nhds_unique (h.congr' hCongr.symm) (hLinear f)

private theorem nativeInversion_nativeStep (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (hc : 0 < c) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (hV : signedModeMap (irModeInversion hc hL) (gmt20NativePotential P χ c v g j L) =
      gmt20NativePotential P χ c v g j L) :
    signedModeMap (irModeInversion hc hL) (gmt20NativePotential P χ c v g (j+1) L) =
      gmt20NativePotential P χ c v g (j+1) L := by
  let z := P.scalarRatio (limitLocalValues c (gmt20NativePotential P χ c v g j))
  let grad (w : ℤˣ) := (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc)
  have hK : signedModeMap (irModeInversion hc hL) (localQuadratic c L (fun _ => 0) grad) =
      localQuadratic c L (fun _ => 0) grad := signedModeMap_localQuadratic hc hL grad
  dsimp only [grad, z] at hK
  simp only [gmt20NativePotential, signedModeMap_logNormalized,
    signedModeMap_partialWick _ _ (P.shellCovariance_irModeInversion hc hL _ _),
    expTrunc, map_sum, map_smul, map_pow, signedModeMap_substitute, gmt20NativeShellInput,
    signedModeMap_rescaleEven, map_sub, hV, hK]

/-- The constant quadratic readout of the actual C.3 restart and of
every subsequent absorbed shell vanishes. Central inversion holds
before either the volume limit or convergence of the remaining jets
(§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3NativePotential_finiteLocalValues_nu_eq_zero (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L →
        ∀ (j : ℕ) (w : ℤˣ),
          (finiteLocalValues c L (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)).nu w = 0 := by
  intro P c
  obtain ⟨γ,hγ,HLim⟩ := packet7C3WardUVWeight_ordinary_coord_tendsto G
  have hs : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
  have hc : 0 < c := by linarith
  refine ⟨γ,hγ,?_⟩
  intro g hg L hL hSide j w
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
  let e := irModeInversion hc hL
  have hInv (k : ℕ) : signedModeMap e (V k L) = V k L := by
    induction k with
    | zero =>
      apply nativeInversion_coordinateLimit e
        (fun N => logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N))
      · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
        have hn' : c < (2 : ℝ)^(n : ℤ) := by simpa only [zpow_natCast] using hn
        filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
        have hRad : 0 < gmt20NativeUVRadius N := by unfold gmt20NativeUVRadius; positivity
        have hcn : c ≤ gmt20NativeUVRadius N := hn'.le.trans
          (zpow_le_zpow_right₀ (by norm_num) (by omega))
        have hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L := by
          intro a ha
          by_contra hb
          exact ((Finset.mem_filter.mp ha).2.not_ge
            (hcn.trans (le_planeNorm_of_not_mem_irModes hRad hL hb)))
        rw [signedModeMap_logNormalized,
          packet7C3NativeUVWeight_inversion P packet7C3UVProfile c hc packet7Gaussian g L hL N hcb]
      · exact HLim L hL hSide g hg
    | succ k ih => exact nativeInversion_nativeStep P packet7C3UVProfile c hc packet7Gaussian g L hL k ih
  exact finiteLocalValues_nu_eq_zero_of_invariant hc hL _ (hInv j) w

/-- The quadratic value vanishes in the actual plane readout at every
depth, so this coordinate has zero finite-to-plane defect. -/
theorem packet7C3NativePotential_limitLocalValues_nu_eq_zero (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
      ∀ (j : ℕ) (w : ℤˣ),
        (limitLocalValues c (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j)).nu w = 0 := by
  intro P c
  obtain ⟨γ,hγ,H⟩ := packet7C3NativePotential_finiteLocalValues_nu_eq_zero G
  have hs : 0 < c/2 := (packet7C3_selectedTopCarrier G).1
  refine ⟨γ,hγ,fun g hg j w => ?_⟩
  change limUnder atTop (fun L : ℝ =>
    (finiteLocalValues c L (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)).nu w) = 0
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_ge_atTop (1/(c/2))] with L hL hLarge
  have hSide : 1 ≤ (c/2)*L := by simpa only [mul_comm (c/2) L] using (div_le_iff₀ hs).mp hLarge
  exact (H g hg L hL hSide j w).symm

end TiltedIsing.Impl.Reference
