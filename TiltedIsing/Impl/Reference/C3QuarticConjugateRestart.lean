-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticConjugateVertex
public import TiltedIsing.Impl.Reference.C3NativeRun
import all TiltedIsing.Impl.Reference.C3QuarticConjugateVertex
import TiltedIsing.Impl.Reference.C3WardOrdinaryCutoff
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Conjugation of the actual UV weight and fixed-period restart -/

public section

namespace TiltedIsing.Impl.Reference

open Filter TwoBlock GMT20Parameters TiltedIsing.Impl.RG
open scoped Topology

private theorem dispersion_conjugate_reflect (P : GMT20Parameters) (L : ℝ)
    (n : ℤ × ℤ) (w : ℤˣ) :
    P.dispersion w (P.modeMomentum L (packet7C3ReflectEquiv n)) =
      -star (P.dispersion w (P.modeMomentum L n)) := by
  have h := packet7C3Dispersion_reflectMode P L n (-w)
  rw [neg_neg, packet7C3Dispersion_exchangeChirality] at h
  exact h

private theorem uvCovariance_conjugate_reflect (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c L : ℝ) (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by change 0 < (2 : ℝ)^(N+1); positivity
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hb hL) (Equiv.refl ℤˣ)
    let C := gmt20NativeUVCovariance P χ c L N
    ∀ i, C (e i) = -star (C i) := by
  intro b hb e C i
  obtain ⟨⟨n,w⟩,rfl⟩ := (irEquiv b L).surjective i
  rw [show e (irEquiv b L (n,w)) = irEquiv b L
      (⟨packet7C3ReflectEquiv n.val, (packet7C3ReflectMode_mem_irModes hb hL).2 n.property⟩,w)
    from packet7C3ModeRelabel_apply _ _ _ n w]
  simp only [C, b, gmt20NativeUVCovariance,
    Equiv.symm_apply_apply, Subtype.coe_mk, reflectUV_cutoff, irCutoff, reflect_planeNorm,
    dispersion_conjugate_reflect, div_neg, Complex.star_def, map_div₀, map_mul, map_pow,
    Complex.conj_ofReal]

private theorem uvCovariance_conjugate_exchange (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c L : ℝ) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let e := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
    let C := gmt20NativeUVCovariance P χ c L N
    ∀ i, C (e i) = -star (C i) := by
  intro b e C i
  obtain ⟨⟨n,w⟩,rfl⟩ := (irEquiv b L).surjective i
  rw [show e (irEquiv b L (n,w)) = irEquiv b L (n,-w) from
    (packet7C3ModeRelabel_apply _ _ _ n w)]
  exact packet7C3UVCovariance_exchangeChirality P χ c L N n w

private theorem uvWeight_conjugate_of_relabel
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ)
    (r : Equiv.Perm (ℤ × ℤ)) (κ : Equiv.Perm ℤˣ)
    (hb : ∀ n, r n ∈ irModes (gmt20NativeUVRadius N) L ↔ n ∈ irModes (gmt20NativeUVRadius N) L)
    (hc : ∀ n, r n ∈ irModes c L ↔ n ∈ irModes c L)
    (hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L)
    (hC : ∀ i, gmt20NativeUVCovariance P χ c L N (packet7C3ModeRelabel r hb κ i) =
      -star (gmt20NativeUVCovariance P χ c L N i))
    (hV : packet7C3ConjugateModes (packet7C3ModeRelabel r hb κ)
        (gmt20NativeUVVertex P χ v g L N) = gmt20NativeUVVertex P χ v (star g) L N) :
    packet7C3ConjugateModes (packet7C3ModeRelabel r hc κ) (gmt20NativeUVWeight P χ c v g L N) =
      gmt20NativeUVWeight P χ c v (star g) L N := by
  unfold gmt20NativeUVWeight
  rw [packet7C3ConjugateModes_restrict _ _ _ _ hb hc κ hcb,
    packet7C3ConjugateModes_partialWick _ _ _ hC, packet7C3ConjugateModes_expTrunc,
    packet7C3ConjugateModes_substitute, hV]

theorem packet7C3ConjugateModes_uvWeight_reflect (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (hc : 0 < c) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L) :
    let e := packet7C3ModeRelabel packet7C3ReflectEquiv
      (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
    packet7C3ConjugateModes e (gmt20NativeUVWeight P χ c v g L N) =
      gmt20NativeUVWeight P χ c v (star g) L N :=
  uvWeight_conjugate_of_relabel P χ c v g L N _ _ _ _ hcb
    (uvCovariance_conjugate_reflect P χ c L hL N)
    (packet7C3ConjugateModes_uvVertex_reflect P χ v g L hL N)

theorem packet7C3ConjugateModes_uvWeight_exchange (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ)
    (hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L) :
    let e := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
    packet7C3ConjugateModes e (gmt20NativeUVWeight P χ c v g L N) =
      gmt20NativeUVWeight P χ c v (star g) L N :=
  uvWeight_conjugate_of_relabel P χ c v g L N _ _ _ _ hcb
    (uvCovariance_conjugate_exchange P χ c L N)
    (packet7C3ConjugateModes_uvVertex_exchange P χ v g L N)

private theorem conjugateModes_coord_tendsto {m : ℕ} {e : Equiv.Perm (Fin m)}
    (V : ℤ → Alg m) (v : Alg m)
    (hV : ∀ S, Tendsto (fun N => (basis m).coord S (V N)) atTop (𝓝 ((basis m).coord S v)))
    (S : Finset (Fin (4*m))) :
    Tendsto (fun N => (basis m).coord S (packet7C3ConjugateModes e (V N))) atTop
      (𝓝 ((basis m).coord S (packet7C3ConjugateModes e v))) := by
  let f := (basis m).coord S
  have he (x : Alg m) :
      f (packet7C3ConjugateModes e x) =
        ∑ U, star ((basis m).coord U x) * f (packet7C3ConjugateModes e (basis m U)) := by
    conv_lhs => rw [← (basis m).sum_repr x]
    simp only [map_sum, packet7C3ConjugateModes_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  change Tendsto (fun N => f (packet7C3ConjugateModes e (V N))) atTop
    (𝓝 (f (packet7C3ConjugateModes e v)))
  rw [he v]
  have h : Tendsto (fun N => ∑ U, star ((basis m).coord U (V N)) *
      f (packet7C3ConjugateModes e (basis m U))) atTop
      (𝓝 (∑ U, star ((basis m).coord U v) * f (packet7C3ConjugateModes e (basis m U)))) :=
    tendsto_finsetSum Finset.univ fun U _ =>
      ((Complex.continuous_conj.tendsto _).comp (hV U)).mul_const _
  exact h.congr (fun N => (he (V N)).symm)

private theorem conjugateRestart_of_eventually_uvWeight (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ (g L : ℝ), ‖(g : ℂ) / (P.discriminant : ℂ)‖ < γ →
      0 < L → 1 ≤ (c/2)*L → ∀ e : Equiv.Perm (Fin (irDim c L)),
      (∀ᶠ N in atTop, packet7C3ConjugateModes e
        (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) =
        gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) →
      packet7C3ConjugateModes e (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
        gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L := by
  intro P c
  obtain ⟨γ,hγ,H⟩ := packet7C3WardUVWeight_ordinary_coord_tendsto G
  refine ⟨γ,hγ,?_⟩
  intro g L hg hL hSide e hN
  let W := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian (g : ℂ) L
  let V := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian (g : ℂ) L
  have h := H L hL hSide g hg
  apply (basis (irDim c L)).ext_elem_iff.mpr
  intro S
  let f := (basis (irDim c L)).coord S
  have hMap := conjugateModes_coord_tendsto (e := e) (fun N => logNormalized (W N)) V h S
  have hEq : (fun N => f (packet7C3ConjugateModes e (logNormalized (W N)))) =ᶠ[atTop]
      (fun N => f (logNormalized (W N))) := hN.mono fun N hN' => by
    change f (packet7C3ConjugateModes e (logNormalized (W N))) = f (logNormalized (W N))
    rw [packet7C3ConjugateModes_logNormalized, show packet7C3ConjugateModes e (W N) = W N from hN']
  exact tendsto_nhds_unique (hMap.congr' hEq) (h S)

private theorem retainedModes_eventually_uv {c L : ℝ} (hL : 0 < L) :
    ∀ᶠ N : ℤ in atTop, irModes c L ⊆ irModes (gmt20NativeUVRadius N) L := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  have hn' : c < (2 : ℝ)^(n : ℤ) := by simpa only [zpow_natCast] using hn
  filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
  have hRad : 0 < gmt20NativeUVRadius N := by unfold gmt20NativeUVRadius; positivity
  have hcn : c ≤ gmt20NativeUVRadius N := hn'.le.trans
    (zpow_le_zpow_right₀ (by norm_num) (by omega))
  intro a ha
  by_contra hb
  exact ((Finset.mem_filter.mp ha).2.not_ge
    (hcn.trans (le_planeNorm_of_not_mem_irModes hRad hL hb)))

/-- Both conjugate symmetries pass through UV removal at fixed period
on the actual C.3 ordinary restart. -/
theorem packet7C3NativeUVRestart_conjugateModes (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    ∃ γ > 0, ∀ g L : ℝ, ‖(g : ℂ) / (P.discriminant : ℂ)‖ < γ →
      ∀ (hL : 0 < L), 1 ≤ (c/2)*L →
        let V := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
        let hc : 0 < c := by
          have hs : 0 < packet7InitialRadius G / 2 := (packet7C3_selectedTopCarrier G).1
          linarith
        let er := packet7C3ModeRelabel packet7C3ReflectEquiv
          (fun _ => packet7C3ReflectMode_mem_irModes hc hL) (Equiv.refl ℤˣ)
        let ek := packet7C3ModeRelabel (Equiv.refl _) (fun _ => Iff.rfl) packet7C3ExchangeChirality
        packet7C3ConjugateModes er V = V ∧ packet7C3ConjugateModes ek V = V := by
  intro P c
  obtain ⟨γ,hγ,H⟩ := conjugateRestart_of_eventually_uvWeight G
  refine ⟨γ,hγ,?_⟩
  intro g L hg hL hSide V hc er ek
  constructor
  · apply H g L hg hL hSide er
    filter_upwards [retainedModes_eventually_uv hL] with N hcb
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      packet7C3ConjugateModes_uvWeight_reflect P packet7C3UVProfile c hc packet7Gaussian g L hL N hcb
  · apply H g L hg hL hSide ek
    filter_upwards [retainedModes_eventually_uv hL] with N hcb
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      packet7C3ConjugateModes_uvWeight_exchange P packet7C3UVProfile c packet7Gaussian g L N hcb

end TiltedIsing.Impl.Reference
