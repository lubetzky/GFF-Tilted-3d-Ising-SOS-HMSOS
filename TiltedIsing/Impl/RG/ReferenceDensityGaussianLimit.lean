-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityFiniteSourceAnalytic
public import TiltedIsing.Impl.RG.ReferenceDensitySchwartzPotential
import Mathlib.Tactic

/-! # The iterated higher-density limit on the domain

Lemma 5.55 [`lem:reference-density-gaussian`]. The ultraviolet limit is taken
first at fixed volume, with the coefficient variation inputs.
The admissible test class is the Schwartz class with compact Fourier
support away from zero used in the torus route.
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal FourierTransform

namespace TiltedIsing.Impl.RG

/-- The iterated limit with annular Schwartz tests and the actual periodized Schwartz
potential. The two estimates are uniform in coupling order
at each volume, and use the reference construction's common domain. -/
theorem referenceDensityHigherSchwartzPairing_nested_tendsto_zero_of_pairwiseVariation
    {m : ℕ} (hm : 3 ≤ m) (v : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hv : ∀ x, v (-x) = v x)
    (J : Fin m → Bool → SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceDensityGreenPlane → ℂ)))
    (haway : ∀ i ω, (0 : ReferenceDensityGreenPlane) ∉
      tsupport (𝓕 (J i ω : ReferenceDensityGreenPlane → ℂ)))
    (R : ℝ≥0) (hR : 0 < R) :
    let h (L : Ici (1 : ℝ)) := referenceDensityTorusIRScaleIndex L.val - 1
    let K (L : Ici (1 : ℝ)) (n : ℕ) := (h L + (n : ℤ)).toNat
    let V (L : Ici (1 : ℝ)) := referenceDensitySchwartzTorusPotential L.val v
    let μ (L : Ici (1 : ℝ)) (ψ : Fin m → Bool) (a : Fin m) n r :=
      referenceUV_torusCoefficient (r := r) L.val (zero_lt_one.trans_le L.property) (V L) ψ
        (Fin.elim0 : Fin 0 → Bool × Bool) (K L n) (h L) n (Sum.inr a)
    let F (L : Ici (1 : ℝ)) (n : ℕ) (g : ℂ) :=
      ∑' r, referenceDensityTorusPolarizedCoefficient L.val (zero_lt_one.trans_le L.property) n
        (referenceDensitySourceFourierSample L.val v)
        (fun i => referenceDensitySchwartzChiralSource L.val (zero_lt_one.trans_le L.property) (J i) (hcompact i))
        r * g^r
    (∀ L : Ici (1 : ℝ), ∃ A θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (∀ ψ a n r, (μ L ψ a n r).variation.real univ * (R : ℝ)^r ≤ A) ∧
      (∀ ψ a n n' r, n ≤ n' →
        (μ L ψ a n' r - μ L ψ a n r).variation.real univ * (R : ℝ)^r ≤ A * θ^n)) →
    (∀ L, TendstoLocallyUniformlyOn (F L) 0 atTop (Metric.ball (0 : ℂ) R)) ∧
    ∀ g ∈ Metric.ball (0 : ℂ) R,
      Tendsto (fun L => (atTop : Filter ℕ).limUnder (fun n => F L n g)) atTop (𝓝 0) := by
  classical
  intro h K V μ F estimates
  let a : Fin m := ⟨0, by omega⟩
  have hUV (L : Ici (1 : ℝ)) :
      TendstoLocallyUniformlyOn (F L) 0 atTop (Metric.ball (0 : ℂ) R) := by
    letI : Fact (0 < L.val) := ⟨zero_lt_one.trans_le L.property⟩
    obtain ⟨A, θ, hθ₀, hθ₁, hA, hdiff⟩ := estimates L
    let X (i : Fin m) :=
      referenceDensitySchwartzChiralSource L.val (zero_lt_one.trans_le L.property) (J i) (hcompact i)
    have hX := referenceDensitySchwartzChiralSource_momentum_ne_zero L.val (zero_lt_one.trans_le L.property)
      (J a) (hcompact a) (haway a)
    have hRead : (fun p => ∫ z, V L z * referenceDensityTorusCharacter L.val p z) =
        referenceDensitySourceFourierSample L.val v :=
      funext (referenceDensitySchwartzTorusPotential_integral_character L.val (zero_lt_one.trans_le L.property) v)
    have hV := referenceDensitySourceFourierSample_norm_summable L.val (zero_lt_one.trans_le L.property) v
    have hl := referenceDensityHigherFiniteSource_tendsto_zero_of_pairwiseVariation hm
      L.val (zero_lt_one.trans_le L.property) L.property (V L)
      (referenceDensitySchwartzTorusPotential_continuous L.val (zero_lt_one.trans_le L.property) v)
      (referenceDensitySchwartzTorusPotential_even L.val v hv) X a a hX
      R hR A θ hθ₀ hθ₁
    have hV' : Summable (fun p => ‖∫ z, V L z * referenceDensityTorusCharacter L.val p z‖) := by
      simp_rw [congrFun hRead]
      exact hV
    have hlim := hl hV' (fun ψ n r => hA ψ a n r) (fun ψ n n' r hnn => hdiff ψ a n n' r hnn)
    dsimp only at hlim
    rw [hRead] at hlim
    change TendstoLocallyUniformlyOn (fun n g => F L (K L n) g) 0 atTop (Metric.ball (0 : ℂ) R) at hlim
    let q (N : ℕ) : ℕ := ((N : ℤ) - h L).toNat
    have hq : Tendsto q atTop atTop := by
      refine tendsto_atTop.mpr fun n => ?_
      filter_upwards [eventually_ge_atTop ((n : ℤ) + h L).toNat] with N hN
      dsimp only [q]
      omega
    have hKq : ∀ᶠ (N : ℕ) in atTop, K L (q N) = N := by
      filter_upwards [eventually_ge_atTop (h L).toNat] with N hN
      dsimp only [K, q]
      omega
    intro u hu x hx
    obtain ⟨t, ht, hTail⟩ := hlim u hu x hx
    refine ⟨t, ht, ?_⟩
    filter_upwards [hq.eventually hTail, hKq] with N hN hEq
    simpa only [hEq] using hN
  refine ⟨hUV, ?_⟩
  intro g hg
  have hL (L : Ici (1 : ℝ)) : (atTop : Filter ℕ).limUnder (fun n => F L n g) = 0 :=
    ((hUV L).tendsto_at hg).limUnder_eq
  simp only [hL]
  exact tendsto_const_nhds

end TiltedIsing.Impl.RG
