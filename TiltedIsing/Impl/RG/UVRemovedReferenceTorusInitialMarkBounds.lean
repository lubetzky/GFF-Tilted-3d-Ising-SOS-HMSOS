-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarks
public import TiltedIsing.Impl.RG.InfraredTorusDistance
public import TiltedIsing.Impl.RG.JetKernelSamplingRow
import Mathlib.Tactic

/-! # Constants of the root-pinned initial-mark bound

Two inputs of
`referenceTorus_initialMarkRow_weighted_le` are evaluated:

* the planar Steiner-weighted row of the actual sampler (the inverse
 Fourier transform of `renormalizedExternalCutoff D h`), from the Gevrey
 decay `jetSampling_row_bound`; the polynomial diameter factor is absorbed
 by half of the stretched exponential;
* the root integral, on a commensurate torus whose integer periods are
 exactly `Γ` and with at least one lattice class per unit of area; the
 translates of the root row by the class representatives are the quotient
 rows, so the root costs the same constant as a non-root leg.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A stretched exponential absorbs the squared diameter factor. -/
theorem referenceTorus_sq_one_add_sq_le_exp (β : ℝ) (hβ : 0 < β) (u : ℝ) (hu : 0 ≤ u) :
    (1 + u ^ 2) ^ 2 ≤ (2 + 48 / β ^ 4) * Real.exp (β * u) := by
  have hβu : 0 ≤ β * u := mul_nonneg hβ.le hu
  have h4 := Real.pow_div_factorial_le_exp _ hβu 4
  have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac, mul_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h4
  have hβ4 : 0 < β ^ 4 := by positivity
  have hexp1 : 1 ≤ Real.exp (β * u) := Real.one_le_exp hβu
  have hu4 : u ^ 4 ≤ 24 / β ^ 4 * Real.exp (β * u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ4]
    linarith
  have h2 : 2 * u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1)]
  have hexpand : (1 + u ^ 2) ^ 2 = 1 + 2 * u ^ 2 + u ^ 4 := by ring
  have hrhs : (2 + 48 / β ^ 4) * Real.exp (β * u) =
      2 * Real.exp (β * u) + 2 * (24 / β ^ 4 * Real.exp (β * u)) := by ring
  rw [hexpand, hrhs]
  linarith

/-- The planar Steiner-weighted row of the actual sampler at a fixed
scale is uniformly bounded over all real offsets. -/
theorem referenceTorus_sampler_steinerRow_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ : ℝ, 0 ≤ κ →
      κ ≤ c * Real.sqrt (infraredScale D h) / 4 → ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
          ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
            (x - rgIntegerDisplacement z)‖ₑ) ≤
        ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C) := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetSampling_row_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ hκ hκc x
  let s := infraredScale D h
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  let σ := Real.sqrt s
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs
  let β := c * σ / 2
  have hβ : 0 < β := by positivity
  let A := 2 + 48 / β ^ 4
  let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
  have hpt (z : ℤ × ℤ) :
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) ≤
        ENNReal.ofReal A * ENNReal.ofReal
          (Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let d := ‖x - rgIntegerDisplacement z‖
    let u := Real.sqrt d
    have hd0 : 0 ≤ d := norm_nonneg _
    have hu0 : 0 ≤ u := Real.sqrt_nonneg d
    have hud : u ^ 2 = d := Real.sq_sqrt hd0
    have hsd : Real.sqrt (s * d) = σ * u := Real.sqrt_mul hs.le d
    have hpoly := referenceTorus_sq_one_add_sq_le_exp β hβ u hu0
    have hκu : 2 * κ * u ≤ β * u := by
      apply mul_le_mul_of_nonneg_right _ hu0
      dsimp [β]
      linarith
    unfold referenceUV_steinerEdgeWeight
    rw [dist_eq_norm]
    change (1 + d) ^ 2 * Real.exp (2 * κ * u) ≤ A * Real.exp (c * Real.sqrt (s * d))
    rw [hsd, ← hud]
    calc
      (1 + u ^ 2) ^ 2 * Real.exp (2 * κ * u) ≤ (A * Real.exp (β * u)) * Real.exp (β * u) :=
        mul_le_mul hpoly (Real.exp_le_exp.mpr hκu) (by positivity) (by positivity)
      _ = A * Real.exp (c * (σ * u)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [β]
        ring
  have hrow := hb D h hd c hc.le le_rfl x
  calc
    _ ≤ ∑' z : ℤ × ℤ, ENNReal.ofReal A * (‖k (x - rgIntegerDisplacement z)‖ₑ *
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖)))) := by
      apply ENNReal.tsum_le_tsum
      intro z
      refine (mul_le_mul' (hpt z) le_rfl).trans_eq ?_
      ring
    _ = ENNReal.ofReal A * ∑' z : ℤ × ℤ, ‖k (x - rgIntegerDisplacement z)‖ₑ *
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖))) :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal C := mul_le_mul' le_rfl hrow
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- The representative of the class `0` lies in `Γ`, so its torus site
is the origin. -/
theorem referenceTorus_quotientSite_zero (L : ℝ) (Γ : AddSubgroup (ℤ × ℤ))
    (hΓ : ∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) :
    referenceTorus_quotientSite L Γ 0 = 0 := by
  have hq := infraredTorusImageEquiv_quotient Γ 0 0
  have hmem : infraredTorusImageEquiv Γ (0, 0) ∈ Γ := (QuotientAddGroup.eq_zero_iff _).mp hq
  exact hΓ ⟨_, hmem⟩

/-- Moving the continuum position of the root row to a class
representative gives the quotient row of that class. This uses that
every torus period is an element of `Γ`. -/
theorem referenceTorus_rowMajorant_shift (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ))
    (k : ℝ × ℝ → ℂ)
    (hper : ∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
      ∃ γ : Γ, δ = rgIntegerDisplacement γ.val)
    (x : ℝ × ℝ) (a : (ℤ × ℤ) ⧸ Γ) :
    referenceTorus_rowMajorant Γ k (referenceUV_squareCellLift L
        (referenceUV_toSquareTorus L x - referenceTorus_quotientSite L Γ a)) 0 =
      referenceTorus_rowMajorant Γ k x a := by
  let E := infraredTorusImageEquiv Γ
  let Q := referenceUV_toSquareTorus L
  let r := E (a, 0)
  have hQadd (u v : ℝ × ℝ) : Q (u + v) = Q u + Q v := rfl
  have hQsub (u v : ℝ × ℝ) : Q (u - v) = Q u - Q v := rfl
  let y := referenceUV_squareCellLift L (Q x - referenceTorus_quotientSite L Γ a)
  have hδ : Q (y - (x - rgIntegerDisplacement r)) = 0 := by
    have hy : Q y = Q x - referenceTorus_quotientSite L Γ a :=
      referenceUV_squareCellLift_quotient L _
    rw [hQsub, hQsub, hy]
    change Q x - Q (rgIntegerDisplacement r) - (Q x - Q (rgIntegerDisplacement r)) = 0
    exact sub_self _
  obtain ⟨γ₁, hγ₁⟩ := hper _ hδ
  have hq := infraredTorusImageEquiv_quotient Γ 0 0
  have hmem : E (0, 0) ∈ Γ := (QuotientAddGroup.eq_zero_iff _).mp hq
  let y₀ : Γ := ⟨E (0, 0), hmem⟩
  have hdisp (u v : ℤ × ℤ) :
      rgIntegerDisplacement (u + v) = rgIntegerDisplacement u + rgIntegerDisplacement v := by
    ext <;> simp [rgIntegerDisplacement]
  have hdispneg (u : ℤ × ℤ) : rgIntegerDisplacement (-u) = -rgIntegerDisplacement u := by
    ext <;> simp [rgIntegerDisplacement]
  let f (b : Γ) := ‖k (x - rgIntegerDisplacement (E (a, b)))‖ₑ
  have hterm (b : Γ) :
      ‖k (y - rgIntegerDisplacement (E (0, b)))‖ₑ = f (b + (y₀ - γ₁)) := by
    have hy : y = x - rgIntegerDisplacement r + rgIntegerDisplacement γ₁.val := by
      rw [← hγ₁]; abel
    have h0 : E (0, b) = E (0, 0) + b.val := infraredTorusImageEquiv_add Γ 0 b
    have ha : E (a, b + (y₀ - γ₁)) = r + (b.val + (E (0, 0) - γ₁.val)) :=
      infraredTorusImageEquiv_add Γ a _
    unfold f
    rw [ha, h0, hy]
    congr 2
    simp only [hdisp, sub_eq_add_neg, hdispneg]
    abel
  unfold referenceTorus_rowMajorant
  change ∑' b : Γ, ‖k (y - rgIntegerDisplacement (E (0, b)))‖ₑ = ∑' b : Γ, f b
  simp_rw [hterm]
  exact (Equiv.addRight (y₀ - γ₁)).tsum_eq f

/-- The root integral of the initial-mark bound costs the planar row
constant, on a commensurate torus whose integer periods are exactly `Γ`. -/
theorem referenceTorus_initialMark_rootIntegral_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (hΓ : ∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0)
    (hper : ∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
      ∃ γ : Γ, δ = rgIntegerDisplacement γ.val)
    (hvol : (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤
      Fintype.card ((ℤ × ℤ) ⧸ Γ))
    (k : ℝ × ℝ → ℂ) (hk : Measurable k) (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C) :
    (∫⁻ t, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ t (referenceTorus_quotientSite L Γ 0)) *
        referenceTorus_rowMajorant Γ k (referenceUV_squareCellLift L t) 0) ≤ C := by
  let p := referenceTorus_quotientSite L Γ
  let b (t : ReferenceUVSquareTorus L) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ t (p 0)) *
      referenceTorus_rowMajorant Γ k (referenceUV_squareCellLift L t) 0
  have hb : Measurable b := by
    have he : Measurable (fun t : ReferenceUVSquareTorus L =>
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ t (p 0))) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    exact he.mul ((referenceTorus_rowMajorant_measurable Γ k hk 0).comp
      (referenceUV_squareCellLift_measurable L))
  have hp0 : p 0 = 0 := referenceTorus_quotientSite_zero L Γ hΓ
  apply referenceUV_torusSamplingRoot_mass_le L p b hb C hvol
  intro x
  have hx : referenceUV_toSquareTorus L (referenceUV_squareCellLift L x) = x :=
    referenceUV_squareCellLift_quotient L x
  have hterm (a : (ℤ × ℤ) ⧸ Γ) : b (x - p a) =
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (referenceUV_toSquareTorus L (referenceUV_squareCellLift L x)) (p a)) *
        referenceTorus_rowMajorant Γ k (referenceUV_squareCellLift L x) a := by
    have he : referenceUV_steinerEdgeWeight κ (x - p a) (p 0) =
        referenceUV_steinerEdgeWeight κ
          (referenceUV_toSquareTorus L (referenceUV_squareCellLift L x)) (p a) := by
      unfold referenceUV_steinerEdgeWeight
      rw [hp0, hx, dist_eq_norm, dist_eq_norm, sub_zero]
    have hm := referenceTorus_rowMajorant_shift L Γ k hper (referenceUV_squareCellLift L x) a
    rw [hx] at hm
    change ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (x - p a) (p 0)) *
      referenceTorus_rowMajorant Γ k (referenceUV_squareCellLift L (x - p a)) 0 = _
    rw [he, hm]
  simp_rw [hterm]
  exact referenceTorus_rowMajorant_mass_le L κ hκ Γ hΓ k (referenceUV_squareCellLift L x) C
    (hrow _)

/-- Root-pinned finite-quotient initial marks with the actual sampler.
On a commensurate torus whose integer periods are exactly `Γ`,
with at least one class per unit area, the torus-Steiner-weighted
quotient mass of the row of a pinned lifted coefficient measure is at
most `B ^ (n + 1)` times its Steiner-weighted variation. The constant
`B` depends only on the sampler scale; it does not depend on the side
length, the quotient, the twist, the degree or the measure. -/
theorem referenceTorus_initialMarkRow_sampler_weighted_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ : ℝ, 0 ≤ κ →
      κ ≤ c * Real.sqrt (infraredScale D h) / 4 →
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C)
      ∀ (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)],
      (∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0) →
      (∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
        ∃ γ : Γ, δ = rgIntegerDisplacement γ.val) →
      (volume : Measure (ReferenceUVSquareTorus L)) Set.univ ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) →
      ∀ (τ : Γ → ℂ), (∀ b, ‖τ b‖ = 1) →
      ∀ (n : ℕ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation],
      (∀ᵐ z ∂μ.variation, z 0 = 0) →
      let p := referenceTorus_quotientSite L Γ
      (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ,
        ENNReal.ofReal (letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _;
          referenceUV_steinerTupleWeight κ (Fin.cons 0 (p ∘ a))) *
          ‖referenceTorus_initialMarkRow L Γ τ
            (shellInverseFourierInterpolation (renormalizedExternalCutoff D h)) μ a‖ₑ) ≤
        B ^ (n + 1) * ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation := by
  obtain ⟨C, c, hC, hc, hrow⟩ := referenceTorus_sampler_steinerRow_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ hκ hκc B L _ Γ _ hΓ hper hvol τ hτ n μ _ hpin p
  have hr := hrow D h hd κ hκ hκc
  have hk := (jetSampling_continuous D h).measurable
  have H := referenceTorus_initialMarkRow_weighted_le L κ hκ Γ hΓ τ hτ _ hk B hr n μ hpin
  have hR := referenceTorus_initialMark_rootIntegral_le L κ hκ Γ hΓ hper hvol _ hk B hr
  have hp0 : referenceTorus_quotientSite L Γ 0 = 0 := referenceTorus_quotientSite_zero L Γ hΓ
  have H2 := H.trans (mul_le_mul' le_rfl (mul_le_mul' hR le_rfl))
  rw [hp0] at H2
  refine H2.trans_eq ?_
  rw [pow_succ, mul_assoc]

/-! ## Statement (helpers, not a source node)

* `referenceTorus_initialMarkRow` (definition): the root-pinned row on the
 finite quotient `(ℤ × ℤ) ⧸ Γ` of a pinned lifted coefficient measure
 `μ` ( chart, root slot `0`), lattice root at the class `0`,
 each leg sampled by the twisted quotient row of the sampler `k`.
* `referenceTorus_initialMarkRow_weighted_le` (general sampler): the
 torus-Steiner-weighted quotient mass of the row is at most
 `C ^ n * (root integral) * ∫⁻ Steiner dμ.variation`, given the planar
 Steiner-weighted row bound `C` of `k`.
* `referenceTorus_initialMark_rootIntegral_le`: the root integral is at
 most `C` when the integer periods of the torus are exactly `Γ` and
 `vol(torus) ≤ #((ℤ × ℤ) ⧸ Γ)` (true for `Γ = Lℤ²`, `L ∈ ℕ`).
* `referenceTorus_initialMarkRow_sampler_weighted_le`: the assembled bound
 for the actual sampler `shellInverseFourierInterpolation
 (renormalizedExternalCutoff D h)`, constant `B ^ (n + 1)`.
* NOT proved here: (i) that the row reproduces the action of the
 continuum kernel on the retained antiperiodic fields (exact sampling,
 `referenceUV_torusSampling_planeWave`, summed over the legs); (ii) the
 comparison of the Steiner weight with the quotient row weight of
 `finiteVolumeJetRowNorm`; (iii) the comparison of the local
 coordinates of the torus row with the periodized planar readout
 (relative size `e^{-c√(s_h L)}`). None of these is
 assumed by the theorems above.
-/

end TiltedIsing.Impl.RG
