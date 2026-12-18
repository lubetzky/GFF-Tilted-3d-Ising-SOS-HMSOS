-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointReconstruction
public import TiltedIsing.Impl.RG.ReferenceUVTorusSamplingExact
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Initial marks on the finite quotient, root pinned at the origin

§5.7.3 [`sec:height-gaussianity`] (initial remainders and ultraviolet shells at the starting scale); 

A pinned coefficient measure `μ` on the lifted chart (root slot at `0`,
the other slots relative to it) is turned into a kernel on the
finite lattice quotient `(ℤ × ℤ) ⧸ Γ` with its lattice root at the class
`0`. The continuum root position `t` runs over the torus and is lifted to
the centered cell; every other leg is lifted relative to it by the chart
coordinate. Each leg is sampled by the twisted quotient row of the sampler.
This is a root-dependent section; the quotient pullback of the whole
kernel is never formed (`finiteVolumeLift_not_summable_norm`).

The weighted quotient mass of the row, with the torus Steiner weight of
the lattice positions, is bounded by the planar row constant per non-root
leg, one root integral, and the Steiner-weighted variation of `μ`, which
is the norm that the reference bounds control.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The torus position of the chosen representative of a quotient class. -/
@[expose] noncomputable def referenceTorus_quotientSite (L : ℝ) (Γ : AddSubgroup (ℤ × ℤ))
    (a : (ℤ × ℤ) ⧸ Γ) : ReferenceUVSquareTorus L :=
  referenceUV_toSquareTorus L (rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, 0)))

/-- The root-pinned finite-quotient row of a pinned lifted coefficient
measure. The lattice root is the class `0`. The continuum root `t` is
lifted to the centered cell and leg `i + 1` sits at that lift plus its
relative chart coordinate. -/
@[expose] noncomputable def referenceTorus_initialMarkRow
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) (τ : Γ → ℂ) (k : ℝ × ℝ → ℂ)
    {n : ℕ} (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) (a : Fin n → (ℤ × ℤ) ⧸ Γ) : ℂ :=
  ∫ᵛ z, referenceUV_torusTwistedSamplingRow Γ τ k (referenceUV_squareCellLift L z.1) 0 *
      ∏ i : Fin n, referenceUV_torusTwistedSamplingRow Γ τ k
        (referenceUV_squareCellLift L z.1 + z.2 i.succ) (a i)
    ∂[ContinuousLinearMap.mul ℝ ℂ;
      ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ
        (ContinuousLinearMap.mul ℝ ℂ)]

/-- The untwisted absolute majorant of a twisted quotient row. -/
@[expose] noncomputable def referenceTorus_rowMajorant (Γ : AddSubgroup (ℤ × ℤ))
    (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (a : (ℤ × ℤ) ⧸ Γ) : ℝ≥0∞ :=
  ∑' b : Γ, ‖k (x - rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, b)))‖ₑ

/-- A unit-modulus twist does not increase a quotient row. -/
theorem referenceTorus_twistedRow_enorm_le (Γ : AddSubgroup (ℤ × ℤ)) (τ : Γ → ℂ)
    (hτ : ∀ b, ‖τ b‖ = 1) (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (a : (ℤ × ℤ) ⧸ Γ) :
    ‖referenceUV_torusTwistedSamplingRow Γ τ k x a‖ₑ ≤ referenceTorus_rowMajorant Γ k x a := by
  have h := enorm_tsum_le_tsum_enorm (f := fun b : Γ =>
    τ b * k (x - rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, b))))
  have hτ' (b : Γ) : ‖τ b‖ₑ = 1 := by rw [← ofReal_norm, hτ, ENNReal.ofReal_one]
  simpa only [referenceUV_torusTwistedSamplingRow, referenceTorus_rowMajorant, enorm_mul, hτ',
    one_mul] using h

/-- The row majorant is measurable in the continuum position. -/
theorem referenceTorus_rowMajorant_measurable (Γ : AddSubgroup (ℤ × ℤ)) (k : ℝ × ℝ → ℂ)
    (hk : Measurable k) (a : (ℤ × ℤ) ⧸ Γ) :
    Measurable (fun x => referenceTorus_rowMajorant Γ k x a) :=
  Measurable.tsum fun _ => (hk.comp (measurable_id.sub_const _)).enorm

/-- The weighted quotient mass of the row majorant is the planar weighted
row of the sampler. The torus distance to a class is at most the planar
distance to any of its lifts. -/
theorem referenceTorus_rowMajorant_mass_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (hΓ : ∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0)
    (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (C : ℝ≥0∞)
    (hrow : (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C) :
    (∑ a, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L x)
      (referenceTorus_quotientSite L Γ a)) * referenceTorus_rowMajorant Γ k x a) ≤ C := by
  classical
  let E := infraredTorusImageEquiv Γ
  let Q := referenceUV_toSquareTorus L
  let p := referenceTorus_quotientSite L Γ
  let F (z : ℤ × ℤ) := k (x - rgIntegerDisplacement z)
  let W (z : ℤ × ℤ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z))
  let V (a : (ℤ × ℤ) ⧸ Γ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (Q x) (p a))
  have hq (a : (ℤ × ℤ) ⧸ Γ) (b : Γ) : Q (rgIntegerDisplacement (E (a, b))) = p a := by
    unfold E
    rw [infraredTorusImageEquiv_add]
    have hdisp : rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, 0) + b.val) =
        rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, 0)) +
          rgIntegerDisplacement b.val := by
      ext <;> simp [rgIntegerDisplacement]
    have hd : Q (rgIntegerDisplacement b.val) = 0 := hΓ b
    rw [hdisp, show ∀ x y, Q (x + y) = Q x + Q y from fun _ _ => rfl, hd, add_zero]
    rfl
  have hV (a : (ℤ × ℤ) ⧸ Γ) (b : Γ) : V a ≤ W (E (a, b)) := by
    have hd : dist (Q x) (p a) ≤ dist x (rgIntegerDisplacement (E (a, b))) := by
      rw [← hq a b, dist_eq_norm, dist_eq_norm]
      change ‖Q (x - rgIntegerDisplacement (E (a, b)))‖ ≤ ‖x - rgIntegerDisplacement (E (a, b))‖
      exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
    unfold V W referenceUV_steinerEdgeWeight
    apply ENNReal.ofReal_le_ofReal
    gcongr
  calc
    _ ≤ ∑ a, ∑' b : Γ, W (E (a, b)) * ‖F (E (a, b))‖ₑ := by
      apply Finset.sum_le_sum
      intro a _
      change V a * referenceTorus_rowMajorant Γ k x a ≤ _
      unfold referenceTorus_rowMajorant
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun b => mul_le_mul' (hV a b) le_rfl
    _ = ∑' u : ((ℤ × ℤ) ⧸ Γ) × Γ, W (E u) * ‖F (E u)‖ₑ := by
      rw [ENNReal.tsum_prod', tsum_fintype]
    _ = ∑' z : ℤ × ℤ, W z * ‖F z‖ₑ := E.tsum_eq (fun z => W z * ‖F z‖ₑ)
    _ ≤ C := hrow

/-- The Steiner weight of the restored continuum positions of a pinned
chart point is its torus Steiner weight with the root replaced by `0`. -/
theorem referenceTorus_restoredPositions_weight
    (n : ℕ) (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (t : ReferenceUVSquareTorus L) (z : Fin (n + 1) → ℝ × ℝ) :
    letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _
    ENNReal.ofReal (referenceUV_steinerTupleWeight κ
      (Fin.cons t (fun i : Fin n => referenceUV_toSquareTorus L
        (referenceUV_squareCellLift L t + z i.succ)))) =
        referenceUV_torusSteinerWeight L κ (Fin.cons 0 (z ∘ Fin.succ)) := by
  classical
  let u : Fin (n + 1) → ℝ × ℝ := Fin.cons 0 (z ∘ Fin.succ)
  let Q := referenceUV_toSquareTorus L
  have he : (Fin.cons t (fun i : Fin n => Q (referenceUV_squareCellLift L t + z i.succ)) :
      Fin (n + 1) → ReferenceUVSquareTorus L) =
        fun i => Q (referenceUV_restoreLift L (t, u) i) := by
    funext i
    have hh : Q (referenceUV_restoreLift L (t, u) i) = Q (u i) + t :=
      referenceUV_squareCellLift_quotient L _
    rw [hh]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [u, Fin.cons_zero, show Q 0 = 0 from rfl, zero_add]
    · simp only [u, Fin.cons_succ, Function.comp_apply]
      rw [show Q (referenceUV_squareCellLift L t + z j.succ) =
        Q (referenceUV_squareCellLift L t) + Q (z j.succ) from rfl,
        show Q (referenceUV_squareCellLift L t) = t from referenceUV_squareCellLift_quotient L t,
        add_comm]
  have H := referenceUV_torusSteinerWeight_restore L κ (t, u)
  unfold referenceUV_torusSteinerWeight at H ⊢
  rw [he]
  convert H using 3

/-- Root-pinned finite-quotient initial marks: the torus-Steiner-weighted
quotient mass of the row is at most the planar row constant for each
non-root leg, times the root integral, times the Steiner-weighted
variation of the pinned measure. The bound is uniform in the side
length, the quotient, the twist and the degree. -/
theorem referenceTorus_initialMarkRow_weighted_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (hΓ : ∀ b : Γ, referenceUV_toSquareTorus L (rgIntegerDisplacement b.val) = 0)
    (τ : Γ → ℂ) (hτ : ∀ b, ‖τ b‖ = 1) (k : ℝ × ℝ → ℂ) (hk : Measurable k) (C : ℝ≥0∞)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z)‖ₑ) ≤ C)
    (n : ℕ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ z ∂μ.variation, z 0 = 0) :
    let p := referenceTorus_quotientSite L Γ
    (∑ a : Fin n → (ℤ × ℤ) ⧸ Γ,
      ENNReal.ofReal (letI : DecidableEq (ReferenceUVSquareTorus L) := Classical.decEq _
        referenceUV_steinerTupleWeight κ (Fin.cons (p 0) (p ∘ a))) *
        ‖referenceTorus_initialMarkRow L Γ τ k μ a‖ₑ) ≤
      C ^ n * ((∫⁻ t, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ t (p 0)) *
          referenceTorus_rowMajorant Γ k (referenceUV_squareCellLift L t) 0) *
        ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation) := by
  classical
  intro p
  let D := ReferenceUVSquareTorus L
  let Q := referenceUV_toSquareTorus L
  let ℓ := referenceUV_squareCellLift L
  let R := referenceUV_torusTwistedSamplingRow Γ τ k
  let M := referenceTorus_rowMajorant Γ k
  let e (x y : D) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x y)
  let K (a : Fin n → (ℤ × ℤ) ⧸ Γ) (z : D × (Fin (n + 1) → ℝ × ℝ)) :=
    R (ℓ z.1) 0 * ∏ i : Fin n, R (ℓ z.1 + z.2 i.succ) (a i)
  let w' (u : Fin (n + 1) → ℝ × ℝ) := referenceUV_torusSteinerWeight L κ (Fin.cons 0 (u ∘ Fin.succ))
  let W (a : Fin n → (ℤ × ℤ) ⧸ Γ) := ENNReal.ofReal
    (letI : DecidableEq D := Classical.decEq _;
      referenceUV_steinerTupleWeight κ (Fin.cons (p 0) (p ∘ a) : Fin (n + 1) → D))
  let root (t : D) := e t (p 0) * M (ℓ t) 0
  let b (i : Fin n) (z : D × (Fin (n + 1) → ℝ × ℝ)) (c : (ℤ × ℤ) ⧸ Γ) :=
    e (Q (ℓ z.1 + z.2 i.succ)) (p c) * M (ℓ z.1 + z.2 i.succ) c
  have hed (u : D) : Measurable (fun t => e t u) := by
    unfold e referenceUV_steinerEdgeWeight
    fun_prop
  have hℓ : Measurable ℓ := referenceUV_squareCellLift_measurable L
  have hw' : Measurable w' := (referenceUV_torusSteinerWeight_measurable L κ).comp
    (Measurable.of_eval fun i => Fin.cases (by simpa only [Fin.cons_zero] using measurable_const)
      (fun j => by
        simpa only [Fin.cons_succ, Function.comp_apply] using (measurable_pi_apply j.succ)) i)
  have hroot : Measurable root :=
    (hed (p 0)).mul ((referenceTorus_rowMajorant_measurable Γ k hk 0).comp hℓ)
  have hpos (i : Fin n) : Measurable (fun z : D × (Fin (n + 1) → ℝ × ℝ) => ℓ z.1 + z.2 i.succ) :=
    (hℓ.comp measurable_fst).add ((measurable_pi_apply i.succ).comp measurable_snd)
  have hb (i : Fin n) (c : (ℤ × ℤ) ⧸ Γ) : Measurable (fun z => b i z c) :=
    ((hed (p c)).comp ((referenceUV_toSquareTorus_measurable L).comp (hpos i))).mul
      ((referenceTorus_rowMajorant_measurable Γ k hk c).comp (hpos i))
  have hmass (i : Fin n) (z : D × (Fin (n + 1) → ℝ × ℝ)) : ∑ c, b i z c ≤ C :=
    referenceTorus_rowMajorant_mass_le L κ hκ Γ hΓ k _ C (hrow _)
  have hglue (a : Fin n → (ℤ × ℤ) ⧸ Γ) (z : D × (Fin (n + 1) → ℝ × ℝ)) :
      W a * ‖K a z‖ₑ ≤ (root z.1 * w' z.2) * ∏ i, b i z (a i) := by
    let X : Fin (n + 1) → D := Fin.cons z.1 (fun i => Q (ℓ z.1 + z.2 i.succ))
    let Y : Fin (n + 1) → D := Fin.cons (p 0) (p ∘ a)
    have h := ENNReal.ofReal_le_ofReal (referenceUV_steinerTupleWeight_reconstruction_le κ hκ X Y)
    rw [ENNReal.ofReal_mul (by
        unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => by
        unfold referenceUV_steinerEdgeWeight; positivity)] at h
    have hX := referenceTorus_restoredPositions_weight n L κ z.1 z.2
    have hWX : W a ≤ w' z.2 * ∏ j, e (X j) (Y j) :=
      h.trans_eq (congrArg (· * ∏ j, e (X j) (Y j)) hX)
    have hK : ‖K a z‖ₑ ≤ M (ℓ z.1) 0 * ∏ i : Fin n, M (ℓ z.1 + z.2 i.succ) (a i) := by
      unfold K
      rw [enorm_mul]
      apply mul_le_mul' (referenceTorus_twistedRow_enorm_le Γ τ hτ k _ 0)
      rw [show ‖∏ i : Fin n, R (ℓ z.1 + z.2 i.succ) (a i)‖ₑ =
          ∏ i : Fin n, ‖R (ℓ z.1 + z.2 i.succ) (a i)‖ₑ by
        simp only [← ofReal_norm, norm_prod,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]]
      exact Finset.prod_le_prod fun i _ =>
        referenceTorus_twistedRow_enorm_le Γ τ hτ k _ (a i)
    refine (mul_le_mul' hWX hK).trans_eq ?_
    simp only [Fin.prod_univ_succ, X, Y, Fin.cons_zero, Fin.cons_succ, Function.comp_apply,
      root, b, Finset.prod_mul_distrib]
    ring
  have H := referenceUV_rootedEndpoint_sampling_bound_of_gluing n
    (volume : Measure D) μ K w' W root b (fun _ => C) hw' hroot hb hglue hmass
  have he : (∫⁻ z, w' z ∂μ.variation) =
      ∫⁻ z, referenceUV_torusSteinerWeight L κ z ∂μ.variation := by
    apply lintegral_congr_ae
    filter_upwards [hpin] with z hz
    have hz' : (Fin.cons 0 (z ∘ Fin.succ) : Fin (n + 1) → ℝ × ℝ) = z := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simpa only [Fin.cons_zero] using hz.symm
    unfold w'
    rw [hz']
  rw [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at H
  exact H

end TiltedIsing.Impl.RG
