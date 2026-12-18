-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
public import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusTwistedMarkRow
import Mathlib.Tactic

/-! # The unpinned quotient kernel and the class-representative phase

The mark row `referenceTorus_twistedMarkRow` pins the root leg
at the lattice class `0`. This file introduces the UNPINNED quotient kernel
`referenceTorus_twistedMarkFull` (every leg, the root included, sampled at
its own class; the continuum root integrated over the torus), proves that it
restricts to the pinned row at root class `0`
(`referenceTorus_twistedMarkFull_cons_zero`), and that it is covariant under
every lattice translation, with the explicit class-representative phase
(`referenceTorus_twistedMarkFull_translate`):
`Full(y + [δ]) = (∏ᵢ τᵢ(β(yᵢ, δ))) Full(y)`, where
`β(a, δ) = rep a + δ - rep (a + [δ]) ∈ Γ` (`referenceTorus_classShift`).

The twists are characters of `Γ` with trivial product (the leg charges are
neutral: for the colour twist, `τ⁻¹` on black and `τ` on white, this is the
balance of the word). The proof uses only: the row identity
`row(x + δ, a + [δ]) = τ(β) row(x, a)` (re-indexing the image sum), the
Haar invariance of the torus root integral, and the identification of the
kernel of `ℝ² → T_L` with `Γ`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The class representative `rep a = infraredTorusImageEquiv Γ (a, 0)`
shifted by `δ` differs from the representative of the shifted class by a
period. -/
theorem referenceTorus_classShift_mem (Γ : AddSubgroup (ℤ × ℤ)) (a : Q[Γ]) (δ : ℤ × ℤ) :
    infraredTorusImageEquiv Γ (a, 0) + δ -
        infraredTorusImageEquiv Γ (a + (δ : Q[Γ]), 0) ∈ Γ := by
  rw [← QuotientAddGroup.eq_zero_iff]
  have h1 := infraredTorusImageEquiv_quotient Γ a 0
  have h2 := infraredTorusImageEquiv_quotient Γ (a + (δ : Q[Γ])) 0
  simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, h1, h2, sub_self]

/-- The class-representative phase index `β(a, δ) ∈ Γ`. -/
@[expose] noncomputable def referenceTorus_classShift (Γ : AddSubgroup (ℤ × ℤ)) (a : Q[Γ])
    (δ : ℤ × ℤ) : Γ :=
  ⟨_, referenceTorus_classShift_mem Γ a δ⟩

theorem rgIntegerDisplacement_add' (x y : ℤ × ℤ) :
    rgIntegerDisplacement (x + y) = rgIntegerDisplacement x + rgIntegerDisplacement y := by
  ext <;> simp [rgIntegerDisplacement]

theorem rgIntegerDisplacement_sub' (x y : ℤ × ℤ) :
    rgIntegerDisplacement (x - y) = rgIntegerDisplacement x - rgIntegerDisplacement y := by
  ext <;> simp [rgIntegerDisplacement]

/-- **Row covariance with the class-representative phase.** Translating the
continuum offset by `δ` and the class by `[δ]` multiplies a twisted row by
`τ(β(a, δ))`. -/
theorem referenceTorus_twistedRow_translate (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (a : Q[Γ]) (δ : ℤ × ℤ) :
    referenceUV_torusTwistedSamplingRow Γ (fun b => τ b) k
        (x + rgIntegerDisplacement δ) (a + (δ : Q[Γ])) =
      τ (referenceTorus_classShift Γ a δ) *
        referenceUV_torusTwistedSamplingRow Γ (fun b => τ b) k x a := by
  set β := referenceTorus_classShift Γ a δ
  unfold referenceUV_torusTwistedSamplingRow
  rw [← tsum_mul_left, ← (Equiv.addRight β).tsum_eq]
  apply tsum_congr
  intro b
  simp only [Equiv.coe_addRight, AddChar.map_add_eq_mul]
  have hβ : (β : ℤ × ℤ) = infraredTorusImageEquiv Γ (a, 0) + δ -
      infraredTorusImageEquiv Γ (a + (δ : Q[Γ]), 0) := rfl
  have hpos : x + rgIntegerDisplacement δ -
        rgIntegerDisplacement (infraredTorusImageEquiv Γ (a + (δ : Q[Γ]), b + β)) =
      x - rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, b)) := by
    rw [infraredTorusImageEquiv_add, infraredTorusImageEquiv_add Γ a b]
    push_cast
    rw [hβ]
    simp only [rgIntegerDisplacement_add', rgIntegerDisplacement_sub']
    abel
  rw [hpos]
  ring

/-- A period translation of the offset multiplies the row by the twist. -/
theorem referenceTorus_twistedRow_add_period (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (a : Q[Γ]) (γ : Γ) :
    referenceUV_torusTwistedSamplingRow Γ (fun b => τ b) k
        (x + rgIntegerDisplacement (γ : ℤ × ℤ)) a =
      τ γ * referenceUV_torusTwistedSamplingRow Γ (fun b => τ b) k x a := by
  unfold referenceUV_torusTwistedSamplingRow
  rw [← tsum_mul_left, ← (Equiv.addRight γ).tsum_eq]
  apply tsum_congr
  intro b
  simp only [Equiv.coe_addRight, AddChar.map_add_eq_mul]
  have hpos : x + rgIntegerDisplacement (γ : ℤ × ℤ) -
        rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, b + γ)) =
      x - rgIntegerDisplacement (infraredTorusImageEquiv Γ (a, b)) := by
    rw [infraredTorusImageEquiv_add, infraredTorusImageEquiv_add Γ a b]
    push_cast
    simp only [rgIntegerDisplacement_add']
    abel
  rw [hpos]
  ring

/-- The leg positions of a pinned configuration: the lifted root, plus the
relative chart coordinate for the non-root legs. -/
@[expose] noncomputable def referenceTorus_legPosition (L : ℝ) [Fact (0 < L)] {n : ℕ}
    (z : ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ)) (i : Fin (n + 1)) : ℝ × ℝ :=
  referenceUV_squareCellLift L z.1 +
    (Fin.cons (0 : ℝ × ℝ) (fun j : Fin n => z.2 j.succ) : Fin (n + 1) → ℝ × ℝ) i

/-- **The unpinned quotient kernel** of a pinned lifted measure: every leg,
the root included, is sampled at its own class; the continuum root is
integrated over the torus. -/
@[expose] noncomputable def referenceTorus_twistedMarkFull
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (τ : Fin (n + 1) → AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (y : Fin (n + 1) → Q[Γ]) : ℂ :=
  ∫ᵛ z, ∏ i : Fin (n + 1), referenceUV_torusTwistedSamplingRow Γ (fun b => τ i b) k
      (referenceTorus_legPosition L z i) (y i)
    ∂[ContinuousLinearMap.mul ℝ ℂ;
      ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)).prod μ
        (ContinuousLinearMap.mul ℝ ℂ)]

/-- **Root pinning.** At root class `0` the unpinned kernel is the row. -/
theorem referenceTorus_twistedMarkFull_cons_zero
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (τ : Fin (n + 1) → AddChar Γ ℂ)
    (k : ℝ × ℝ → ℂ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) (a : Fin n → Q[Γ]) :
    referenceTorus_twistedMarkFull L Γ τ k μ (Fin.cons 0 a) =
      referenceTorus_twistedMarkRow L Γ (fun i b => τ i b) k μ a := by
  unfold referenceTorus_twistedMarkFull referenceTorus_twistedMarkRow
  congr 1
  funext z
  rw [Fin.prod_univ_succ]
  simp [referenceTorus_legPosition]

/-- Translating the root of the product measure by a torus point preserves it. -/
theorem referenceTorus_prod_map_translate (L : ℝ) [Fact (0 < L)] {Y : Type*} [MeasurableSpace Y]
    (μ : VectorMeasure Y ℂ) (c : ReferenceUVSquareTorus L) :
    let ν := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)
    (ν.prod μ (ContinuousLinearMap.mul ℝ ℂ)).map
        (fun z : ReferenceUVSquareTorus L × Y => (z.1 + c, z.2)) =
      ν.prod μ (ContinuousLinearMap.mul ℝ ℂ) := by
  intro ν
  let T : ReferenceUVSquareTorus L × Y → ReferenceUVSquareTorus L × Y := fun z => (z.1 + c, z.2)
  have hT : Measurable T := (measurable_fst.add_const c).prodMk measurable_snd
  by_cases hp : VectorMeasure.HasProd ν μ (ContinuousLinearMap.mul ℝ ℂ)
  · symm
    apply VectorMeasure.prod_eq_of_forall_apply_prod
    intro s t hs ht
    rw [VectorMeasure.map_apply _ hT (hs.prod ht)]
    have hpre : T ⁻¹' (s ×ˢ t) = ((· + c) ⁻¹' s) ×ˢ t := by
      ext z; simp [T]
    rw [hpre, VectorMeasure.prod_apply]
    congr 1
    have hs' : MeasurableSet ((· + c) ⁻¹' s) := measurable_add_const c hs
    simp only [ν]
    rw [withDensityᵥ_apply (integrable_const 1) hs, withDensityᵥ_apply (integrable_const 1) hs']
    simp only [integral_const]
    congr 2
    simp only [Measure.real, Measure.restrict_apply_univ]
    have hc : (fun x : ReferenceUVSquareTorus L => x + c) = fun x => c + x :=
      funext fun x => add_comm x c
    have : (volume : Measure (ReferenceUVSquareTorus L)).IsAddLeftInvariant := by
      change ((volume : Measure (AddCircle L)).prod volume).IsAddLeftInvariant
      infer_instance
    rw [hc, measure_preimage_add]
  · rw [VectorMeasure.prod_eq_zero_of_not_hasProd hp]
    simp

/-- **Translation covariance of the unpinned quotient kernel, with the
class-representative phase (C5).** Let `Γ` be the period group of the torus
(every displacement that vanishes on the torus lies in `Γ`), and let the leg
twists be characters of `Γ` whose product is trivial. For every lattice
displacement `δ`,
`Full(y + [δ]) = (∏ᵢ τᵢ(β(yᵢ, δ))) · Full(y)`. -/
theorem referenceTorus_twistedMarkFull_translate
    (L : ℝ) [Fact (0 < L)] (Γ : AddSubgroup (ℤ × ℤ))
    (hΓ' : ∀ δ : ℝ × ℝ, referenceUV_toSquareTorus L δ = 0 →
      ∃ γ' : Γ, δ = rgIntegerDisplacement γ'.val)
    {n : ℕ} (τ : Fin (n + 1) → AddChar Γ ℂ) (hneutral : ∀ γ : Γ, ∏ i, τ i γ = 1)
    (k : ℝ × ℝ → ℂ) (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (y : Fin (n + 1) → Q[Γ]) (δ : ℤ × ℤ) :
    referenceTorus_twistedMarkFull L Γ τ k μ (fun i => y i + (δ : Q[Γ])) =
      (∏ i, τ i (referenceTorus_classShift Γ (y i) δ)) *
        referenceTorus_twistedMarkFull L Γ τ k μ y := by
  set ν := (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ fun _ => (1 : ℂ)
  set R := fun (i : Fin (n + 1)) (x : ℝ × ℝ) (a : Q[Γ]) =>
    referenceUV_torusTwistedSamplingRow Γ (fun b => τ i b) k x a
  set c : ReferenceUVSquareTorus L := -referenceUV_toSquareTorus L (rgIntegerDisplacement δ)
  let T : ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ) →
      ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ) := fun z => (z.1 + c, z.2)
  have hTemb : MeasurableEmbedding T := by
    let e : ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ) ≃ᵐ
        ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ) :=
      (MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl _)
    exact e.measurableEmbedding
  -- step 1: the shifted classes
  have hstep1 (z : ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ)) :
      (∏ i, R i (referenceTorus_legPosition L z i) (y i + (δ : Q[Γ]))) =
        (∏ i, τ i (referenceTorus_classShift Γ (y i) δ)) *
          ∏ i, R i (referenceTorus_legPosition L z i - rgIntegerDisplacement δ) (y i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := referenceTorus_twistedRow_translate Γ (τ i) k
      (referenceTorus_legPosition L z i - rgIntegerDisplacement δ) (y i) δ
    rw [sub_add_cancel] at h
    exact h
  -- step 2: the translated root
  have hstep2 (z : ReferenceUVSquareTorus L × (Fin (n + 1) → ℝ × ℝ)) :
      (∏ i, R i (referenceTorus_legPosition L z i - rgIntegerDisplacement δ) (y i)) =
        ∏ i, R i (referenceTorus_legPosition L (T z) i) (y i) := by
    have hker : referenceUV_toSquareTorus L
        (referenceUV_squareCellLift L (z.1 + c) -
          (referenceUV_squareCellLift L z.1 - rgIntegerDisplacement δ)) = 0 := by
      have hadd (u v : ℝ × ℝ) : referenceUV_toSquareTorus L (u - v) =
          referenceUV_toSquareTorus L u - referenceUV_toSquareTorus L v := by
        ext <;> simp [referenceUV_toSquareTorus]
      rw [hadd, hadd, referenceUV_squareCellLift_quotient, referenceUV_squareCellLift_quotient]
      simp only [c]
      abel
    obtain ⟨γ', hγ'⟩ := hΓ' _ hker
    have hlift : referenceUV_squareCellLift L (z.1 + c) =
        (referenceUV_squareCellLift L z.1 - rgIntegerDisplacement δ) +
          rgIntegerDisplacement γ'.val := by
      rw [← hγ']; abel
    have hleg (i : Fin (n + 1)) : referenceTorus_legPosition L (T z) i =
        (referenceTorus_legPosition L z i - rgIntegerDisplacement δ) +
          rgIntegerDisplacement γ'.val := by
      simp only [referenceTorus_legPosition, T, hlift]
      abel
    simp_rw [hleg]
    simp only [R, referenceTorus_twistedRow_add_period]
    rw [Finset.prod_mul_distrib, hneutral, one_mul]
  unfold referenceTorus_twistedMarkFull
  change (∫ᵛ z, ∏ i, R i (referenceTorus_legPosition L z i) (y i + (δ : Q[Γ]))
      ∂[ContinuousLinearMap.mul ℝ ℂ; ν.prod μ (ContinuousLinearMap.mul ℝ ℂ)]) =
    (∏ i, τ i (referenceTorus_classShift Γ (y i) δ)) *
      ∫ᵛ z, ∏ i, R i (referenceTorus_legPosition L z i) (y i)
        ∂[ContinuousLinearMap.mul ℝ ℂ; ν.prod μ (ContinuousLinearMap.mul ℝ ℂ)]
  simp_rw [hstep1, hstep2]
  rw [referenceTorus_vectorIntegral_const_mul]
  congr 1
  have hmap := hTemb.integral_map_vectorMeasure (μ := ν.prod μ (ContinuousLinearMap.mul ℝ ℂ))
    (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun z => ∏ i, R i (referenceTorus_legPosition L z i) (y i))
  rw [referenceTorus_prod_map_translate L μ c] at hmap
  exact hmap.symm

end TiltedIsing.Impl.RG
