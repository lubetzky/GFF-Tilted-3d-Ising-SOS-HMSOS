-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialTrimBound
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Tactic

/-! # Planar sampled reference kernels and their initial marks

§5.7.3 [`sec:height-gaussianity`]. The integrated reference ultraviolet
kernels, which enter the Lean argument as initial marks, are bulk objects: when the expansions
are restarted at scale `J` in the proof of Proposition 5.56 [`prop:smooth-source-cumulants`], the part
with pure local vertices, common reference coefficients and linear dressed lines is the same
multilinear functional on the lattice and in the continuum by
Lemma 5.19 [`lem:all-order-reference-sampling`], which concerns bulk localized trees built from
linear propagators and local reference vertices. On the dimer torus the marks are the
gauged periodizations of these planar kernels.

This file builds the bulk kernel from a planar coefficient family. A
family `μ n ℓ` assigns to every word `ℓ : Fin (n + 1) → Fin 4` of
colour/flavour labels a complex measure on the continuum positions of the
`n + 1` legs. Leg `i` is sampled at the lattice site `y i` through the
interpolation kernel `k`, and the common continuum translation `w` is
integrated over the plane:
`S(y) = ∫ w, ∫ u, ∏ᵢ k(w + uᵢ - yᵢ) dμ(u)`.
This is invariant under lattice translations
(`referencePlanar_sampledValue_translate`). The kernel of the lattice
fields carries in addition the Fermi phase `e^{i mᵢ·yᵢ}` of every leg,
`mᵢ = infraredSignedMomentum ℓᵢ (p (flavour ℓᵢ))`, and the factorial
`(n + 1)!` that converts the permutation average to the normalization
`(n!)⁻¹ Σ K ∏ φ`. The bulk kernel is `JetKernel.ofRelative`
of these relative coefficients; the initial mark is its trim at scale
`0`, irrelevant.

Nothing here depends on the torus, on the twist or on the reference model:
the planar reference family is one instance of `μ`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The planar sampled value of a complex measure on continuum leg
positions: every leg is sampled at its lattice site through `k`, and the
common continuum translation is integrated over the plane. -/
@[expose] noncomputable def referencePlanar_sampledValue (k : ℝ × ℝ → ℂ) {m : ℕ}
    (μ : VectorMeasure (Fin m → ℝ × ℝ) ℂ) (y : Fin m → ℤ × ℤ) : ℂ :=
  ∫ w : ℝ × ℝ, ∫ᵛ u, ∏ i, k (w + u i - rgIntegerDisplacement (y i))
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- The lattice embedding is additive. -/
theorem referencePlanar_rgIntegerDisplacement_add (x y : ℤ × ℤ) :
    rgIntegerDisplacement (x + y) = rgIntegerDisplacement x + rgIntegerDisplacement y := by
  ext <;> simp [rgIntegerDisplacement]

/-- The planar sampled value is invariant under lattice translations. -/
theorem referencePlanar_sampledValue_translate (k : ℝ × ℝ → ℂ) {m : ℕ}
    (μ : VectorMeasure (Fin m → ℝ × ℝ) ℂ) (y : Fin m → ℤ × ℤ) (c : ℤ × ℤ) :
    referencePlanar_sampledValue k μ (fun i => y i + c) =
      referencePlanar_sampledValue k μ y := by
  unfold referencePlanar_sampledValue
  let G : ℝ × ℝ → ℂ := fun w => ∫ᵛ u, ∏ i, k (w + u i - rgIntegerDisplacement (y i))
    ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  have hG : (fun w : ℝ × ℝ => ∫ᵛ u, ∏ i, k (w + u i - rgIntegerDisplacement (y i + c))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = fun w => G (w - rgIntegerDisplacement c) := by
    funext w
    simp only [G, referencePlanar_rgIntegerDisplacement_add]
    congr 1
    funext u
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    abel
  rw [hG]
  exact integral_sub_right_eq_self G (rgIntegerDisplacement c)

/-- The Fermi momentum carried by a field of label `l`: the flavour
Fermi point, with sign `+` on black and `-` on white labels (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def referencePlanar_legMomentum (p : Fin 2 → ℝ × ℝ) (l : Fin 4) :
    ℝ × ℝ :=
  infraredSignedMomentum l (p (infraredLabelFlavor l))

/-- The leg momenta of a jet word add up to its total Fermi momentum. -/
theorem referencePlanar_legMomentum_sum (p : Fin 2 → ℝ × ℝ) {n : ℕ} (a : Fin n → JetLeg) :
    ∑ i, referencePlanar_legMomentum p (a i).1 = jetWordMomentum p a := rfl

/-- The relative coefficients of the planar sampled kernel. On a
derivative-free word they are `(n + 1)!` times the sampled value of the
measure of the colour/flavour word, times the Fermi phase of every leg;
words carrying a derivative label have coefficient `0`. -/
@[expose] noncomputable def referencePlanar_markRelative (p : Fin 2 → ℝ × ℝ)
    (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) :
    (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ := by
  classical
  exact fun n a y =>
    if ∀ i, (a i).2 = JetMultiIndex.zero then
      ((n + 1).factorial : ℂ) * referencePlanar_sampledValue k (μ n fun i => (a i).1) y.val *
        ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (a i).1) (y.val i)
    else 0

/-- The planar sampled bulk kernel: the covariant restoration and exterior
projection of the relative coefficients. -/
@[expose] noncomputable def referencePlanar_sampledKernel (p : Fin 2 → ℝ × ℝ)
    (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) :
    JetKernel p :=
  JetKernel.ofRelative p (referencePlanar_markRelative p k μ)

variable [JetSamplingKernel]

/-- The planar initial mark: the trim at scale `0` of the planar
sampled kernel (`I₀ = 𝓡₀ 𝖭 V₀`). -/
@[expose] noncomputable def referencePlanar_initialMark (D : InfraredShellData)
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) :
    JetKernel p :=
  (referencePlanar_sampledKernel p k μ).trim D 0

/-- Planar initial marks are irrelevant: quadratic
sectors carry two derivatives, quartic sectors one, and cross-flavour
quadratic sectors vanish. -/
theorem referencePlanar_initialMark_isIrrelevant (D : InfraredShellData)
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) :
    (referencePlanar_initialMark D p k μ).IsIrrelevant :=
  JetKernel.trim_isIrrelevant _ D 0

/-! ## Statement

* Source: §5.7.3 [`sec:height-gaussianity`] (the initial remainders and the integrated ultraviolet shells are estimated at the starting scale), read with
 (the marks are the gauged periodizations of the PLANAR
 sampled reference ultraviolet kernels) and (all orders, full
 Gaussian potential); 
* Lean: `referencePlanar_sampledValue`, `referencePlanar_markRelative`,
 `referencePlanar_sampledKernel`, `referencePlanar_initialMark`
 (definitions); `referencePlanar_sampledValue_translate`,
 `referencePlanar_initialMark_isIrrelevant` (theorems, no premise).
* Conventions: lattice sites embed by `rgIntegerDisplacement` (lattice
 units, as for the torus marks); labels are colour/flavour labels ( maps
 the reference fields to them); the factorial is the normalization; the Fermi phase of a leg is its signed flavour
 momentum, so the restored kernel obeys the `JetKernel` translation law
 with the full word momentum.
* Premises: none. The measure family is arbitrary; the reference instance
 and its bounds are separate.
-/

end TiltedIsing.Impl.RG
