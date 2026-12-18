-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageExteriorOrdering
import Mathlib.Tactic

/-! # Ordered coefficients under a change of output chart

The ordered coefficient of a word of distinct output generators is the
coefficient of the corresponding exterior monomial, multiplied by the sign
which puts the word in increasing order. This file shows that it is
unchanged when the external generators are pulled back along an injective
relabelling. It is the algebraic step identifying the site-basis ordered
coefficient of the torus series with the window coordinate of a local chart.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A word of distinct generators is a unit multiple of the ordered monomial
on its image. -/
theorem torusFirstStep_monomialWord_eq_sign_smul {N k : ℕ} (u : Fin k → Fin (2 * N))
    (hu : Function.Injective u) :
    ∃ σ : Equiv.Perm (Fin k), ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (u i) (1 : ℂ)) =
      (σ.sign : ℂ) • monomialBasis N (Finset.univ.image u) := by
  let U := Finset.univ.image u
  have hcard : U.card = k := by
    change (Finset.univ.image u).card = k
    rw [Finset.card_image_of_injective _ hu, Finset.card_fin]
  let π : Equiv.Perm (Fin k) :=
    (Finset.orderIsoOfFin U hcard).toEquiv.trans
      ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective u hu).symm)
  have hword : ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (u (π i)) (1 : ℂ)) =
      monomialBasis N U := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ hcard,
      ExteriorAlgebra.ιMulti_family]
    apply congrArg (fun w : Fin k → GeneratorSpace N => ExteriorAlgebra.ιMulti ℂ k w)
    funext j
    simp [π, Equiv.apply_ofInjective_symm, Pi.basisFun_apply] <;> rfl
  refine ⟨π⁻¹, ?_⟩
  have h := AlternatingMap.map_perm (ExteriorAlgebra.ιMulti ℂ k)
    (fun i => (Pi.single (u (π i)) (1 : ℂ) : GeneratorSpace N)) π⁻¹
  have hc : ((fun i => (Pi.single (u (π i)) (1 : ℂ) : GeneratorSpace N)) ∘ ⇑π⁻¹) =
      fun i => Pi.single (u i) (1 : ℂ) := by
    funext i
    simp
  rw [hc, hword] at h
  rw [h]
  simp only [Units.smul_def, Int.cast_smul_eq_zsmul]
  rfl

/-- The coordinate of a distinct word on a different monomial vanishes. -/
theorem torusFirstStep_monomialWord_coord_eq_zero {N k : ℕ} (u : Fin k → Fin (2 * N))
    (hu : Function.Injective u) (S : Finset (Fin (2 * N)))
    (hS : Finset.univ.image u ≠ S) :
    (monomialBasis N).coord S (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (u i) (1 : ℂ))) =
      0 := by
  obtain ⟨σ, hσ⟩ := torusFirstStep_monomialWord_eq_sign_smul u hu
  rw [hσ, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp [Finsupp.single_apply, hS]

/-- Pullback of external generators along an injective relabelling. -/
@[expose] noncomputable def torusFirstStepGeneratorPullback {N d : ℕ}
    (ι : Fin (2 * d) → Fin (2 * N)) : GeneratorSpace N →ₗ[ℂ] GeneratorSpace d :=
  LinearMap.funLeft ℂ ℂ ι

theorem torusFirstStepGeneratorPullback_single {N d : ℕ}
    (ι : Fin (2 * d) → Fin (2 * N)) (hι : Function.Injective ι) (j : Fin (2 * d)) :
    torusFirstStepGeneratorPullback ι (Pi.single (ι j) (1 : ℂ)) = Pi.single j 1 := by
  funext i
  simp only [torusFirstStepGeneratorPullback, LinearMap.funLeft_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [Pi.single_eq_of_ne (hι.ne h), Pi.single_eq_of_ne h]

theorem torusFirstStepGeneratorPullback_single_eq_zero {N d : ℕ}
    (ι : Fin (2 * d) → Fin (2 * N)) (a : Fin (2 * N)) (ha : a ∉ Set.range ι) :
    torusFirstStepGeneratorPullback ι (Pi.single a (1 : ℂ)) = 0 := by
  funext i
  simp only [torusFirstStepGeneratorPullback, LinearMap.funLeft_apply, Pi.zero_apply]
  exact Pi.single_eq_of_ne (fun h => ha ⟨i, h⟩) _

/-- The ordered coefficient of a word of distinct generators is unchanged
under pullback along an injective relabelling of the generators. -/
theorem torusFirstStep_pullback_orderedCoord {N d k : ℕ}
    (ι : Fin (2 * d) → Fin (2 * N)) (hι : Function.Injective ι)
    (w : Fin k → Fin (2 * d)) (hw : Function.Injective w) (Y : Algebra N) :
    (monomialBasis d).coord (Finset.univ.image w)
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (w i) 1)) *
      (monomialBasis d).coord (Finset.univ.image w)
        (ExteriorAlgebra.map (torusFirstStepGeneratorPullback ι) Y) =
    (monomialBasis N).coord (Finset.univ.image (ι ∘ w))
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (ι (w i)) 1)) *
      (monomialBasis N).coord (Finset.univ.image (ι ∘ w)) Y := by
  let U := Finset.univ.image w
  let V := Finset.univ.image (ι ∘ w)
  let c₁ := (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (w i) 1))
  let c₂ := (monomialBasis N).coord V
    (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (ι (w i)) 1))
  let L₁ : Algebra N →ₗ[ℂ] ℂ := c₁ • ((monomialBasis d).coord U ∘ₗ
    (ExteriorAlgebra.map (torusFirstStepGeneratorPullback ι)).toLinearMap)
  let L₂ : Algebra N →ₗ[ℂ] ℂ := c₂ • (monomialBasis N).coord V
  have hιw : Function.Injective (ι ∘ w) := hι.comp hw
  have key (k' : ℕ) (u : Fin k' → Fin (2 * N)) :
      L₁ (ExteriorAlgebra.ιMulti ℂ k' (fun i => Pi.single (u i) 1)) =
        L₂ (ExteriorAlgebra.ιMulti ℂ k' (fun i => Pi.single (u i) 1)) := by
    by_cases hu : Function.Injective u
    swap
    · have hz : ExteriorAlgebra.ιMulti ℂ k' (fun i => (Pi.single (u i) (1 : ℂ) : GeneratorSpace N)) =
          0 := by
        apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
        intro hf
        apply hu
        intro i j hij
        exact hf (by simp only [hij])
      rw [hz, map_zero, map_zero]
    by_cases hr : ∀ i, u i ∈ Set.range ι
    · choose u' hu' using hr
      have hu'inj : Function.Injective u' := by
        intro i j hij
        apply hu
        rw [← hu' i, ← hu' j, hij]
      have hmap : ExteriorAlgebra.map (torusFirstStepGeneratorPullback ι)
          (ExteriorAlgebra.ιMulti ℂ k' (fun i => Pi.single (u i) (1 : ℂ))) =
          ExteriorAlgebra.ιMulti ℂ k' (fun i => Pi.single (u' i) (1 : ℂ)) := by
        rw [ExteriorAlgebra.map_apply_ιMulti]
        congr 1
        funext i
        simp only [Function.comp_apply, ← hu' i]
        exact torusFirstStepGeneratorPullback_single ι hι (u' i)
      have hu_eq : u = ι ∘ u' := funext fun i => (hu' i).symm
      by_cases hU : Finset.univ.image u' = U
      · have hk : k' = k := by
          have h1 : (Finset.univ.image u').card = k' := by
            rw [Finset.card_image_of_injective _ hu'inj, Finset.card_fin]
          have h2 : U.card = k := by
            change (Finset.univ.image w).card = k
            rw [Finset.card_image_of_injective _ hw, Finset.card_fin]
          rw [hU] at h1
          omega
        subst hk
        have hmem (i : Fin k') : u' i ∈ Set.range w := by
          have : u' i ∈ U := hU ▸ Finset.mem_image_of_mem u' (Finset.mem_univ i)
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp this
          exact ⟨j, hj⟩
        let f : Fin k' → Fin k' := fun i => (Equiv.ofInjective w hw).symm ⟨u' i, hmem i⟩
        have hf : ∀ i, w (f i) = u' i := fun i => by
          simp only [f]
          exact congrArg Subtype.val ((Equiv.ofInjective w hw).apply_symm_apply ⟨u' i, hmem i⟩)
        have hfinj : Function.Injective f := by
          intro i j hij
          apply hu'inj
          rw [← hf i, ← hf j, hij]
        let ρ : Equiv.Perm (Fin k') := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        have hρ : ∀ i, w (ρ i) = u' i := hf
        change c₁ * (monomialBasis d).coord U (ExteriorAlgebra.map
            (torusFirstStepGeneratorPullback ι) _) = c₂ * (monomialBasis N).coord V _
        rw [hmap]
        have h1 := torusFirstStep_imageOrderedExteriorSign w hw ρ
        have h2 := torusFirstStep_imageOrderedExteriorSign (ι ∘ w) hιw ρ
        simp only [hρ] at h1
        simp only [Function.comp_apply, hρ] at h2
        rw [hu_eq]
        change c₁ * _ = c₂ * (monomialBasis N).coord V
          (ExteriorAlgebra.ιMulti ℂ k' fun i => Pi.single (ι (u' i)) 1)
        exact h1.trans h2.symm
      · have hV : Finset.univ.image u ≠ V := by
          intro hV
          apply hU
          apply Finset.image_injective hι
          change Finset.image ι (Finset.univ.image u') = Finset.image ι (Finset.univ.image w)
          rw [Finset.image_image, Finset.image_image, ← hu_eq]
          exact hV
        change c₁ * (monomialBasis d).coord U (ExteriorAlgebra.map
            (torusFirstStepGeneratorPullback ι) _) = c₂ * (monomialBasis N).coord V _
        rw [hmap, torusFirstStep_monomialWord_coord_eq_zero u' hu'inj U hU,
          torusFirstStep_monomialWord_coord_eq_zero u hu V hV, mul_zero, mul_zero]
    · push_neg at hr
      obtain ⟨i₀, hi₀⟩ := hr
      have hmap : ExteriorAlgebra.map (torusFirstStepGeneratorPullback ι)
          (ExteriorAlgebra.ιMulti ℂ k' (fun i => Pi.single (u i) (1 : ℂ))) = 0 := by
        rw [ExteriorAlgebra.map_apply_ιMulti]
        apply AlternatingMap.map_coord_zero _ i₀
        exact torusFirstStepGeneratorPullback_single_eq_zero ι (u i₀) hi₀
      have hV : Finset.univ.image u ≠ V := by
        intro hV
        have hmem : u i₀ ∈ V := hV ▸ Finset.mem_image_of_mem u (Finset.mem_univ i₀)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        exact hi₀ ⟨w j, hj⟩
      change c₁ * (monomialBasis d).coord U (ExteriorAlgebra.map
          (torusFirstStepGeneratorPullback ι) _) = c₂ * (monomialBasis N).coord V _
      rw [hmap, map_zero, mul_zero, torusFirstStep_monomialWord_coord_eq_zero u hu V hV,
        mul_zero]
  have hL : L₁ = L₂ := by
    apply (monomialBasis N).ext
    intro S
    have hS : monomialBasis N S = ExteriorAlgebra.ιMulti ℂ S.card
        (fun i => Pi.single (S.orderEmbOfFin rfl i) (1 : ℂ)) := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family]
      apply congrArg (fun w : Fin S.card → GeneratorSpace N => ExteriorAlgebra.ιMulti ℂ S.card w)
      funext j
      simp [Pi.basisFun_apply] <;> rfl
    rw [hS]
    exact key _ _
  exact LinearMap.congr_fun hL Y

end TiltedIsing.Impl.RG
