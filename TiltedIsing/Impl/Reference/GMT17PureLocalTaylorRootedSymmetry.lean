-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteScale

/-! # Rooted activities under signed relabelling

The ordered exterior basis can acquire both the signs of the generators
and the sign of their reordering. Both drop out of the absolute
coefficient at the translated support.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

open scoped ENNReal

variable {d : ℕ}

private theorem map_monomialBasis_signedPerm
    (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (e : Equiv.Perm (Fin (2*d))) (a : Fin (2*d) → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hF : ∀ i, F (Pi.single i 1) = a i • Pi.single (e i) 1)
    (S : Finset (Fin (2*d))) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ExteriorAlgebra.map F (monomialBasis d S) =
      u • monomialBasis d (S.map e.toEmbedding) := by
  let f (i : Fin S.card) := e (S.orderEmbOfFin rfl i)
  have hf : Function.Injective f := e.injective.comp (S.orderEmbOfFin rfl).injective
  have hcard : (S.map e.toEmbedding).card = S.card := Finset.card_map _
  obtain ⟨s, hs⟩ := prod_ι_single_eq_sign_smul (S.map e.toEmbedding) S.card hcard f hf
    (fun i => Finset.mem_map.mpr ⟨_, S.orderEmbOfFin_mem rfl i, rfl⟩)
  refine ⟨(∏ i : Fin S.card, a (S.orderEmbOfFin rfl i)) * ((s : ℤ) : ℂ), ?_, ?_⟩
  · rw [norm_mul, norm_prod]
    rcases Int.units_eq_one_or s with hs | hs <;> simp [ha, hs]
  · rw [monomialBasis_eq_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
    have hmap :
        (F ∘ fun i => (Pi.single (S.orderEmbOfFin rfl i) 1 : GeneratorSpace d)) =
          fun i => a (S.orderEmbOfFin rfl i) • (Pi.single (f i) 1 : GeneratorSpace d) :=
      funext fun i => hF _
    rw [hmap, AlternatingMap.map_smul_univ, ExteriorAlgebra.ιMulti_apply, hs, smul_smul]

/-- A unit-modulus signed permutation reindexes the absolute coefficients
of an arbitrary exterior polynomial. -/
theorem norm_repr_map_signedPerm
    (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (e : Equiv.Perm (Fin (2*d))) (a : Fin (2*d) → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hF : ∀ i, F (Pi.single i 1) = a i • Pi.single (e i) 1)
    (Y : Algebra d) (S : Finset (Fin (2*d))) :
    ‖(monomialBasis d).repr (ExteriorAlgebra.map F Y) (S.map e.toEmbedding)‖ =
      ‖(monomialBasis d).repr Y S‖ := by
  classical
  choose u hu hu' using map_monomialBasis_signedPerm F e a ha hF
  conv_lhs => rw [← (monomialBasis d).sum_repr Y]
  simp only [map_sum, map_smul, hu', smul_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single S]
  · rw [ite_eq_left rfl, mul_one, norm_mul, hu, mul_one]
  · intro T _ hTS
    rw [ite_eq_right (fun h => hTS (Finset.map_injective _ h)), mul_zero]
  · simp

/-- The rooted activity is preserved by a signed permutation that
preserves the derivative order and carries the support weight along. -/
theorem rootedJetActivity_map_signedPerm
    (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (e : Equiv.Perm (Fin (2*d))) (a : Fin (2*d) → ℂ) (ha : ∀ i, ‖a i‖ = 1)
    (hF : ∀ i, F (Pi.single i 1) = a i • Pi.single (e i) 1)
    (s : ℝ) (order : Fin (2*d) → ℕ) (w : Finset (Fin (2*d)) → ℝ≥0∞)
    (ho : ∀ i, order (e i) = order i) (hw : ∀ S, w (S.map e.toEmbedding) = w S)
    (Y : Algebra d) (g : Fin (2*d)) :
    rootedJetActivity s order w (ExteriorAlgebra.map F Y) (e g) =
      rootedJetActivity s order w Y g := by
  classical
  unfold rootedJetActivity
  rw [Finset.sum_filter, Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.finsetCongr e) _ _ (fun S => ?_)
  have hmem : e g ∈ S.map e.toEmbedding ↔ g ∈ S := Finset.mem_map' e.toEmbedding
  by_cases h : g ∈ S
  · simp only [h, hmem.mpr h, ite_true, Equiv.finsetCongr_apply, Finset.card_map, Finset.sum_map,
      Equiv.toEmbedding_apply, ho, hw, norm_repr_map_signedPerm F e a ha hF Y S]
  · have h' : ¬e g ∈ S.map e.toEmbedding := fun h' => h (hmem.mp h')
    simp only [Equiv.finsetCongr_apply, h, h', ite_false]

end TiltedIsing.Impl.Reference.SiteCluster
