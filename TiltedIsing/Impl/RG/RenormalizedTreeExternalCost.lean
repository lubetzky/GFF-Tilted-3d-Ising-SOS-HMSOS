-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeVertexMajorant
import Mathlib.Tactic

/-!
# Unit external extraction cost in the actual GN vertex

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The distinct external occurrence coordinates are in
ascending order, so their exterior coefficient is exactly one, including
the vacuum degree. No degree-dependent constant is lost when applying
the finite Wick majorant inside the recursive expansion.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The actual ordered external wedge is exactly the basis monomial
selected in renormalizedVertexCumulant, in every degree. -/
theorem renormalizedExternalVectors_monomial (n : ℕ) :
    ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n) =
      monomialBasis n (renormalizedExternalMonomial n) := by
  let e : Fin n ↪o Fin (2 * n) :=
    OrderEmbedding.ofStrictMono (fun i => i.castLE (by omega)) (fun _ _ h => h)
  have hs : (renormalizedExternalMonomial n).card = n := by
    change (Finset.univ.image e).card = n
    rw [Finset.card_image_of_injective _ e.injective]
    simp
  have he : (renormalizedExternalMonomial n).orderEmbOfFin hs = e := by
    symm
    apply Finset.orderEmbOfFin_unique' hs
    intro i
    change e i ∈ Finset.univ.image e
    exact Finset.mem_image_of_mem e (Finset.mem_univ i)
  have he' : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (s := renormalizedExternalMonomial n) hs) = e := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact he
  symm
  change (Pi.basisFun ℂ (Fin (2 * n))).ExteriorAlgebra (renormalizedExternalMonomial n) = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * n))) hs,
    ExteriorAlgebra.ιMulti_family, he']
  congr 1
  funext i
  simp only [Function.comp_apply, Pi.basisFun_apply, renormalizedExternalVectors]
  congr 1

/-- External extraction pays exactly one, uniformly in every field
degree and also at degree zero (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[simp] theorem renormalizedExternalExtractionCost_eq_one (n : ℕ) :
    renormalizedExternalExtractionCost n = 1 := by
  rw [renormalizedExternalExtractionCost, renormalizedExternalVectors_monomial]
  simp [Module.Basis.coord_apply]

/-- The actual field-selected vertex has its positive Wick bound with
no exterior coefficient cost and no extra premise (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedVertexCumulant_wick_bound
    (history : RenormalizedPrescribedHistory) (h : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
      (heven : ∀ i, Even (a.words i).length) (black white : Fin q → Fin 2)
      (x : RenormalizedPositions (q + q + n)),
      ‖renormalizedVertexCumulant a (renormalizedVertexCovariance history h black white x)‖ ≤
        renormalizedVertexWickMajorant a (renormalizedVertexCovariance history h black white x)
          (C * Real.sqrt (infraredScale (history.shellData h) h)) := by
  obtain ⟨C, hC, hb⟩ := renormalizedVertexCumulant_wick_majorant history h
  refine ⟨C, hC, ?_⟩
  intro s q n a heven black white x
  simpa only [renormalizedExternalExtractionCost_eq_one, mul_one] using hb a heven black white x

end TiltedIsing.Impl.RG
