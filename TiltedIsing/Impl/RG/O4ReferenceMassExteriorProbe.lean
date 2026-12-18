-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceMassPhysicalMoments
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Signed two-leg probes on an exterior coordinate chart

§5.7.1 [`sec:sharp-source-flow`]. A two-coordinate restriction retains the order of
the bilinear. It reads one oriented monomial and kills every other
exterior component.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Grassmann

private theorem exteriorBasis_pair {n : ℕ} {i j : Fin n} (h : i < j) :
    (Pi.basisFun ℂ (Fin n)).ExteriorAlgebra {i,j} =
      ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ)) * ExteriorAlgebra.ι ℂ (Pi.single j (1 : ℂ)) := by
  have hcard : ({i,j} : Finset (Fin n)).card = 2 := Finset.card_pair h.ne
  have hmono : StrictMono (![i,j] : Fin 2 → Fin n) :=
    Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; simpa using h
  let f : Fin 2 ↪o Fin n := OrderEmbedding.ofStrictMono _ hmono
  have hOrder : ({i,j} : Finset (Fin n)).orderEmbOfFin hcard = f :=
    (Finset.orderEmbOfFin_unique' hcard (f := f) (fun x => by
      fin_cases x <;> simp [f])).symm
  rw [ExteriorAlgebra.basis_apply_ofCard _ hcard, ExteriorAlgebra.ιMulti_family,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti ℂ 2 (Pi.basisFun ℂ (Fin n) ∘
    ({i,j} : Finset (Fin n)).orderEmbOfFin hcard) = _
  rw [hOrder, ExteriorAlgebra.ιMulti_apply]
  simp [List.ofFn_succ, f, Pi.basisFun_apply]

/-- Pull back a two-leg coefficient through an exterior map whose two
tested rows select distinct original fields. The first tested row
selects the second original field, so the sign is that of the original
ordered pair multiplied by minus the two row factors. -/
theorem o4ExteriorPair_coord_of_rows {n d : ℕ} {i j : Fin n}
    {p q : Fin (2*d)} (hpq : p < q) (hij : i ≠ j)
    (T : (Fin n → ℂ) →ₗ[ℂ] GeneratorSpace d) (u v : ℂ)
    (hblack : ∀ k, T (Pi.single k 1) p = if k = j then u else 0)
    (hwhite : ∀ k, T (Pi.single k 1) q = if k = i then v else 0)
    (X : ExteriorAlgebra ℂ (Fin n → ℂ)) :
    (monomialBasis d).coord {p,q} (ExteriorAlgebra.map T X) =
      (-(u*v) * (if i < j then 1 else -1)) •
        ((Pi.basisFun ℂ (Fin n)).ExteriorAlgebra.coord {i,j}) X := by
  classical
  let b := Pi.basisFun ℂ (Fin n)
  let c := (monomialBasis d).coord {p,q}
  have hcoord (x y : Fin n) :
      c (ExteriorAlgebra.map T
        (ExteriorAlgebra.ι ℂ (Pi.single x (1 : ℂ)) *
          ExteriorAlgebra.ι ℂ (Pi.single y (1 : ℂ)))) =
        (if x = j then u else 0) * (if y = i then v else 0) -
          (if x = i then v else 0) * (if y = j then u else 0) := by
    rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
    exact (coord_pair_ι_mul_ι hpq _ _).trans (by rw [hblack,hwhite,hwhite,hblack])
  have hl : c.comp (ExteriorAlgebra.map T).toLinearMap =
      (-(u*v) * (if i < j then 1 else -1)) • b.ExteriorAlgebra.coord {i,j} := by
    apply b.ExteriorAlgebra.ext
    intro U
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
    have hc : b.ExteriorAlgebra.coord {i,j} (b.ExteriorAlgebra U) =
        if U = {i,j} then 1 else 0 := by
      simp [Module.Basis.coord_apply, Finsupp.single_apply]
    rw [hc]
    by_cases hU : U = {i,j}
    · subst U
      rw [if_pos rfl]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [exteriorBasis_pair h, hcoord]
        simp [h, hij, hij.symm]
        <;> ring
      · rw [show b.ExteriorAlgebra {i,j} = b.ExteriorAlgebra {j,i} by
          rw [Finset.pair_comm], exteriorBasis_pair h, hcoord]
        simp [not_lt_of_gt h, hij, hij.symm]
    · rw [if_neg hU, smul_zero]
      by_cases hcard : U.card = 2
      · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hcard
        have hz (x y : Fin n) (h : ({x,y} : Finset (Fin n)) ≠ {i,j}) :
            c (ExteriorAlgebra.map T
              (ExteriorAlgebra.ι ℂ (Pi.single x (1 : ℂ)) *
                ExteriorAlgebra.ι ℂ (Pi.single y (1 : ℂ)))) = 0 := by
          have ha : ¬(x = j ∧ y = i) := by rintro ⟨rfl,rfl⟩; exact h (Finset.pair_comm _ _)
          have hb : ¬(x = i ∧ y = j) := by rintro ⟨rfl,rfl⟩; exact h rfl
          rw [hcoord]
          have hzero (x y : Fin n) (u v : ℂ) (h : ¬(x = j ∧ y = i)) :
              (if x = j then u else 0) * (if y = i then v else 0) = 0 := by
            by_cases hx : x = j
            · rw [ite_eq_left hx, ite_eq_right (fun hy => h ⟨hx,hy⟩), mul_zero]
            · simp [hx]
          rw [hzero x y u v ha, mul_comm, hzero y x u v (fun h => hb ⟨h.2,h.1⟩), sub_zero]
        rcases lt_or_gt_of_ne hxy with h | h
        · rw [exteriorBasis_pair h]
          exact hz x y hU
        · rw [Finset.pair_comm, exteriorBasis_pair h]
          exact hz y x (fun he => hU ((Finset.pair_comm _ _).trans he))
      · rw [ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
          Set.powersetCard.ofFinEmbEquiv_symm_apply, ExteriorAlgebra.map_apply_ιMulti]
        apply coord_ιMulti_eq_zero_of_card_ne
        rwa [Finset.card_pair hpq.ne, ne_comm]
  exact LinearMap.congr_fun hl X

end TiltedIsing.Impl.RG
