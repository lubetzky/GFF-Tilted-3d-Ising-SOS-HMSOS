-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchBlocks
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePlanarPatch
import Mathlib.Tactic

/-! # The principal patch stencil on a common lifted history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51

/-- A complete row of the original patch evaluates a lifted site function
at the three physical neighbours, with their original direction coefficients.
The function may be a bare covariance column, a section correction column,
or a coefficient of the compensator jet. -/
theorem uvPrincipalPatchRow_eq_stencil
    {T : RGTorusShape} (y : Fin 3 → ℂ) (weight : LiquidHoneycombWeights)
    {n t : ℕ} (P : RGTorusPatchSupport T n t) (x z : Fin n → HexCoord)
    (hx : ∀ i, (x i : HexCoord ⧸ rgPeriodLattice T.basis) = (P.black i).val.1)
    (hz : ∀ l, (z l : HexCoord ⧸ rgPeriodLattice T.basis) = (P.white l).val.1)
    (i : Fin n) (hi : P.patch i ≠ none)
    (hcomplete : ∀ d, ∃ l, P.patch l = P.patch i ∧ z l = x i + honeycombOffset d)
    (f : HexCoord → ℂ) :
    let K := torusEntropyPatches_actualBerezinPatchKernel T weight y
    (∑ l, rgTorusPatchMatrix P K i l * f (z l)) =
      ∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * y d * f (x i + honeycombOffset d) := by
  classical
  intro K
  let ix := rgBerezinCoordinateIndex T
  let b := ix.symm (P.black i).val.1
  let v (l : Fin n) := ix.symm (P.white l).val.1
  let hit (l : Fin n) (d : Fin 3) :=
    P.patch l = P.patch i ∧ (rgBerezinOrbitPair (rgBerezinEdgeAt b d)).2 = v l
  let c (d : Fin 3) := rgBerezinEdgeCoefficient T weight y (rgBerezinEdgeAt b d)
  have hentry (l : Fin n) : rgTorusPatchMatrix P K i l =
      ∑ d : Fin 3, if hit l d then c d else 0 := by
    by_cases hp : P.patch l = P.patch i
    · simp [K,rgTorusPatchMatrix,hi,hp,hit,c,
        torusEntropyPatches_actualBerezinPatchKernel,b,v,ix,
        rgBerezinTorusKernel_apply_eq_directions]
    · simp [K,rgTorusPatchMatrix,hi,hp,hit]
  have he (d : Fin 3) :
      rgBerezinWhiteEndpoint (rgBerezinEdgeAt b d) =
        quotientNeighbor (rgPeriodLattice T.basis) (P.black i).val d := by
    have hb : rgBerezinBlackEndpoint (rgBerezinEdgeAt b d) = (P.black i).val := by
      change (ix (ix.symm (P.black i).val.1), true) = (P.black i).val
      exact Prod.ext (ix.apply_symm_apply _) (P.black i).property.symm
    change quotientNeighbor (rgPeriodLattice T.basis) (rgBerezinBlackEndpoint (rgBerezinEdgeAt b d)) d = _
    rw [hb]
  simp_rw [hentry,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  obtain ⟨l,hl,hld⟩ := hcomplete d
  have ht : hit l d := by
    refine ⟨hl,?_⟩
    change ix.symm (rgBerezinWhiteEndpoint (rgBerezinEdgeAt b d)).1 = _
    congr 1
    rw [he]
    simp only [quotientNeighbor,(P.black i).property,ite_true]
    rw [← hz l, hld,← hx i]
    rfl
  rw [Finset.sum_eq_single l]
  · rw [ite_eq_left ht, hld]
    rfl
  · intro k _ hk
    have hn : ¬hit k d := by
      intro hh
      have heq := ix.symm.injective (hh.2.symm.trans ht.2)
      apply hk
      apply P.white_injective
      apply Subtype.ext
      exact Prod.ext heq ((P.white k).property.trans (P.white l).property.symm)
    simp [hn]
  · simp

/-- Read the complete stencil in the full original history order, before
deleting selected slots or taking the residual determinant. -/
theorem uvPrincipalLeftPatch_mul_eq_stencil
    {T : RGTorusShape} (y : Fin 3 → ℂ) (weight : LiquidHoneycombWeights)
    {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {n t : V → ℕ}
    (P : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (e : Fin q ≃ Σ v, Fin (n v)) (x z : ∀ v, Fin (n v) → HexCoord)
    (hx : ∀ v i, (x v i : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).black i).val.1)
    (hz : ∀ v l, (z v l : HexCoord ⧸ rgPeriodLattice T.basis) = ((P v).white l).val.1)
    (C : Matrix (Fin q) (Fin q) ℂ) (f : Fin q → HexCoord → ℂ)
    (hC : ∀ i k, C i k = f k (z (e i).1 (e i).2))
    (v : V) (i : Fin (n v)) (hi : (P v).patch i ≠ none)
    (hcomplete : ∀ d, ∃ l, (P v).patch l = (P v).patch i ∧ z v l = x v i + honeycombOffset d)
    (k : Fin q) :
    (vacuumFirstChangeLeftPatch P e weight y * C) (e.symm ⟨v,i⟩) k =
      ∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * y d * f k (x v i + honeycombOffset d) := by
  rw [vacuumFirstChangeLeftPatch_mul_apply P e weight y C v i k]
  refine Eq.trans ?_ (uvPrincipalPatchRow_eq_stencil y weight (P v) (x v) (z v)
    (hx v) (hz v) i hi hcomplete (f k))
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  exact (hC (e.symm ⟨v,l⟩) k).trans
    (congrArg (fun u : Σ v, Fin (n v) => f k (z u.1 u.2)) (e.apply_symm_apply ⟨v,l⟩))

/-- Every single choice of lifts of the finite site set has a seam in
any nonzero direction. Consequently, the three-neighbour identity
must use compatibility for each original patch on its own carrier. -/
theorem uvPrincipalSiteLift_exists_neighbour_seam
    {Q : Type*} [Fintype Q] [Nonempty Q] [AddGroup Q]
    (o : Q → HexCoord) (periodStep : Q) (step : HexCoord) (hstep : step ≠ 0) :
    ∃ i, o (i + periodStep) ≠ o i + step := by
  classical
  by_contra! h
  have hsum : (∑ i, o (i + periodStep)) = ∑ i, o i :=
    Equiv.sum_comp (Equiv.addRight periodStep) o
  simp_rw [h] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    add_eq_left] at hsum
  have hN : (Fintype.card Q : ℤ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Q ≠ 0)
  apply hstep
  apply Prod.ext
  · have hfirst := congrArg Prod.fst hsum
    change Fintype.card Q • step.1 = (0 : ℤ) at hfirst
    exact (mul_eq_zero.mp (by simpa only [nsmul_eq_mul] using hfirst)).resolve_left hN
  · have hsecond := congrArg Prod.snd hsum
    change Fintype.card Q • step.2 = (0 : ℤ) at hsecond
    exact (mul_eq_zero.mp (by simpa only [nsmul_eq_mul] using hsecond)).resolve_left hN

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
