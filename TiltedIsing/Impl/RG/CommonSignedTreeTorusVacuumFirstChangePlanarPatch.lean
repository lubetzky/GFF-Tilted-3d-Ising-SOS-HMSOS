-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePlanarMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeQuotientStencil
import Mathlib.Tactic

/-! # The principal covariance under the actual lifted patch matrix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- A complete row of the actual torus patch matrix acts on the
principal covariance by the three physical neighbours in the same
endpoint lift. Every direction keeps its label even on the quotient. -/
theorem physicalVacuumFirstChange_planarPatchRow_eq
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (weight : LiquidHoneycombWeights)
    {n t : ℕ} (P : RGTorusPatchSupport T n t) (x z : Fin n → HexCoord)
    (hx : ∀ i, (x i : HexCoord ⧸ rgPeriodLattice T.basis) = (P.black i).val.1)
    (hz : ∀ l, (z l : HexCoord ⧸ rgPeriodLattice T.basis) = (P.white l).val.1)
    (i : Fin n) (hi : P.patch i ≠ none)
    (hcomplete : ∀ d, ∃ l, P.patch l = P.patch i ∧ z l = x i + honeycombOffset d)
    (q : HexCoord) :
    let K := torusEntropyPatches_actualBerezinPatchKernel T weight y
    (∑ l, rgTorusPatchMatrix P K i l * physicalVacuumNativeSiteImage S O j (z l) q 0) =
      ∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * y d *
        physicalVacuumNativeSiteImage S O j (x i + honeycombOffset d) q 0 := by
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
    change (quotientNeighbor (rgPeriodLattice T.basis) (P.black i).val d).1 = (P.white l).val.1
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

end TiltedIsing.Impl.RG.Packet3

