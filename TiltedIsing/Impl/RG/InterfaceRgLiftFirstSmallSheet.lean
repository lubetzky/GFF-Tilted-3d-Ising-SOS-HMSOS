-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgGeometricLift
public import TiltedIsing.Impl.Interface.InterfaceInputSmallPattern
import TiltedIsing.Impl.Interface.InterfaceBallPattern
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # The small centroid-ball lift is a full diagonal component -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

local instance liftFirstSmallSheetTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance liftFirstSmallSheetVertexEq (n a b : ℕ+) : DecidableEq (QuotientHexVertex (diagonalLattice n a b)) :=
  Classical.decEq _

/-- A bounded connected planar edge pattern is the entire component of
its projected support when the ball enlarged by one edge embeds. The
component has trivial stabilizer because the planar pattern is finite. -/
theorem auxiliaryLiftFirst_boundedSheet {n a b : ℕ+}
    (P : TorusPartialMatching (diagonalLattice n a b))
    (T : Finset (HexVertex × HexVertex))
    (hquot : quotientHex (diagonalLattice n a b) '' (triangleSupport T : Set HexVertex) = P.support)
    (hS : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected)
    (center : DiagonalPoint) (r : ℝ) (hr : 6 * (r + 1) < (n : ℕ))
    (hball : ∀ v ∈ triangleSupport T, periodDistance true (triangleCenter v) center ≤ r) :
    ∃ root : P.liftSupport,
      (triangleSupport T : Set HexVertex) = P.liftComponent root ∧ P.componentStabilizer root = ⊥ := by
  let Λ := diagonalLattice n a b
  let S : Set HexVertex := triangleSupport T
  have hsub : S ⊆ P.liftSupport := by
    intro v hv
    change quotientHex Λ v ∈ P.support
    rw [← hquot]
    exact Set.mem_image_of_mem _ hv
  have closed {u v : HexVertex} (hu : u ∈ S) (hv : v ∈ P.liftSupport)
      (huv : honeycomb.Adj u v) : v ∈ S := by
    obtain ⟨w, hw, hwv⟩ : quotientHex Λ v ∈ quotientHex Λ '' S := hquot.symm ▸ hv
    have hvball : periodDistance true (triangleCenter v) center ≤ r + 1 := by
      have hd := periodDistance_diagonal_triangle (triangleCenter v) (triangleCenter u) center
      have hs := honeycomb_triangleCenter_step huv
      linarith [hball u hu]
    have hwball : periodDistance true (triangleCenter w) center ≤ r + 1 := by
      linarith [hball w hw]
    have eq := quotientHex_injOn_centerBall center (r + 1)
      hr hwball hvball hwv
    exact eq ▸ hw
  obtain ⟨r⟩ := hS.nonempty
  let root : P.liftSupport := ⟨r.val, hsub r.property⟩
  have stay {w : HexVertex}
      (chain : Relation.ReflTransGen (BallAdj honeycomb P.liftSupport) r.val w) : w ∈ S := by
    induction chain with
    | refl => exact r.property
    | tail _ step ih => exact closed ih step.2.1 step.2.2
  have eq : S = P.liftComponent root := by
    ext v
    constructor
    · intro hv
      have chain := rtg_of_reachable_induce honeycomb (hS r ⟨v, hv⟩)
      refine ⟨hsub hv, reachable_induce_of_rtg honeycomb ?_ root.property (hsub hv)⟩
      exact Relation.ReflTransGen.mono (fun _ _ h => ⟨hsub h.1, hsub h.2.1, h.2.2⟩) r.val v chain
    · rintro ⟨_, path⟩
      exact stay (rtg_of_reachable_induce honeycomb path)
  exact ⟨root, eq, TorusPartialMatching.componentStabilizer_eq_bot_of_finite P root
    (eq ▸ Finset.finite_toSet (triangleSupport T))⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- The given small-diameter partial matching has a finite connected
-- centroid-ball lift. It is a whole component of the inverse image,
-- and thus has trivial stabilizer. No containing matching is required.
theorem auxiliaryLiftFirst_smallSheet {n a b : ℕ+}
    (W : Finset (PeriodicTile n a b)) (hW : PeriodicBlackAnchored W)
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hQ : P.support = (periodicPatternSupport n a b W : Set _))
    (hconn : ((quotientHoneycomb _).induce P.support).Connected)
    (center : DiagonalPoint) (D : ℝ) (hr : 6 * (D + 2) < (n : ℕ))
    (hdiam : HasFlatDiameter n a b
      (torusCoveredRegion n a b (periodicTilePattern n a b W : Set _)) D)
    (hcenter : flatTorusProjection n a b center ∈
      torusCoveredRegion n a b (periodicTilePattern n a b W : Set _)) :
    let T := rgGeometricLift W center (D + 1)
    ∃ root : P.liftSupport,
      (triangleSupport T : Set HexVertex) = P.liftComponent root ∧ P.componentStabilizer root = ⊥ := by
  intro T
  let S : Set HexVertex := triangleSupport T
  have im : T.image (projectPeriodicTile n a b) = W :=
    rgGeometricLift_image W hW center D hdiam hcenter
  have hedge (e) (he : e ∈ T) : honeycomb.Adj e.1 e.2 :=
    ((mem_rgGeometricLift W center (D + 1) e).mp he).2.2.1
  have hS : (honeycomb.induce S).Connected :=
    rgGeometricLift_connected W hW center D hr hdiam hcenter (hQ ▸ hconn)
  have hball (v : HexVertex) (hv : v ∈ S) :
      periodDistance true (triangleCenter v) center ≤ D + 1 := by
    obtain ⟨e, he, hv⟩ := (mem_triangleSupport_iff T v).mp hv
    have hm := (mem_rgGeometricLift W center (D + 1) e).mp he
    rcases hv with rfl | rfl
    · exact hm.1
    · exact hm.2.1
  have hquot : quotientHex (diagonalLattice n a b) '' S = P.support := by
    change quotientHex (diagonalLattice n a b) '' (triangleSupport T : Set HexVertex) = _
    rw [hQ, ← im, periodicPatternSupport_project n a b T hedge, Finset.coe_image]
  exact auxiliaryLiftFirst_boundedSheet P T hquot hS center (D + 1) (by linarith) hball

end
end TiltedIsing.Impl.RG
