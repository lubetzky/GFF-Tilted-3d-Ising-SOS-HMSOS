-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarEnvelopes
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientCoordinates

/-! # Exact split-envelope transport on an embedded planar window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm S₀
local notation "S" => U.sectorEquiv s₀
local notation "π" => projectPeriodicTile n a b
local notation "G" => auxiliaryLiftFirstNormalizedGasData U s₀
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U φ T

/-- Changing the presentation of a sector preserves tile containment
and cardinality. -/
theorem auxiliaryLiftFirst_rebase_pattern_card {A B : InterfaceMatchingSector} (h : A = B)
    (Y : Finset (PeriodicTile B.n B.Θ₁ B.Θ₂)) (hY : Y ⊆ canonicalMatchingTiles B.matching) :
    let Z := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) h.symm) Y
    Z ⊆ canonicalMatchingTiles A.matching ∧ Z.card = Y.card := by
  subst B
  exact ⟨hY, rfl⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- An active matching on the embedded lift supplies the same one-group
-- summands. Both the exact labelled weight and the high-cost test are
-- transported, so the two split envelopes agree individually.
theorem auxiliaryLiftFirst_planarSplitEnvelope_eq_activeTile
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (active : AuxiliarySectorVerticalActive S₀)
    (thin : Bool) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let Q := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂))
      (U.sectorEquiv.apply_symm_apply S₀).symm) (T.image π)
    let hQ' : Q ⊆ canonicalMatchingTiles (S).matching :=
      (auxiliaryLiftFirst_rebase_pattern_card (U.sectorEquiv.apply_symm_apply S₀) _ hmatch).1
    auxiliaryLiftFirstPlanarSplitEnvelope U φ T thin t β L R =
      auxiliaryLiftFirstEnlargedSplitEnvelope U s₀ thin t β L hL R hR
        ((auxiliaryReferencePatternTileEquiv U s₀).symm ⟨Q, hQ'⟩).val := by
  intro Q hQ'
  have hcard : Q.card = T.card :=
    (auxiliaryLiftFirst_rebase_pattern_card (U.sectorEquiv.apply_symm_apply S₀) _ hmatch).2.trans
      (Finset.card_image_of_injOn hinj)
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarSummand_equiv_activeTile_withRawData U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ hQ active t β L hL R hR
  let mass (k : ℕ) (cost : ℝ) : ℝ :=
    if (k : ℝ) ≤ interfaceHistoryBudget β * cost then k else 0
  have hm (w : AuxiliaryLiftFirstPlanarSummand U φ T t β L R) :
      auxiliaryLiftFirstTileSummandHighCostMass U s₀ t β L hL R hR Q (e w) =
        auxiliaryLiftFirstPlanarHighCostMass U φ T t β L R w := by
    unfold auxiliaryLiftFirstTileSummandHighCostMass auxiliaryLiftFirstHighCostMass
      auxiliaryLiftFirstPlanarHighCostMass
    simp only [Finset.sum_filter, Finset.sum_map, Function.Embedding.trans_apply,
      Function.Embedding.subtype_apply]
    exact (he w).2 mass
  rw [auxiliaryLiftFirstEnlargedSplitEnvelope_eq_tileSummandSum U s₀ thin t β L hL R hR Q hQ']
  let f (B : AuxiliaryLiftFirstTileSummand U s₀ t β L hL R hR Q) :=
    if decide (β ^ (-(1 / 10 : ℝ)) * (Q.card : ℝ) ≤
      auxiliaryLiftFirstTileSummandHighCostMass U s₀ t β L hL R hR Q B) = thin then
      ENNReal.ofReal |auxiliaryLiftFirstTileSummandWeight U s₀ t β L hL R hR Q B| else 0
  unfold auxiliaryLiftFirstPlanarSplitEnvelope
  change _ = ∑' B, f B
  refine (tsum_congr (fun w => ?_)).trans (e.tsum_eq f)
  dsimp only [f]
  rw [hcard, hm, (he w).1]

end
end TiltedIsing.Impl.RG
