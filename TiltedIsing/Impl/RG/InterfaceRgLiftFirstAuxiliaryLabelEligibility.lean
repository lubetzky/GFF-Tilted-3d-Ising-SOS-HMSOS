-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTiles
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkConnectivity

/-! # Actual marked terms satisfy the anchored label-lift test -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

/-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
Each mark in an actual normalized gas term is eligible for the anchored
label lift of any connected partial matching containing the term's pattern.
The label closure is included in the footprint of the mark itself. This
works for a reference incidence and an interaction mark, with no
restriction to contractible carriers (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirstGas_supportedLabelOverPattern {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (m : Σ x : AuxiliaryNormalizedMarkLabel U s, AuxiliaryLiftFirstNormalizedMarkDecoration U s x)
    (hm : Sum.inr m ∈ g.support) :
    let S := U.sectorEquiv s
    let Λ := diagonalLattice S.n S.Θ₁ S.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (_hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport),
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      let x := m.1.elim (fun r => r.1) id
      ∃ d : Λ, interfaceTranslateHexSet d.val (U.projectedCarrier (some s) x) ⊆
        P.liftComponent root := by
  intro S Λ P hP root hWin x
  apply (auxiliaryLabelOverPattern_iff U s x P hP root).mpr
  let D := interfaceContactClosurePattern U (some s)
    (interfacePerturbedContactFaces U s (auxiliaryReference S)) x
  have hclosure := auxiliaryReferenceLabelClosure_covers_carrier U s x
  have hTiles : D.map (auxiliaryContactReferenceTile U s) ⊆ auxiliaryLiftFirstGasPatternTiles U s t g := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    apply Finset.mem_map_of_mem
    apply Finset.mem_subtype.mpr
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inr m, hm, ?_⟩
    have hp' : p.val ∈ D.image Subtype.val := Finset.mem_image_of_mem _ hp
    rcases m with ⟨r | r, decoration⟩ <;> exact hp'
  refine hclosure.trans (fun v hv => hWin ?_)
  obtain ⟨q, hq, hl⟩ := (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mp hv
  exact (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨q, hTiles hq, hl⟩

end TiltedIsing.Impl.RG
