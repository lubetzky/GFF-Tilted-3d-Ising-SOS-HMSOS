-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarEnvelopes
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRealization
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarActiveSplit
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFatWitness

/-! # Periodic six-class presentations of intrinsic planar fat patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal Topology
noncomputable section

private theorem rebase_witness {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {A B : InterfaceMatchingSector} (he : A = B) (V : Finset (PeriodicTile B.n B.Θ₁ B.Θ₂)) :
    let W := cast (congrArg (fun D : InterfaceMatchingSector =>
      Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) he.symm) V
    periodicTilePattern A.n A.Θ₁ A.Θ₂ W ∈ interfaceSixClassFamily U β A.n A.Θ₁ A.Θ₂ →
    periodicTilePattern B.n B.Θ₁ B.Θ₂ V ∈ interfaceSixClassFamily U β B.n B.Θ₁ B.Θ₂ := by
  subst B
  exact id

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- A nonzero fat planar envelope produces a member of the actual
-- periodic witness family on every sufficiently large equal-slope
-- torus, with unchanged tile count and with all projected roots.
theorem interfaceRgPlanarFatEnvelopeLiftFirst_periodicWitness {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ P : RGPlanarPattern,
      interfaceRgPlanarEnvelopeLiftFirst U false β β ⌈β ^ (1 / 10 : ℝ)⌉₊ (historyRadius β) P ≠ 0 →
      ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
        let T := hmsosRgPlanarEdges P
        let W := T.image (projectPeriodicTile n n n)
        let E := periodicTilePattern n n n W
        E ∈ interfaceSixClassFamily U β n n n ∧ E.card = rgPlanarPatternSize P ∧
          ∀ root ∈ rgPlanarPatternSupport P.1,
            quotientHex (diagonalLattice n n n) root ∈ TorusPatterns.lozengePatternSupport E := by
  filter_upwards [auxiliaryLiftFirstFatEnvelope_mem_interfaceSixClassFamily U] with β hb
  intro P hfat
  let T := hmsosRgPlanarEdges P
  have h : ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling := by
    by_contra hn
    exact hfat (dite_eq_right hn)
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨N, hN⟩ := auxiliaryLiftFirst_planarPatch_activeRealization φ T hφ
    (hmsosRgPlanarEdges_connected P)
  refine ⟨N, fun n hn₀ => ?_⟩
  obtain ⟨hn, M, Q, root, ψ, hQ, hcontained, ht, hT, hψ, hmatch, hinj, hspin, hsupport, hactive⟩ :=
    hN n hn₀
  let S₀ := interfaceMatchingSectorOf n n n hn M
  let s := U.sectorEquiv.symm S₀
  let hS := U.sectorEquiv.apply_symm_apply S₀
  let V := T.image (projectPeriodicTile n n n)
  let W := cast (congrArg (fun D : InterfaceMatchingSector =>
    Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) hS.symm) V
  have hW := (auxiliaryLiftFirst_rebase_pattern_card hS V hmatch).1
  have hactive' : AuxiliarySectorVerticalActive (U.sectorEquiv s) := hS.symm ▸ hactive
  obtain ⟨hL, hR, hw⟩ := hb s hactive'
  let E := auxiliaryReferencePatternTileEquiv U s
  let A := E.symm ⟨W, hW⟩
  have hencode :
      (A.val.subtype (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)))).map
        (auxiliaryContactReferenceTile U s) = W :=
    (auxiliaryReferencePatternTileEquiv_val U s A).symm.trans
      (congrArg Subtype.val (E.apply_symm_apply ⟨W, hW⟩))
  have hfat' : auxiliaryLiftFirstEnlargedSplitEnvelope U s false β β _ hL _ hR A.val ≠ 0 := by
    rw [interfaceRgPlanarEnvelopeLiftFirst_eq_on_continuation U P ψ hψ] at hfat
    exact (auxiliaryLiftFirst_planarSplitEnvelope_eq_activeTile U hn M Q root ψ T
      hQ hcontained ht hT hψ hmatch hinj hspin hsupport hactive false β β _ hL _ hR) ▸ hfat
  have hw' := hw β A.val hfat'
  dsimp only at hw'
  rw [hencode] at hw'
  have hblack : PeriodicBlackAnchored V := fun q hq => (canonicalMatchingTiles_spec _ q (hmatch hq)).1
  change periodicTilePattern n n n V ∈ interfaceSixClassFamily U β n n n ∧
    (periodicTilePattern n n n V).card = _ ∧ _
  refine ⟨rebase_witness U β hS V hw', ?_, ?_⟩
  · rw [periodicTilePattern_card_black hblack, Finset.card_image_of_injOn hinj]
    exact hmsosRgPlanarEdges_card P
  · intro v hv
    rw [← hmsosRgPlanarEdges_support P] at hv
    rw [periodicTilePattern_support]
    have hv' : v ∈ Q.liftComponent root := hT ▸ hv
    have hquot : quotientHex (diagonalLattice n n n) v ∈ Q.support := hv'.1
    change quotientHex (diagonalLattice n n n) v ∈ (periodicPatternSupport n n n V : Set _)
    rw [← hsupport]
    exact hquot

end
end TiltedIsing.Impl.RG
