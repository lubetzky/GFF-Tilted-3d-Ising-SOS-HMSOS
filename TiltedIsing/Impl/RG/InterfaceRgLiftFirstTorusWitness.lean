-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusEnvelopes
public import TiltedIsing.Impl.Interface.InterfaceInputWitnessFamily
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryFatWitness

/-! # Six-class witnesses for the exact lift-first torus envelope -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal Topology
noncomputable section

-- Statement (§4 [`sec:model-grassmann`]).
-- At the prescribed scales, nonzero fat absolute weight on an
-- actual matching yields a member of the doubled-budget witness family.
theorem auxiliaryLiftFirstMatchingFatEnvelope_mem_interfaceSixClassFamily {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : HoneycombTorusMatching (diagonalLattice n a b))
      (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
      (P : Finset (PeriodicTile n a b)) (hP : P ⊆ canonicalMatchingTiles M) (t : ℝ),
      auxiliaryLiftFirstMatchingEnvelope U hn M false t β _ hL _ hR P hP ≠ 0 →
        periodicTilePattern n a b P ∈ interfaceSixClassFamily U β n a b := by
  filter_upwards [auxiliaryLiftFirstFatEnvelope_mem_interfaceSixClassFamily U] with β hw
  intro n a b hn M hL hR P hP t hf
  let S₀ := interfaceMatchingSectorOf n a b hn M
  let s := U.sectorEquiv.symm S₀
  let h := U.sectorEquiv.apply_symm_apply S₀
  let Q := cast (congrArg (fun D => Finset (AuxiliaryLiftFirstSectorTile D)) h.symm) P
  have hQ := (auxiliaryLiftFirst_rebase_pattern_card h P hP).1
  let E := auxiliaryReferencePatternTileEquiv U s
  let A := E.symm ⟨Q, hQ⟩
  unfold auxiliaryLiftFirstMatchingEnvelope at hf
  dsimp only at hf
  by_cases act : AuxiliarySectorVerticalActive (U.sectorEquiv s)
  · rw [ite_eq_left act] at hf
    have hfat : auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β _ hL _ hR A.val ≠ 0 := hf
    obtain ⟨hL', hR', hh⟩ := hw s act
    have henc :
        (A.val.subtype (· ∈ interfacePerturbedContactFaces U s
          (auxiliaryReference (U.sectorEquiv s)))).map (auxiliaryContactReferenceTile U s) = Q :=
      (auxiliaryReferencePatternTileEquiv_val U s A).symm.trans
        (congrArg Subtype.val (E.apply_symm_apply ⟨Q, hQ⟩))
    have hw' := hh t A.val hfat
    dsimp only at hw'
    rw [henc] at hw'
    let transport := fun (X : InterfaceMatchingSector) (V : Finset (AuxiliaryLiftFirstSectorTile X)) =>
      periodicTilePattern X.n X.Θ₁ X.Θ₂ V ∈ interfaceSixClassFamily U β X.n X.Θ₁ X.Θ₂
    have hrebase {X Y : InterfaceMatchingSector} (e : X = Y)
        (V : Finset (AuxiliaryLiftFirstSectorTile Y)) :
        transport X (cast (congrArg (fun D => Finset (AuxiliaryLiftFirstSectorTile D)) e.symm) V) →
          transport Y V := by
      subst Y
      exact id
    exact hrebase h P hw'
  · rw [ite_eq_right act] at hf
    exact (hf rfl).elim

end
end TiltedIsing.Impl.RG
