-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarNormalized
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjection
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBondCopy
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReadout

/-! # Relative area on the lift-first planar history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

private theorem planarBondWeight_eq_added_sub_removed {φ : Cube → Bool}
    (σ : SosFinitePlanarState φ) :
    let A (added : Bool) := {b | auxiliaryStageBondChange φ σ.val added b}
    (∑' b : Bond, sosLocalityBondWeight σ.val φ b) =
      ((A true).ncard : ℤ) - (A false).ncard := by
  intro A
  let f (added : Bool) (b : Bond) : ℤ := if b ∈ A added then 1 else 0
  have he (b : Bond) : sosLocalityBondWeight σ.val φ b = f true b - f false b := by
    unfold sosLocalityBondWeight f A
    simp only [Set.mem_ofPred_eq, auxiliaryStageBondChange, IsReferencePlaquette]
    by_cases hφ : φ b.1 ≠ φ (b.1 + TiltedIsing.unitVec b.2) <;>
      by_cases hσ : σ.val b.1 ≠ σ.val (b.1 + TiltedIsing.unitVec b.2) <;>
      simp [hφ, hσ]
  have finite (added : Bool) : (A added).Finite := (planarHistory_bondWeight_finite σ).subset (by
    intro b hb
    have hb' : auxiliaryStageBondChange φ σ.val added b := hb
    change sosLocalityBondWeight σ.val φ b ≠ 0
    rw [he]
    cases added
    · have h : b ∉ A true := by
        intro hc
        have hc' : auxiliaryStageBondChange φ σ.val true b := hc
        exact Bool.noConfusion (hc'.1.mp (hb'.1.mpr rfl))
      simp [f, h, hb]
    · have h : b ∉ A false := by
        intro hc
        have hc' : auxiliaryStageBondChange φ σ.val false b := hc
        exact Bool.noConfusion (hc'.2.mp (hb'.2.mpr rfl))
      simp [f, h, hb])
  have summable (added : Bool) : Summable (f added) :=
    summable_of_ne_finset_zero (s := (finite added).toFinset) fun b hb =>
      ite_eq_right (fun hm => hb ((finite added).mem_toFinset.mpr hm))
  have hsum (added : Bool) : ∑' b, f added b = ((A added).ncard : ℤ) := by
    rw [tsum_eq_sum (s := (finite added).toFinset) (fun b hb =>
      ite_eq_right (fun hm => hb ((finite added).mem_toFinset.mpr hm)))]
    have hval (b : Bond) (hb : b ∈ (finite added).toFinset) : f added b = 1 :=
      ite_eq_left ((finite added).mem_toFinset.mp hb)
    rw [Finset.sum_congr rfl hval, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ (finite added)]
    simp
  rw [tsum_congr he, (summable true).tsum_sub (summable false), hsum true, hsum false]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The planar complete history has the same physical excess as its
-- cylindrical source. The compared history has the exact change masks
-- on the embedded component and the three actual stage traces.
theorem auxiliaryLiftFirst_exists_planarHistory_eq_excess {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (P : TorusPartialMatching (diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁
      (U.sectorEquiv s).Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    ∃ (φ : PlanarFootprintReference) (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference (U.sectorEquiv s) c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧ (H.excess : ℝ) = X.history.excess := by
  obtain ⟨φ, H, trace, _, _, sI⟩ := auxiliaryLiftFirst_exists_planarHistory X h₃ P hP root htrivial hW
  have bonds (b : Bool) := auxiliaryLiftFirst_planarStage_bonds_bijOn_of_trace X P hP
    root htrivial hW X.history.interface (Or.inr (Or.inr rfl)) φ.spin H.interface.val
    (fun c hc => (trace c hc).1) (fun c hc => (trace c hc).2.2.2) sI b
  refine ⟨φ, H, trace, ?_⟩
  rw [InterfaceFinitePlanarHistory.excess,
    planarBondWeight_eq_added_sub_removed ⟨H.interface.val, H.interface_relative_finite⟩,
    auxiliaryLiftFirst_interfaceExcess_eq_bondOrbitCounts U s X h₃]
  push_cast
  rw [(bonds true).ncard_eq, (bonds false).ncard_eq]

/-- The embedded support determines the stage spins on the common patch. -/
private theorem actualPlanarInterface_agrees_of_support {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (root : P.liftSupport) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (support : AuxiliaryLiftFirstPlanarHistorySupport X (P.liftComponent root) H)
    (c : Cube) (hc : MeetsW (P.liftComponent root) c) :
    H.interface.val c = X.history.interface c := by
  have change : H.interface.val c ≠ φ.spin c ↔
      IsWCube (P.liftComponent root) c ∧ X.history.interface c ≠ auxiliaryReference S c := by
    change c ∈ {x | H.interface.val x ≠ φ.spin x} ↔
      c ∈ {x | IsWCube (P.liftComponent root) x ∧ X.history.interface x ≠ auxiliaryReference S x}
    rw [support.2.2]
  by_cases h : X.history.interface c = auxiliaryReference S c
  · have hp : H.interface.val c = φ.spin c := not_ne_iff.mp (fun he => (change.mp he).2 h)
    exact hp.trans ((hφ c hc).trans h.symm)
  · have hi : ∀ j, hexTri c j ∈ P.liftSupport := fun j =>
      hW (auxiliaryLiftFirst_stageChange_in_window X _ (Or.inr (Or.inr rfl)) c h (hexTri_mem_projection c j))
    obtain ⟨j, hj⟩ := hc
    have hw : IsWCube (P.liftComponent root) c := hexTri_all_mem_of_one
      (fun _ _ hv hu ha => liftComponent_closed P root hv hu ha) c hi hj
    have hp := change.mpr ⟨hw, h⟩
    have he := hφ c ⟨0, hw 0⟩
    rw [he] at hp
    cases hh : auxiliaryReference S c <;> cases hp' : H.interface.val c <;>
      cases hx : X.history.interface c <;> simp_all

-- Statement (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- On every fixed proper planar continuation, the same normalized block
-- embedding preserves the expanded component footprints and the energy
-- in the actual Boltzmann factor.
theorem auxiliaryLiftFirst_planarNormalizedBlock_embedding_with_excess_of_reference_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (P : TorusPartialMatching (diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (U.sectorEquiv s).planeMatching)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference (U.sectorEquiv s) c) :
    let S := U.sectorEquiv s
    let W := P.liftComponent root
    let Blocks := {X : AuxiliaryLiftFirstNormalizedBlock S // auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}
    ∃ e : Blocks ↪ AuxiliaryLiftFirstPlanarNormalizedBlock φ,
      ∀ X : Blocks, (∀ c, MeetsW W c → (e X).val.interface.val c = X.val.val.history.interface c) ∧
        ((e X).val.excess : ℝ) = X.val.val.history.excess ∧
        AuxiliaryLiftFirstPlanarHistorySupport X.val.val W (e X).val ∧
        ∃ I : auxiliaryLiftFirstPlanarExpandedGraph (e X).val ≃g overlapGraph
            (auxiliaryLiftFirstExpandedFootprint X.val.val),
          ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) W
            (auxiliaryLiftFirstPlanarExpandedComponent (e X).val C)
            (cylLiftFirstInterfaceExpandedFootprint X.val.val.history (I C)) := by
  intro S W Blocks
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarNormalizedBlock_embedding_of_reference_agreement
    h₃ P hP hM root ht φ hφ
  refine ⟨e, fun X => ?_⟩
  let H := (e X).val
  let Y := X.val.val
  have trace := actualPlanarInterface_agrees_of_support Y P root X.property H hφ (he X).1
  have bonds (b : Bool) := auxiliaryLiftFirst_planarStage_bonds_bijOn_of_trace
    Y P hP root ht X.property Y.history.interface (Or.inr (Or.inr rfl)) φ.spin H.interface.val
    hφ trace (he X).1.2.2 b
  refine ⟨trace, ?_, he X⟩
  change (H.excess : ℝ) = Y.history.excess
  rw [InterfaceFinitePlanarHistory.excess,
    planarBondWeight_eq_added_sub_removed ⟨H.interface.val, H.interface_relative_finite⟩,
    auxiliaryLiftFirst_interfaceExcess_eq_bondOrbitCounts U s Y h₃]
  push_cast
  rw [(bonds true).ncard_eq, (bonds false).ncard_eq]

end
end TiltedIsing.Impl.RG
