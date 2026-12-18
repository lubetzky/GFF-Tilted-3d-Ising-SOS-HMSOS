-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRetainedOwners
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPeriodize
import TiltedIsing.Impl.Interface.InterfacePlanarHistoryUniqueness

/-! # Retained indices of the exact planar representative -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S

private theorem history_eq_of_sheetSupport {φ : PlanarFootprintReference}
    {X : AuxiliaryInterfaceHistory S} {W : Set HexVertex} {H K : InterfaceFinitePlanarHistory φ}
    (hH : AuxiliaryLiftFirstPlanarHistorySupport X W H)
    (hK : AuxiliaryLiftFirstPlanarHistorySupport X W K) : H = K := by
  have same (σ τ : Cube → Bool) (h : {c | σ c ≠ φ.spin c} = {c | τ c ≠ φ.spin c}) : σ = τ := by
    funext c
    have hc := Set.ext_iff.mp h c
    change (σ c ≠ φ.spin c ↔ τ c ≠ φ.spin c) at hc
    cases hs : σ c <;> cases ht : τ c <;> cases hp : φ.spin c <;> simp_all
  exact interfacePlanarHistory_eq_of_states H K (planarHistory_eq_of_states H.lower K.lower
      (same _ _ (hH.1.trans hK.1.symm)) (same _ _ (hH.2.1.trans hK.2.1.symm)))
    (same _ _ (hH.2.2.trans hK.2.2.symm))

private theorem patch_support_subset (i : Fin 3) {α : Type} (D : Finset α)
    (σ τ : Cube → Bool) (state : α → Cube → Bool)
    (patch : ∀ d ∈ D, ∀ c, axisPlanePoint i c ∈ axisDefectSupport i (state d) τ → σ c = state d c)
    (d : ↥D) : axisDefectSupport i (state d.val) τ ⊆ axisDefectSupport i σ τ := by
  intro z hz
  rw [axisDefectSupport_eq_changedCube_image] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  exact axisDefectSupport_of_spin_ne i _ _ _ ((patch d.val d.property c
    (axisDefectSupport_of_spin_ne i _ _ _ hc)).trans_ne hc)

private theorem faceIndex_eq_iff (i : Fin 3) {A : Set Square}
    (hi : Set.InjOn (QuotientAddGroup.mk : Square → CylAxisSquareTorus G i) A)
    {f g : OrientedReferenceFace} (hf : axisProjection i f.1.1 ∈ A)
    (hg : axisProjection i g.1.1 ∈ A) :
    cylLiftFirstFaceIndex G i (cylOrientedFace G f) = cylLiftFirstFaceIndex G i (cylOrientedFace G g) ↔
      auxiliaryLiftFirstPlanarFaceIndex i f = auxiliaryLiftFirstPlanarFaceIndex i g := by
  let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  change (q (axisProjection i f.1.1), f.1.2) = (q (axisProjection i g.1.1), g.1.2) ↔
    (axisProjection i f.1.1, f.1.2) = (axisProjection i g.1.1, g.1.2)
  exact ⟨fun h => Prod.ext (hi hf hg (congrArg Prod.fst h)) (congrArg (fun k : CylAxisSquareTorus G i × Fin 3 => k.2) h),
    congrArg (fun k : Square × Fin 3 => (q k.1, k.2))⟩

-- Statement (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The two histories are matched by their exact stage changes in one
-- embedded diagonal component. Their actual owner bijection preserves
-- every retained face, and equality of the complete slot indices.
theorem auxiliaryLiftFirst_planarHistory_retainedOwnerIndices
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    {φ : PlanarFootprintReference}
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = ρ c)
    (H : InterfaceFinitePlanarHistory φ)
    (hH : AuxiliaryLiftFirstPlanarHistorySupport X (P.liftComponent root) H)
    (hE : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root) :
    ∃ e : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstRawOwner X,
      ∀ d, let i := auxiliaryLiftFirstPlanarOwnerDirection H d
        let D := auxiliaryLiftFirstPlanarRetainedOwnerFaces H d
        (e d).elim (fun a => a.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2) = i ∧
          cylOrientedFace G '' D = auxiliaryLiftFirstRetainedOwnerFaces X (e d) ∧
          (∀ f ∈ D, IsWBond (P.liftComponent root) f.1) ∧
          ∀ f ∈ D, ∀ g ∈ D,
            (cylLiftFirstFaceIndex G i (cylOrientedFace G f) =
              cylLiftFirstFaceIndex G i (cylOrientedFace G g)) ↔
            auxiliaryLiftFirstPlanarFaceIndex i f = auxiliaryLiftFirstPlanarFaceIndex i g := by
  obtain ⟨K, hK, e, he⟩ :=
    auxiliaryLiftFirst_planarHistory_retainedOwnerMasks X h₃ P hP hM root ht hW φ hφ
  have hEq : K = H := history_eq_of_sheetSupport hK hH
  subst K
  obtain ⟨ho, hf, hv⟩ := auxiliaryLiftFirst_planarHistory_periodized_supports P hP hM root ht H hφ hE
  refine ⟨e, fun d => ⟨(he d).1, (he d).2.1, (he d).2.2, ?_⟩⟩
  rcases d with (d | d) | d
  · intro f h g hg
    have hs := patch_support_subset 0 H.lower.outerDefects H.lower.intermediate.val φ.spin
      (fun d => d.val.val) H.lower.outerPatch.1 d
    exact faceIndex_eq_iff 0 ho.1 (nbhd2_mono_of_subset hs h.2.1)
      (nbhd2_mono_of_subset hs hg.2.1)
  · intro f h g hg
    have hs := patch_support_subset 1 H.lower.innerDefects H.lower.finalState.val H.lower.intermediate.val
      (fun d => d.val.val) H.lower.innerPatch.1 d
    exact faceIndex_eq_iff 1 hf.1 (nbhd2_mono_of_subset hs h.1.2.1)
      (nbhd2_mono_of_subset hs hg.1.2.1)
  · intro f h g hg
    have hs := patch_support_subset 2 H.vertical H.interface.val H.lower.finalState.val
      (fun d => d.val.val) H.patch.1 d
    exact faceIndex_eq_iff 2 hv.1 (nbhd2_mono_of_subset hs h.2.1)
      (nbhd2_mono_of_subset hs hg.2.1)

end
end TiltedIsing.Impl.RG
