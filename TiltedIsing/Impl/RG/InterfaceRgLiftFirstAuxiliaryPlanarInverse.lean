-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDefects
import TiltedIsing.Impl.Interface.InterfacePlanarHistoryUniqueness
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Reverse restriction of sheetwise periodization -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

private theorem sameSheetCube_eq (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥) {x y : Cube} (j : Fin 6)
    (hx : hexTri x j ∈ P.liftComponent root) (hy : hexTri y j ∈ P.liftComponent root)
    (he : (QuotientAddGroup.mk x : Cube ⧸ (G).range) = QuotientAddGroup.mk y) : x = y := by
  obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hxy : y + G d = x := by
    change G d = x - y at hd
    rw [hd]
    abel
  have hv : hexTri x j = translateHex d.val (hexTri y j) := by
    rw [← hxy, hexTri_translate, diagProj_matchingPeriodHom]
  have hs : d ∈ P.componentStabilizer root :=
    mem_componentStabilizer_of_meet P root d.property hy (hv ▸ hx)
  rw [ht, AddSubgroup.mem_bot] at hs
  simpa [hs] using hxy.symm

/-- The physical period map is injective on cubes supported by an
embedded diagonal sheet. This uses the trivial stabilizer of the sheet. -/
theorem auxiliaryLiftFirst_sheetCube_quotientInjOn
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥) :
    Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ (G).range) {c | IsWCube (P.liftComponent root) c} :=
  fun _ hx _ hy he => sameSheetCube_eq P root ht 0 (hx 0) (hy 0) he

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- If the planar changes are supported on the embedded sheet, the
-- periodized state has the original planar spin at every cube meeting
-- that sheet, even at a cube not wholly contained in it.
theorem auxiliaryLiftFirst_periodizeStage_trace_of_sheet
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (τ : SosFinitePlanarState ψ)
    (hψ : ∀ c, MeetsW (P.liftComponent root) c → ψ c = auxiliaryReference S c)
    (hτ : ∀ c, τ.val c ≠ ψ c → IsWCube (P.liftComponent root) c)
    (c : Cube) (hc : MeetsW (P.liftComponent root) c) :
    auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) ψ τ c = τ.val c := by
  let q : Cube → Cube ⧸ (G).range := QuotientAddGroup.mk
  let D := {d | τ.val d ≠ ψ d}
  have hm : q c ∈ q '' D ↔ c ∈ D := by
    obtain ⟨j, hj⟩ := hc
    refine ⟨?_, Set.mem_image_of_mem q⟩
    rintro ⟨d, hd, hdc⟩
    exact sameSheetCube_eq P root ht j (hτ d hd j) hj hdc ▸ hd
  change (if q c ∈ q '' D then !auxiliaryReference S c else auxiliaryReference S c) = τ.val c
  rw [if_congr hm rfl rfl, ← hψ c hc]
  change (if τ.val c ≠ ψ c then !ψ c else ψ c) = τ.val c
  cases ψ c <;> cases τ.val c <;> decide

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Every planar stage whose changes lie over the chosen embedded sheet is
-- recovered by restricting its periodized change set to that same sheet.
theorem auxiliaryLiftFirst_periodizeStage_support_of_sheet
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {ψ : Cube → Bool} (τ : SosFinitePlanarState ψ)
    (hτ : ∀ c, τ.val c ≠ ψ c → IsWCube (P.liftComponent root) c) :
    {c | τ.val c ≠ ψ c} =
      {c | IsWCube (P.liftComponent root) c ∧
        auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) ψ τ c ≠ auxiliaryReference S c} := by
  let q : Cube → Cube ⧸ (G).range := QuotientAddGroup.mk
  let D := {c | τ.val c ≠ ψ c}
  have hm (c : Cube) :
      auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) ψ τ c ≠ auxiliaryReference S c ↔
        q c ∈ q '' D := by
    change (if q c ∈ q '' D then !auxiliaryReference S c else auxiliaryReference S c) ≠
      auxiliaryReference S c ↔ _
    by_cases h : q c ∈ q '' D
    · cases auxiliaryReference S c <;> simp [h]
    · simp [h]
  ext c
  change c ∈ D ↔ IsWCube (P.liftComponent root) c ∧ _
  rw [hm]
  refine ⟨fun hc => ⟨hτ c hc, Set.mem_image_of_mem q hc⟩, ?_⟩
  rintro ⟨hc, d, hd, hdc⟩
  exact (auxiliaryLiftFirst_sheetCube_quotientInjOn P root ht (hτ d hd) hc hdc) ▸ hd

/-- Two Boolean spin fields with the same differences from the same
reference are equal. -/
private theorem spin_eq_of_changeSet {φ σ τ : Cube → Bool}
    (h : {c | σ c ≠ φ c} = {c | τ c ≠ φ c}) : σ = τ := by
  funext c
  have he : σ c ≠ φ c ↔ τ c ≠ φ c := Set.ext_iff.mp h c
  cases hs : σ c <;> cases ht : τ c <;> cases hφ : φ c <;> simp_all

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Any actual finite planar history whose three changes lie over this
-- embedded sheet is uniquely determined by periodizing all three stages.
theorem auxiliaryLiftFirst_planarHistory_eq_of_periodizedStages
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H K : InterfaceFinitePlanarHistory φ)
    (hH : ∀ c, H.lower.intermediate.val c ≠ φ.spin c ∨
      H.lower.finalState.val c ≠ φ.spin c ∨ H.interface.val c ≠ φ.spin c →
      IsWCube (P.liftComponent root) c)
    (hK : ∀ c, K.lower.intermediate.val c ≠ φ.spin c ∨
      K.lower.finalState.val c ≠ φ.spin c ∨ K.interface.val c ≠ φ.spin c →
      IsWCube (P.liftComponent root) c)
    (hi : auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin H.lower.intermediate =
      auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin K.lower.intermediate)
    (hf : auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin H.lower.finalState =
      auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin K.lower.finalState)
    (hv : auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin ⟨H.interface.val, H.interface_relative_finite⟩ =
      auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin ⟨K.interface.val, K.interface_relative_finite⟩) :
    H = K := by
  have recover (σ τ : SosFinitePlanarState φ.spin)
      (hσ : ∀ c, σ.val c ≠ φ.spin c → IsWCube (P.liftComponent root) c)
      (hτ : ∀ c, τ.val c ≠ φ.spin c → IsWCube (P.liftComponent root) c)
      (he : auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin σ =
          auxiliaryLiftFirstPeriodizeStage G (auxiliaryReference S) φ.spin τ) : σ.val = τ.val :=
    spin_eq_of_changeSet ((auxiliaryLiftFirst_periodizeStage_support_of_sheet P root ht σ hσ).trans
      (he ▸ auxiliaryLiftFirst_periodizeStage_support_of_sheet P root ht τ hτ).symm)
  apply interfacePlanarHistory_eq_of_states H K
  · exact planarHistory_eq_of_states H.lower K.lower
      (recover _ _ (fun c hc => hH c (Or.inl hc)) (fun c hc => hK c (Or.inl hc)) hi)
      (recover _ _ (fun c hc => hH c (Or.inr (Or.inl hc))) (fun c hc => hK c (Or.inr (Or.inl hc))) hf)
  · exact recover ⟨H.interface.val, H.interface_relative_finite⟩
      ⟨K.interface.val, K.interface_relative_finite⟩
      (fun c hc => hH c (Or.inr (Or.inr hc))) (fun c hc => hK c (Or.inr (Or.inr hc))) hv

end
end TiltedIsing.Impl.RG
