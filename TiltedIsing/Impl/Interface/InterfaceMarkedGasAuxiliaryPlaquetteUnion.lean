-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySpinUnion
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport

/-! # Exact union of the plaquette changes of selected auxiliary blocks

Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical symmDiff
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Bₓ" => AuxiliaryHistoryBaseComponent X
local notation "Blocks" => auxiliaryHistoryExpandedComponents X
local notation "ref" => auxiliaryReference S

include hS in
private theorem auxiliarySelected_spinChange_iff
    (J : Finset (Finset Bₓ)) (c : Cube) :
    cylInterfaceRestrictedInterface X.history (fun B => ∃ K ∈ J, B ∈ K) c ≠ ref c ↔
      ∃ K ∈ J, cylInterfaceRestrictedInterface X.history (· ∈ K) c ≠ ref c := by
  constructor
  · intro hc
    obtain ⟨B, ⟨K, hK, hBK⟩, hB⟩ := (auxiliaryRestrictedInterface_changed_iff X hS _ c).mp hc
    exact ⟨K, hK, (auxiliaryRestrictedInterface_changed_iff X hS _ c).mpr ⟨B, hBK, hB⟩⟩
  · rintro ⟨K, hK, hc⟩
    obtain ⟨B, hBK, hB⟩ := (auxiliaryRestrictedInterface_changed_iff X hS _ c).mp hc
    exact (auxiliaryRestrictedInterface_changed_iff X hS _ c).mpr ⟨B, ⟨K, hK, hBK⟩, hB⟩

private theorem auxiliaryBlocks_eq_of_shared_triangle
    {K L : Finset Bₓ} (hK : K ∈ Blocks) (hL : L ∈ Blocks) {c c' : Cube} {v : HexVertex}
    (hv : v ∈ cubeProjectionTriangles c) (hv' : v ∈ cubeProjectionTriangles c')
    (hc : cylInterfaceRestrictedInterface X.history (· ∈ K) c ≠ ref c)
    (hc' : cylInterfaceRestrictedInterface X.history (· ∈ L) c' ≠ ref c') : K = L := by
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S v
  obtain ⟨B, hB, hqB⟩ := auxiliaryRestrictedInterface_changedCube_mem_footprint X _ c hc hq hvq hv
  obtain ⟨B', hB', hqB'⟩ :=
    auxiliaryRestrictedInterface_changedCube_mem_footprint X _ c' hc' hq hvq hv'
  by_contra hn
  have hd := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.2 hK hL hn B hB B' hB').2
  exact Finset.disjoint_left.mp hd hqB hqB'

include hS in
private theorem auxiliarySelected_bondChange_iff
    (J : Finset (Finset Bₓ)) (hJ : J ⊆ Blocks) (b : Bond) :
    ¬ (IsReferencePlaquette
        (cylInterfaceRestrictedInterface X.history fun B => ∃ K ∈ J, B ∈ K) b ↔
      IsReferencePlaquette ref b) ↔
    ∃ K ∈ J, ¬ (IsReferencePlaquette (cylInterfaceRestrictedInterface X.history (· ∈ K)) b ↔
      IsReferencePlaquette ref b) := by
  let σ := fun K : Finset Bₓ => cylInterfaceRestrictedInterface X.history (· ∈ K)
  let ρ := cylInterfaceRestrictedInterface X.history (fun B => ∃ K ∈ J, B ∈ K)
  let c := b.1
  let d := b.1 + TiltedIsing.unitVec b.2
  let v := (plaquetteEdge b.1 b.2).1
  obtain ⟨hc, hd⟩ := plaquette_firstTriangle_mem_both_endpoints b
  have hatLeastOne (τ : Cube → Bool)
      (h : ¬ (IsReferencePlaquette τ b ↔ IsReferencePlaquette ref b)) :
      τ c ≠ ref c ∨ τ d ≠ ref d := by
    by_contra! hh
    apply h
    change (τ c ≠ τ d) ↔ (ref c ≠ ref d)
    rw [hh.1, hh.2]
  have hselect {K : Finset Bₓ} (hK : K ∈ J) {a : Cube} (ha : v ∈ cubeProjectionTriangles a)
      (hchange : σ K a ≠ ref a) :
      IsReferencePlaquette ρ b ↔ IsReferencePlaquette (σ K) b := by
    have eqSpin (e : Cube) (he : v ∈ cubeProjectionTriangles e) : ρ e = σ K e := by
      have hcIff : ρ e ≠ ref e ↔ σ K e ≠ ref e := by
        rw [auxiliarySelected_spinChange_iff X hS J e]
        constructor
        · rintro ⟨L, hL, hLchange⟩
          have hKL := auxiliaryBlocks_eq_of_shared_triangle X (hJ hK) (hJ hL) ha he hchange hLchange
          simpa [hKL] using hLchange
        · exact fun h => ⟨K, hK, h⟩
      cases hρ : ρ e <;> cases hσ : σ K e <;> cases hr : ref e <;>
        simp_all
    change (ρ c ≠ ρ d) ↔ (σ K c ≠ σ K d)
    rw [eqSpin c hc, eqSpin d hd]
  constructor
  · intro h
    obtain ⟨a, ha, hRa⟩ : ∃ a, v ∈ cubeProjectionTriangles a ∧ ρ a ≠ ref a := by
      rcases hatLeastOne ρ h with hh | hh
      · exact ⟨c, hc, hh⟩
      · exact ⟨d, hd, hh⟩
    obtain ⟨K, hK, hKa⟩ := (auxiliarySelected_spinChange_iff X hS J a).mp hRa
    exact ⟨K, hK, fun he => h ((hselect hK ha hKa).trans he)⟩
  · rintro ⟨K, hK, h⟩ hR
    apply h
    rcases hatLeastOne (σ K) h with hh | hh
    · exact (hselect hK hc hh).symm.trans hR
    · exact (hselect hK hd hh).symm.trans hR

include hS in
/-- A plaquette orbit is changed by the restriction to selected actual expanded
blocks exactly when it is changed by one of those blocks in isolation. -/
theorem auxiliarySelected_plaquetteChange_iff
    (J : Finset (Finset Bₓ)) (hJ : J ⊆ Blocks) (p : InterfaceCylinderPlaquette S) :
    p ∈ (auxiliaryInterfacePlaquettes S
      (cylInterfaceRestrictedInterface X.history fun B => ∃ K ∈ J, B ∈ K) ∆
        auxiliaryInterfacePlaquettes S ref) ↔
    ∃ K ∈ J, p ∈ (auxiliaryInterfacePlaquettes S
      (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆ auxiliaryInterfacePlaquettes S ref) := by
  let b := InterfaceCylinderPlaquette.liftOne S p
  have hmem (keep : Bₓ → Prop) :
      p ∈ (auxiliaryInterfacePlaquettes S (cylInterfaceRestrictedInterface X.history keep) ∆
          auxiliaryInterfacePlaquettes S ref) ↔
        ¬ (IsReferencePlaquette (cylInterfaceRestrictedInterface X.history keep) b ↔
          IsReferencePlaquette ref b) := by
    rw [← interfaceCylinderPlaquetteProjection_liftOne S p, Set.mem_symmDiff,
      auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryRestrictedInterface_periodic X keep),
      auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic S)]
    tauto
  simp only [hmem]
  exact auxiliarySelected_bondChange_iff X hS J hJ b

end
end TiltedIsing.Impl.Interface
