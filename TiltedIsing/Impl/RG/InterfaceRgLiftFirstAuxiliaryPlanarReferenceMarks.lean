-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryContactTrace
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDefects
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Planar reference incidences and their weights, including frozen sectors -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

/-- The reference contacts of a planar label on the matching continuation. -/
def auxiliaryLiftFirstPlanarReferenceMarkSites {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (φ : Cube → Bool) (y : U.family.Label none) : Finset (U.family.Plaquette none) :=
  (U.family.carrier none y).filter (fun p => IsReferencePlaquette φ (U.family.planarPlaquetteEquiv p))

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §3.3.8 [`sec:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- A label over the embedded pattern has an actual plane lift. Its matching
-- reference incidences project bijectively, including in frozen sectors.
-- Every individual incidence keeps its planar activity divided by the
-- true planar number of reference contacts.
theorem auxiliaryLiftFirst_planarReferenceMarks_of_reference_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c →
      φ.spin c = auxiliaryReference (interfaceMatchingSectorOf n a b hn M) c) :
    let S := interfaceMatchingSectorOf n a b hn M
    let s := U.sectorEquiv.symm S
    let height := matchingHeight S.planeMatching root.val.1
    ∀ x : InterfaceLabelsOverPattern U.family s (U.projectedCarrier (some s)) P root,
        let y := U.planarLabelLift n a b hn M P hP hM root height ht x
        let A := auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin y.val
        let D := auxiliaryReferenceMarkSites U s x.val
        let code (p : U.family.Plaquette none) :=
          (U.auxiliaryPlaquetteEquiv s).symm
            (interfaceCylinderPlaquetteProjection (U.sectorEquiv s) (U.family.planarPlaquetteEquiv p))
        ∃ e : ↥A ≃ ↥D,
          (∀ p : ↥A, (e p).val = code p.val) ∧
          ∀ (p : ↥A) (t : ℝ),
            auxiliaryReferenceMarkWeight U s t ⟨x.val, e p⟩ =
              contactActivity U.family t none y.val / (A.card : ℝ) := by
  intro S s height x y A D code
  have hS : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  have hcarrier := auxiliaryLiftFirst_planarLabel_plaquette_iff U hn M P hP hM root ht x
  have within (p : U.family.Plaquette none) (hp : p ∈ U.family.carrier none y.val) :
      IsWBond (P.liftComponent root) (U.family.planarPlaquetteEquiv p) :=
    fun _ hv => y.property ⟨p, hp, hv⟩
  have read {p : U.family.Plaquette none} (hp : p ∈ U.family.carrier none y.val) :
      code p ∈ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) ↔
        IsReferencePlaquette φ.spin (U.family.planarPlaquetteEquiv p) := by
    let q := U.family.planarPlaquetteEquiv p
    have he : U.auxiliaryPlaquetteEquiv s (code p) =
        interfaceCylinderPlaquetteProjection (U.sectorEquiv s) q :=
      (U.auxiliaryPlaquetteEquiv s).apply_symm_apply _
    rw [auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite (U.sectorEquiv s)), he,
      auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic (U.sectorEquiv s))]
    obtain ⟨hl, hr⟩ := meetsW_of_face (within p hp)
    rw [hS]
    unfold IsReferencePlaquette
    rw [hφ _ hl, hφ _ hr]
  have bij : Set.BijOn code (A : Set _) (D : Set _) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨hc, hφp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_inter.mpr ⟨(read hc).mpr hφp,
        (hcarrier (code p)).mpr ⟨_, ⟨p, hc, rfl⟩, ((U.auxiliaryPlaquetteEquiv s).apply_symm_apply _).symm⟩⟩
    · intro p hp p' hp' he
      let q := U.family.planarPlaquetteEquiv p
      let r := U.family.planarPlaquetteEquiv p'
      have hq := within p (Finset.mem_filter.mp hp).1
      have hr := within p' (Finset.mem_filter.mp hp').1
      have hpq : interfaceCylinderPlaquetteProjection (U.sectorEquiv s) q =
          interfaceCylinderPlaquetteProjection (U.sectorEquiv s) r :=
        (U.auxiliaryPlaquetteEquiv s).symm.injective he
      have hi : q.2 = r.2 := congrArg Prod.fst hpq
      have hper : q.1 - r.1 ∈ (U.sectorEquiv s).periodLattice :=
        QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd hpq)
      rw [hS, InterfaceMatchingSector.periodLattice_eq_periodHom_range] at hper
      obtain ⟨d, hd⟩ := hper
      have hqr : q = interfaceTranslateBond (matchingPeriodHom S.planeMatching d) r := by
        exact Prod.ext (by change q.1 = r.1 + _; rw [hd]; abel) hi
      obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty r
      have hv' : translateHex d.val v ∈ (projectedPlaquetteTriangles q : Set HexVertex) := by
        rw [hqr, projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom]
        exact ⟨v, hv, rfl⟩
      have hz := mem_componentStabilizer_of_meet P root d.property (hr v hv) (hq _ hv')
      rw [ht, AddSubgroup.mem_bot] at hz
      have hb : q = r := by
        have hzd : d = 0 := Subtype.ext (congrArg Subtype.val hz)
        rw [hzd, map_zero] at hqr
        simpa [interfaceTranslateBond] using hqr
      exact U.family.planarPlaquetteEquiv.injective hb
    · intro p hp
      obtain ⟨hpr, hx⟩ := Finset.mem_inter.mp hp
      obtain ⟨q, ⟨p', hp', rfl⟩, he⟩ := (hcarrier p).mp hx
      have hcode : code p' = p := (congrArg (U.auxiliaryPlaquetteEquiv s).symm he).trans
        ((U.auxiliaryPlaquetteEquiv s).symm_apply_apply p)
      exact ⟨p', Finset.mem_filter.mpr ⟨hp', (read hp').mp (hcode.symm ▸ hpr)⟩, hcode⟩
  have card : A.card = D.card := by simpa using bij.ncard_eq
  refine ⟨bij.equiv, fun _ => rfl, ?_⟩
  intro p t
  unfold auxiliaryReferenceMarkWeight contactActivity
  rw [← card,
    U.planarLabelLift_mass n a b hn M P hP hM root height ht x,
    U.planarLabelLift_coefficient n a b hn M P hP hM root height ht x]

end
end TiltedIsing.Impl.RG
