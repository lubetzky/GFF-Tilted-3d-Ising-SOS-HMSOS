-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallKeepLabels
public import TiltedIsing.Impl.Interface.InterfaceCarrierFaces
public import TiltedIsing.Impl.Interface.InterfaceFaceTiles
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # The retained contact-label test on a planar chart

The closure test of the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] can be read on
the connected planar lift of a carrier using its projected triangles.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The projection of a label to quotient triangles is unchanged by its anchored planar lift. -/
theorem interfacePlanarLabelLift_projectedCarrier_quotient_eq
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n a b)
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (height : ℤ) (ht : P.componentStabilizer root = ⊥)
    (x : {x // interfaceKeepOver U hn M P root x}) :
    let y := (U.planarLabelLift n a b hn M P hconn hMP root height ht x).1
    quotientHex (diagonalLattice n a b) '' U.projectedCarrier none y =
      quotientHex (diagonalLattice n a b) '' U.projectedCarrier (interfacePhysicalContactWorld U hn M) x.1 := by
  intro y
  let π := quotientHex (diagonalLattice n a b)
  obtain ⟨d, _, hb⟩ := interfaceKeep_planarCarrier_eq U hn M P hconn hMP root height ht x
  let t := matchingPeriodHom (honeycombTorusMatchingEquiv n a b hn M) d
  have htd : diagProj t = d.val := matchingPeriodHom_projection _ d
  have fwd (v : HexVertex) (hv : v ∈ U.projectedCarrier none y) :
      ∃ w ∈ U.projectedCarrier (interfacePhysicalContactWorld U hn M) x.1, π v = π w := by
    obtain ⟨p, hp, hpv⟩ := hv
    obtain ⟨g, hg, he⟩ := hb ▸ (show U.family.planarPlaquetteEquiv p ∈
      {b | ∃ p' ∈ U.family.carrier none y, U.family.planarPlaquetteEquiv p' = b} from ⟨p, hp, rfl⟩)
    rw [he] at hpv
    change v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond t g) : Set HexVertex) at hpv
    rw [projectedPlaquetteTriangles_translateBond] at hpv
    obtain ⟨w, hw, rfl⟩ := hpv
    exact ⟨w, ⟨g, hg, hw⟩, quotientHex_translate_period (htd.symm ▸ d.2) w⟩
  have bwd (w : HexVertex) (hw : w ∈ U.projectedCarrier (interfacePhysicalContactWorld U hn M) x.1) :
      ∃ v ∈ U.projectedCarrier none y, π v = π w := by
    obtain ⟨g, hg, hgw⟩ := hw
    obtain ⟨p, hp, he⟩ := hb.symm ▸ (show interfaceTranslateBond t g ∈ interfaceTranslateBondSet t
      (interfaceLiftedCarrierOf U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
        (interfacePhysicalContactWorld U hn M) x.1) from ⟨g, hg, rfl⟩)
    refine ⟨translateHex (diagProj t) w, ⟨p, hp, ?_⟩, quotientHex_translate_period (htd.symm ▸ d.2) w⟩
    rw [he]
    change _ ∈ (projectedPlaquetteTriangles (interfaceTranslateBond t g) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨w, hgw, rfl⟩
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, he⟩ := fwd v hv
    exact ⟨w, hw, he.symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, he⟩ := bwd w hw
    exact ⟨v, hv, he⟩

private theorem chartContactClosure_mem_iff
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n a b) (hM : M ∈ gammaCompatible n a b)
    (φ : PeriodicTorusSurface n a b)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (p : {p // p ∈ interfacePhysicalContactFaces U hn M hM φ}) :
    p ∈ interfaceContactClosurePattern U (interfacePhysicalContactWorld U hn M)
      (interfacePhysicalContactFaces U hn M hM φ) x ↔
    ((interfaceQuotientPlaquetteTriangles
      ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1) : Set _) ∩
      quotientHex (diagonalLattice n a b) '' U.projectedCarrier (interfacePhysicalContactWorld U hn M) x).Nonempty := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
  let g := InterfaceCylinderPlaquette.liftOne (U.sectorEquiv s) (U.auxiliaryPlaquetteEquiv s p.1)
  have hg := interfacePhysicalPlaquetteEquiv_symm_of_lift U hn M hM p.1 g
    (InterfaceCylinderPlaquette.liftOne_mem_lift (U.sectorEquiv s) (U.auxiliaryPlaquetteEquiv s p.1))
  rw [hg, interfaceQuotientPlaquetteTriangles_mk]
  unfold interfaceContactClosurePattern
  simp only [Finset.mem_filter, Finset.mem_attach, true_and]
  change (∃ q ∈ projectedPlaquetteTriangles g,
    ∃ v ∈ U.projectedCarrier (interfacePhysicalContactWorld U hn M) x,
      ∃ d : diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂,
        translateHex d.val q = v) ↔ _
  have hL : diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ =
      diagonalLattice n a b := by
    dsimp only [s]
    rw [U.sectorEquiv.apply_symm_apply]
    rfl
  let π := quotientHex (diagonalLattice n a b)
  have himage : (quotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) g : Set _) = π '' projectedPlaquetteTriangles g := by
    ext q
    simp only [quotientPlaquetteTriangles, Finset.coe_insert, Finset.coe_singleton,
      projectedPlaquetteTriangles, Set.image_insert_eq, Set.image_singleton, π]
  rw [himage]
  constructor
  · rintro ⟨q, hq, v, hv, d, rfl⟩
    exact ⟨π q, ⟨q, hq, rfl⟩, translateHex d.val q, hv, quotientHex_translate_period (hL ▸ d.2) q⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, v, hv, he⟩
    obtain ⟨hd, hc⟩ := (quotientHex_eq_iff _ _ _).mp he
    refine ⟨q, hq, v, hv, ⟨_, hL.symm ▸ hd⟩, ?_⟩
    apply Prod.ext
    · change q.1 + (v.1 - q.1) = v.1
      abel
    · exact hc.symm

/-- The physical closure filter can be computed from the projection of the
lifted planar label, with the reference and the window still on the torus. -/
theorem interfaceRetainClosedContact_iff_of_planar_label
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n a b) (hM : M ∈ gammaCompatible n a b)
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hconn : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (root : P.liftSupport) (height : ℤ) (ht : P.componentStabilizer root = ⊥)
    (φ : PeriodicTorusSurface n a b)
    (T : Finset (QuotientHexVertex (diagonalLattice n a b)))
    (x : {x // interfaceKeepOver U hn M P root x}) :
    let y := (U.planarLabelLift n a b hn M P hconn hMP root height ht x).1
    interfacePerturbedRetainClosedContactInWindow U hn M hM φ T x.1 ↔
      ∀ q ∈ interfaceQuotientFaces n a b φ.1,
        ((interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) q.1 : Set _) ∩
          quotientHex (diagonalLattice n a b) '' U.projectedCarrier none y).Nonempty →
        interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := a) (Θ₂ := b) q.1 ⊆ T := by
  intro y
  have hp := interfacePlanarLabelLift_projectedCarrier_quotient_eq U hn M P hconn hMP root height ht x
  change quotientHex (diagonalLattice n a b) '' U.projectedCarrier none y = _ at hp
  simp only [hp]
  unfold interfacePerturbedRetainClosedContactInWindow
  constructor
  · intro h q hq hmeet
    let p := interfacePhysicalPlaquetteEquiv U hn M hM q.1
    have hp : p ∈ interfacePhysicalContactFaces U hn M hM φ := by
      rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces]
      exact ⟨q, hq, rfl⟩
    have hm := chartContactClosure_mem_iff U hn M hM φ x.1 ⟨p, hp⟩
    simp only [p, Equiv.symm_apply_apply] at hm
    simpa only [p, Equiv.symm_apply_apply] using h ⟨p, hp⟩ (hm.mpr hmeet)
  · intro h p hp
    have hmem := p.2
    rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces] at hmem
    obtain ⟨q, hq, he⟩ := hmem
    have hpq : (interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1 = q.1 :=
      (Equiv.symm_apply_eq _).mpr he.symm
    have hmeet := (chartContactClosure_mem_iff U hn M hM φ x.1 p).mp hp
    rw [hpq] at hmeet ⊢
    exact h q hq hmeet

end
end TiltedIsing.Impl.Interface
