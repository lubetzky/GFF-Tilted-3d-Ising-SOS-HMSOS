-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallKeep

/-! # Retained labels of a ball: carriers inside the ball and over the pattern

Continuation of `InterfaceBallKeep`: a label retained in the window (every reference face whose lozenge meets its
projected carrier lies in the ball) has its projected carrier inside the ball
(`interfaceKeep_carrier_mem_ball`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), and, the ball pattern being embedded, lies over the root
component of `ballPattern` (`interfaceKeepOver_of_ballPattern`, the hypothesis `hkeep` of the anchored lifting of
the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] applied to `P`, root `(p0, black)`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

theorem interfaceSector_lattice_mono {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (y : HexCoord)
    (hy : y ∈ diagonalLattice n Θ₁ Θ₂) :
    y ∈ diagonalLattice
      (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).n
      (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).Θ₁
      (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).Θ₂ := by
  rw [U.sectorEquiv.apply_symm_apply]
  exact hy

/-- **A retained label has its projected carrier inside the ball** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "Keep only contact
terms with `A_X^φ ⊂ W` ... its projection stays in `W`"). -/
theorem interfaceKeep_carrier_mem_ball {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (T : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (hx : interfacePerturbedRetainClosedContactInWindow U hn M hM φ T x) :
    ∀ v ∈ U.projectedCarrier (interfacePhysicalContactWorld U hn M) x,
      quotientHex (diagonalLattice n Θ₁ Θ₂) v ∈ T := by
  intro v hv
  obtain ⟨c, i, hc1, hc2, hvc⟩ := interfaceReference_triangle_cover φ hφ v
  have href : ((c, i), true) ∈ orientedReferenceFaces φ.1 :=
    ⟨by simp [IsReferencePlaquette, hc1, hc2], hc1⟩
  have hf : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ((c, i), true) ∈
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := ⟨_, href, rfl⟩
  let s0 := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  let p := interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk c, i)
  have hpref : p ∈ interfacePhysicalContactFaces U hn M hM φ := by
    rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces]
    exact ⟨_, hf, rfl⟩
  let b₁ : Bond := InterfaceCylinderPlaquette.liftOne (U.sectorEquiv s0) (U.auxiliaryPlaquetteEquiv s0 p)
  have hb₁ : b₁ ∈ InterfaceCylinderPlaquette.lift (U.sectorEquiv s0) (U.auxiliaryPlaquetteEquiv s0 p) :=
    InterfaceCylinderPlaquette.liftOne_mem_lift _ _
  have hsymm := interfacePhysicalPlaquetteEquiv_symm_of_lift U hn M hM p b₁ hb₁
  have hsymm' : (interfacePhysicalPlaquetteEquiv U hn M hM).symm p = (QuotientAddGroup.mk c, i) :=
    Equiv.symm_apply_apply _ _
  rw [hsymm'] at hsymm
  obtain ⟨hmk0, hi0⟩ := Prod.ext_iff.mp hsymm
  have hmk : (QuotientAddGroup.mk c : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk b₁.1 := hmk0
  have hi : i = b₁.2 := hi0
  have ht : c - b₁.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have := QuotientAddGroup.eq.mp hmk
    rw [interface_quotientPhysicalPeriods] at this
    have h2 := (physicalLattice n Θ₁ Θ₂).neg_mem this
    have h3 : c - b₁.1 = -(-c + b₁.1) := by abel
    rw [h3]
    exact h2
  have hdl : diagProj (c - b₁.1) ∈ diagonalLattice n Θ₁ Θ₂ := by
    rw [diagonalLattice_eq_map]
    exact ⟨_, ht, rfl⟩
  have hvc' := hvc
  have hcb : c = b₁.1 + (c - b₁.1) := by abel
  have e := plaquetteEdge_add b₁.1 (c - b₁.1) b₁.2
  rw [← hcb] at e
  have hvc2 : v = (plaquetteEdge c b₁.2).1 ∨ v = (plaquetteEdge c b₁.2).2 := by
    rw [← hi]; exact hvc
  have hmem : (⟨p, hpref⟩ : {p // p ∈ interfacePhysicalContactFaces U hn M hM φ}) ∈
      interfaceContactClosurePattern U (interfacePhysicalContactWorld U hn M)
        (interfacePhysicalContactFaces U hn M hM φ) x := by
    unfold interfaceContactClosurePattern
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_attach _ _, ?_⟩
    show ∃ q, q ∈ (projectedPlaquetteTriangles b₁ : Set HexVertex) ∧ ∃ v, v ∈
        U.projectedCarrier (interfacePhysicalContactWorld U hn M) x ∧
        ∃ d : ↥(diagonalLattice (U.sectorEquiv s0).n (U.sectorEquiv s0).Θ₁ (U.sectorEquiv s0).Θ₂),
          translateHex d.val q = v
    have hd := interfaceSector_lattice_mono U hn M _ hdl
    rcases hvc2 with h | h
    · refine ⟨(plaquetteEdge b₁.1 b₁.2).1, ?_, v, hv, ⟨⟨_, hd⟩, ?_⟩⟩
      · simp [projectedPlaquetteTriangles]
      · rw [h, e.1]
    · refine ⟨(plaquetteEdge b₁.1 b₁.2).2, ?_, v, hv, ⟨⟨_, hd⟩, ?_⟩⟩
      · simp [projectedPlaquetteTriangles]
      · rw [h, e.2]
  have hsub := hx ⟨p, hpref⟩ hmem
  rw [hsymm'] at hsub
  exact hsub (quotientHex_mem_interfaceQuotientPlaquetteTriangles (c, i) v
    (by simpa [projectedPlaquetteTriangles] using hvc'))

theorem interfaceConnectedCarrierProjection_nonempty (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) (root : InterfaceCylinderLiftRoot S N) :
    (interfaceConnectedCarrierProjection S N root).Nonempty :=
  ⟨(plaquetteEdge root.val.1 root.val.2).1, root.val, ⟨root.2, SimpleGraph.Reachable.refl _⟩,
    by simp [projectedPlaquetteTriangles]⟩

/-- The projected carrier of a label of an auxiliary sector is nonempty and honeycomb-connected. -/
theorem interfaceProjectedCarrier_connected {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (x : U.family.Label (some s)) :
    (U.projectedCarrier (some s) x).Nonempty ∧
      ∀ a ∈ U.projectedCarrier (some s) x, ∀ b ∈ U.projectedCarrier (some s) x,
        Relation.ReflTransGen (BallAdj honeycomb (U.projectedCarrier (some s) x)) a b := by
  unfold InterfacePerturbation.projectedCarrier interfaceProjectedCarrierOf
  exact ⟨interfaceConnectedCarrierProjection_nonempty _ _ _,
    interfaceConnectedCarrierProjection_connected _ _ _⟩

/-- The shortest nonzero vector of the diagonal period lattice has `ℓ¹`-length at least `n`. -/
theorem diagonalLattice_hexL1_shortest (n Θ₁ Θ₂ : ℕ+) :
    ∀ t ∈ diagonalLattice n Θ₁ Θ₂, t ≠ 0 → ((n : ℕ) : ℤ) ≤ hexL1 t 0 := by
  intro t ht hne
  have := diagonalLattice_shortest n Θ₁ Θ₂ t ht hne
  simpa [hexL1] using this

/-- **A retained label lies over the root component of the ball pattern** (the hypothesis `hkeep` of
`interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_keep`, discharged for the pattern of the ball;
the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  The ball `T` is covered by lifts in the `ℓ¹`-ball of radius `R` about `p0`
(`hT`, from `interfaceBallTriangle_lift`), the period lattice has shortest vector `n ≥ 2 R + 4`. -/
theorem interfaceKeepOver_of_ballPattern {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (T : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (p0 : HexCoord) (R : ℤ) (hR : 0 ≤ R)
    (hN : 2 * R + 4 ≤ ((n : ℕ) : ℤ))
    (hT : ∀ y ∈ T, ∃ v : HexVertex, quotientHex (diagonalLattice n Θ₁ Θ₂) v = y ∧
      hexL1 v.1 p0 ≤ R)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (hx : interfacePerturbedRetainClosedContactInWindow U hn M hM φ T x) :
    interfaceKeepOver U hn M
      (ballPattern (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) p0 R)
      (ballRoot (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) p0 R hR) x := by
  have hL := diagonalLattice_hexL1_shortest n Θ₁ Θ₂
  obtain ⟨hne, hconn⟩ := interfaceProjectedCarrier_connected U
    (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) x
  have hball := interfaceKeep_carrier_mem_ball U hn M hM φ hφ T x hx
  have hsub : U.projectedCarrier (interfacePhysicalContactWorld U hn M) x ⊆
      (ballPattern (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) p0 R).liftSupport := by
    intro v hv
    obtain ⟨u, hu, hu1⟩ := hT _ (hball v hv)
    exact (mem_ballPattern_support _ p0 R _).mpr ⟨u, ballCore_subset_sigma _ p0 R hu1, hu⟩
  obtain ⟨d, hd, hdS⟩ := ballPattern_connected_subset
    (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) p0 R _ hN hL _ hsub hconn hne
  refine ⟨⟨d, hd⟩, ?_⟩
  rintro w ⟨u, hu, rfl⟩
  rw [ballPattern_liftComponent_eq _ p0 R _ hR hN hL]
  exact hdS u hu

end
end TiltedIsing.Impl.Interface

/-!
## Statement -- `InterfaceBallKeep`, `InterfaceBallKeepLabels`

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("Keep only contact terms with `A_X^φ ⊂ W`"), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("its projection stays in
`W` and its contacts are anchored at actual faces"), the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (hypothesis `hkeep` of the anchored
lifting).
* `interfaceReference_triangle_cover`: every triangle lies in a plaquette of the monotone reference (perfect matching);
* `interfaceConnectedCarrierProjection_connected`, `interfaceProjectedCarrier_connected`: the projected carrier of a
  label of an auxiliary sector is nonempty and honeycomb-connected;
* `interfaceKeep_carrier_mem_ball`: a label retained by `interfacePerturbedRetainClosedContactInWindow U hn M hM φ T`
  has every triangle of its projected carrier in `T` (quotient triangles);
* `interfaceKeepOver_of_ballPattern`: under `hT` (each triangle of `T` has a lift in the `ℓ¹`-ball of radius `R`
  about `p0`), `0 ≤ R`, `2 R + 4 ≤ n`, such a label satisfies `interfaceKeepOver U hn M (ballPattern Mp p0 R)
  (ballRoot Mp p0 R hR)` with `Mp = honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M`.  Premises: `hn : 3 ≤ n`,
  `M ∈ gammaCompatible`, `φ` monotone.  No relation between `M` and `φ` is needed.
-/
