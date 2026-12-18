-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterConvergence
public import TiltedIsing.Impl.Ising.RestrictedGasReserve
public import TiltedIsing.Impl.Ising.MatchingCylinderCarrierEquiv
import Mathlib.Tactic

/-!
# Transport the finite-cylinder contour carrier to a matching sector

The finite contour carrier and the infinite matching-sector carrier are identified by
descending the contour filling through the common physical period lattice. This is the carrier
map needed to compare their ordered Ursell tuples (§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

/-- For a matching in the physical sector, its period lattice is the tilted physical period
lattice used by the finite-cylinder contours. -/
theorem restrictedGas_sectorPeriod_iff {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (v : Cube) :
    v ∈ matchingPeriodLattice
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) ↔
      TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v := by
  change v ∈ contourSectorLattice n Θ₁ Θ₂ S ↔ _
  rw [contourSectorLattice_eq_physicalLattice n Θ₁ Θ₂ S hS]
  exact Lozenge.mem_physicalLattice n Θ₁ Θ₂ v

private theorem restrictedGas_closedContour_spin_eq_period {n Θ₁ Θ₂ : ℕ+}
    (H : ℕ) (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ H τ)
    {c d : Cube} (h : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (d - c)) :
    τ c = τ d := by
  let g₁ : Cube := (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
  let g₂ : Cube := (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
  have hp₁ : Function.Periodic τ g₁ := by
    intro x
    rcases x with ⟨x, y, z⟩
    simpa [g₁, Prod.add_def, sub_eq_add_neg] using (hτ.1 (x, y, z)).1
  have hp₂ : Function.Periodic τ g₂ := by
    intro x
    rcases x with ⟨x, y, z⟩
    simpa [g₂, Prod.add_def, sub_eq_add_neg] using (hτ.1 (x, y, z)).2
  obtain ⟨a, b, hab⟩ := h
  have hrepr : (d - c) = a • g₁ + b • g₂ := by
    rw [hab]
    ext <;> simp [g₁, g₂, Prod.smul_def] <;> ring
  have hp : Function.Periodic τ (d - c) := by
    rw [hrepr]
    exact (hp₁.zsmul a).add_period (hp₂.zsmul b)
  have hc : c + (d - c) = d := by abel
  calc
    τ c = τ (c + (d - c)) := (hp c).symm
    _ = τ d := by rw [hc]

theorem restrictedGas_matchingPlaquette_eq_iff {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (b b' : Bond) :
    matchingCylinderPlaquetteMk
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b =
      matchingCylinderPlaquetteMk
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b' ↔
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' := by
  constructor
  · intro h
    rcases b with ⟨c, i⟩
    rcases b' with ⟨c', i'⟩
    change (QuotientAddGroup.mk c, i) = (QuotientAddGroup.mk c', i') at h
    rcases Prod.mk.inj h with ⟨hc, hi⟩
    have hperiod : c - c' ∈ matchingPeriodLattice
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) :=
      QuotientAddGroup.eq_iff_sub_mem.mp hc
    have hsource := (restrictedGas_sectorPeriod_iff S hS (c - c')).mp hperiod
    apply Quotient.sound
    refine ⟨c - c', hsource, ?_⟩
    apply Prod.ext
    · change c = c' + (c - c')
      abel
    · exact hi
  · intro h
    rcases b with ⟨c, i⟩
    rcases b' with ⟨c', i'⟩
    rcases Quotient.exact h with ⟨δ, hδ, hbond⟩
    change (c, i) = (c' + δ, i') at hbond
    have hdir : i = i' := congrArg (fun x : Bond => x.2) hbond
    have hδ' : δ ∈ matchingPeriodLattice
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) :=
      (restrictedGas_sectorPeriod_iff S hS δ).mpr hδ
    have hcoord : c = c' + δ := congrArg Prod.fst hbond
    have hdiff : c - c' = δ := by rw [hcoord]; abel_nf
    change (QuotientAddGroup.mk c, i) = (QuotientAddGroup.mk c', i')
    apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [hdiff]
      exact hδ'
    · exact hdir

/-- Same plaquette in the finite tilted quotient is equality after descent. -/
theorem restrictedGas_samePlaquette_iff {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (b b' : Bond) :
    SameCylinderPlaquette n Θ₁ Θ₂ b b' ↔
      matchingCylinderPlaquetteMk
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b =
      matchingCylinderPlaquetteMk
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b' := by
  rw [restrictedGas_matchingPlaquette_eq_iff S hS b b']
  constructor
  · intro h
    apply Quotient.sound
    exact h
  · intro h
    have hrel : PeriodEquivalentPlaquette n Θ₁ Θ₂ b b' := Quotient.exact h
    exact hrel

private theorem restrictedGas_inPeriod_add {n Θ₁ Θ₂ : ℕ+} {u v : Cube}
    (hu : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ u)
    (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (u + v) := by
  rcases hu with ⟨a, b, rfl⟩
  rcases hv with ⟨c, d, rfl⟩
  refine ⟨a + c, b + d, ?_⟩
  ext <;> simp <;> ring

private theorem restrictedGas_plaquetteAdj_translate (v : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond v b) (translateBond v b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hinj : Function.Injective (translateBond v) := by
    intro x y hxy
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    change (x + v, i) = (y + v, j) at hxy
    have hx : x + v = y + v := congrArg Prod.fst hxy
    have hi : i = j := congrArg Prod.snd hxy
    exact Prod.ext (add_right_cancel hx) hi
  refine ⟨fun heq => hne (hinj heq), c + v, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst b <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with h | h | h | h <;> subst b' <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]

private theorem restrictedGas_cylinderPlaquetteAdj_symm {n Θ₁ Θ₂ : ℕ+}
    {b b' : Bond} (h : CylinderPlaquetteAdj n Θ₁ Θ₂ b b') :
    CylinderPlaquetteAdj n Θ₁ Θ₂ b' b := by
  rcases h with ⟨δ, hδ, hadj⟩
  have hsymm := TiltedIsing.Impl.Erasure.plaquetteAdj_symm b (translateBond δ b') hadj
  have htranslated := restrictedGas_plaquetteAdj_translate (-δ) hsymm
  have hcancel : translateBond (-δ) (translateBond δ b') = b' := by
    rcases b' with ⟨c, i⟩
    apply Prod.ext
    · simp [translateBond, add_assoc]
    · rfl
  rw [hcancel] at htranslated
  exact ⟨-δ, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hδ,
    htranslated⟩

/-- The lifted shared-edge relation is precisely adjacency in the matching-cylinder quotient. -/
theorem restrictedGas_cylinderPlaquetteAdj_iff {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (b b' : Bond) :
    CylinderPlaquetteAdj n Θ₁ Θ₂ b b' ↔
      matchingCylinderPlaquetteAdj
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
        (matchingCylinderPlaquetteMk
          (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b)
        (matchingCylinderPlaquetteMk
          (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b') := by
  constructor
  · rintro ⟨δ, hδ, hadj⟩
    refine ⟨b, translateBond δ b', rfl, ?_, hadj⟩
    apply (restrictedGas_matchingPlaquette_eq_iff S hS _ _).2
    exact Quotient.sound ⟨δ, hδ, rfl⟩
  · rintro ⟨a, a', ha, ha', hadj⟩
    have hA := (restrictedGas_matchingPlaquette_eq_iff S hS a b).1 ha
    have hB := (restrictedGas_matchingPlaquette_eq_iff S hS a' b').1 ha'
    rcases Quotient.exact hA with ⟨δ₁, hδ₁, hA'⟩
    rcases Quotient.exact hB with ⟨δ₂, hδ₂, hB'⟩
    have hshift : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (δ₂ - δ₁) := by
      have hneg := TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hδ₁
      convert restrictedGas_inPeriod_add hδ₂ hneg using 1 <;> abel
    have hleft : translateBond (-δ₁) a = b := by
      rw [hA']
      rcases b with ⟨c, i⟩
      apply Prod.ext
      · change c + δ₁ + -δ₁ = c
        abel
      · rfl
    have hright : translateBond (-δ₁) a' = translateBond (δ₂ - δ₁) b' := by
      rw [hB']
      rcases b' with ⟨c, i⟩
      apply Prod.ext
      · change c + δ₂ + -δ₁ = c + (δ₂ - δ₁)
        abel
      · rfl
    have hadj' := restrictedGas_plaquetteAdj_translate (-δ₁) hadj
    rw [hleft, hright] at hadj'
    exact ⟨δ₂ - δ₁, hshift, hadj'⟩

noncomputable def restrictedGasPlaquetteLift {n Θ₁ Θ₂ : ℕ+}
    {S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (p : MatchingCylinderPlaquette
      (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) : Bond :=
  ((Classical.choose (Quotient.exists_rep p.1)), p.2)

/-- The quotient map from the finite tilted cylinder to the matching cylinder. -/
noncomputable def restrictedGasPlaquetteMap {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) :
    CylinderPlaquetteQuotient n Θ₁ Θ₂ → MatchingCylinderPlaquette
      (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) :=
  Quotient.lift
    (matchingCylinderPlaquetteMk
      (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (fun b b' h => (restrictedGas_matchingPlaquette_eq_iff S hS b b').2
      (Quotient.sound h))

theorem restrictedGasPlaquetteMap_mk {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (b : Bond) :
    restrictedGasPlaquetteMap S hS
      (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b) =
        matchingCylinderPlaquetteMk
          (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b := rfl

/-- The physical finite-cylinder quotient plaquettes and the descended sector plaquettes are the
same carrier when the sector is the physical tilted sector (§6.6.1 [`sec:ising-bubbles`]).
This quotient equivalence is the carrier map used below for support and size transport. -/
noncomputable def restrictedGasPlaquetteEquiv {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) :
    CylinderPlaquetteQuotient n Θ₁ Θ₂ ≃ MatchingCylinderPlaquette
      (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) where
  toFun := restrictedGasPlaquetteMap S hS
  invFun := fun p => Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂)
    (restrictedGasPlaquetteLift p)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h b =>
      apply (restrictedGas_matchingPlaquette_eq_iff S hS _ _).1
      rw [restrictedGasPlaquetteMap_mk]
      apply Prod.ext
      · exact Classical.choose_spec (Quotient.exists_rep
          (QuotientAddGroup.mk b.1 : MatchingCylinderCube
            (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))))
      · rfl
  right_inv := by
    intro p
    rcases p with ⟨q, i⟩
    change matchingCylinderPlaquetteMk
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (restrictedGasPlaquetteLift (q, i)) = (q, i)
    apply Prod.ext
    · exact Classical.choose_spec (Quotient.exists_rep q)
    · rfl

/-- The quotient map of an actual bond representative is the prescribed plaquette class. -/
theorem restrictedGasPlaquetteEquiv_mk {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (b : Bond) :
    restrictedGasPlaquetteMap S hS
      (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b) =
        matchingCylinderPlaquetteMk
          (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b := rfl

/-- The equivalence sends a finite-cylinder class to the matching-cylinder class of any lift. -/
theorem restrictedGasPlaquetteEquiv_apply_mk {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (b : Bond) :
    restrictedGasPlaquetteEquiv S hS
      (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b) =
        matchingCylinderPlaquetteMk
          (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b := by
  rfl

/-- Every lifted disagreement bond of a finite-cylinder contour represents a member of its
finite quotient support. -/
private theorem restrictedGas_contourSupport_mem_of_bond
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ) (γ : IsingContour n Θ₁ Θ₂ H) (b : Bond)
    (hb : b ∈ γ.1) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b ∈
      contourPlaquetteSupport n Θ₁ Θ₂ H γ := by
  rcases b with ⟨c, i⟩
  let τ := contourFilling n Θ₁ Θ₂ H γ
  have hdis : (c, i) ∈ disagreementBonds τ := by
    rw [(contourFilling_spec n Θ₁ Θ₂ H γ).2.1]
    exact hb
  have hdis_eval : τ c ≠ τ (c + TiltedIsing.unitVec i) := by
    simpa [disagreementBonds] using hdis
  obtain ⟨d, hperiod, hx₀, hx₁, hy₀, hy₁⟩ :=
    TiltedIsing.Impl.exists_fundamental_cube n Θ₁ Θ₂ c
  have hstart : τ c = τ d :=
    restrictedGas_closedContour_spin_eq_period H τ
      (contourFilling_spec n Θ₁ Θ₂ H γ).1 hperiod
  have hend : τ (c + TiltedIsing.unitVec i) =
      τ (d + TiltedIsing.unitVec i) := by
    apply restrictedGas_closedContour_spin_eq_period H τ
      (contourFilling_spec n Θ₁ Θ₂ H γ).1
    convert hperiod using 1 <;> abel
  have hdis' : τ d ≠ τ (d + TiltedIsing.unitVec i) := by
    intro heq
    apply hdis_eval
    exact hstart.trans (heq.trans hend.symm)
  have hb₀ : (d, i) ∈ polymerCellDisagreements n τ :=
    ⟨hx₀, hx₁, hy₀, hy₁, hdis'⟩
  have hmem := (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ H γ _).2
    ⟨(d, i), hb₀, rfl⟩
  have hquot : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (d, i) =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (c, i) := by
    apply Quotient.sound
    refine ⟨d - c, hperiod, ?_⟩
    apply Prod.ext
    · change d = c + (d - c)
      abel
    · rfl
  rw [← hquot]
  exact hmem

/-- The finite quotient support maps exactly to the descended boundary support. -/
theorem restrictedGas_contourSupport_map {n Θ₁ Θ₂ : ℕ+}
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ H) :
    (contourPlaquetteSupport n Θ₁ Θ₂ H γ).map
        (restrictedGasPlaquetteEquiv S hS).toEmbedding =
      (finiteCylinderContourMatching n Θ₁ Θ₂ H
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ
        (restrictedGas_sectorPeriod_iff S hS)).boundary_finite.toFinset := by
  classical
  let P := S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let η := finiteCylinderContourMatching n Θ₁ Θ₂ H P γ
    (restrictedGas_sectorPeriod_iff S hS)
  ext p
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
    rcases (mem_contourPlaquetteSupport_iff n Θ₁ Θ₂ H γ q).mp hq with
      ⟨b, hbpoly, hqb⟩
    rcases hbpoly with ⟨_, _, _, _, hdis⟩
    have hb : b ∈ γ.1 := by
      rw [← (contourFilling_spec n Θ₁ Θ₂ H γ).2.1]
      exact hdis
    have hbound := (finiteCylinderContourMatching_boundary_iff n Θ₁ Θ₂ H P γ
      (restrictedGas_sectorPeriod_iff S hS) b).mpr hb
    have heq : (restrictedGasPlaquetteEquiv S hS) q = matchingCylinderPlaquetteMk P b := by
      rw [← hqb]
      exact restrictedGasPlaquetteEquiv_apply_mk S hS b
    have hqp' : (restrictedGasPlaquetteEquiv S hS) q = p := hqp
    apply η.boundary_finite.mem_toFinset.mpr
    rw [hqp'.symm.trans heq]
    exact hbound
  · intro hp
    have hp' : p ∈ matchingCylinderBoundary P η.filling :=
      (η.boundary_finite.mem_toFinset).mp hp
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective p.1
    let b : Bond := (c, p.2)
    have hpb : matchingCylinderPlaquetteMk P b = p := by
      apply Prod.ext
      · exact hc
      · rfl
    have hpbound : matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P η.filling := by
      rw [hpb]
      exact hp'
    have hb : b ∈ γ.1 :=
      (finiteCylinderContourMatching_boundary_iff n Θ₁ Θ₂ H P γ
        (restrictedGas_sectorPeriod_iff S hS) b).mp (by simpa [η] using hpbound)
    let q : CylinderPlaquetteQuotient n Θ₁ Θ₂ :=
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b
    have hq : q ∈ contourPlaquetteSupport n Θ₁ Θ₂ H γ :=
      restrictedGas_contourSupport_mem_of_bond n Θ₁ Θ₂ H γ b hb
    apply Finset.mem_map.mpr
    refine ⟨q, hq, ?_⟩
    have hmap : (restrictedGasPlaquetteEquiv S hS) q = p := by
      calc
        (restrictedGasPlaquetteEquiv S hS) q = matchingCylinderPlaquetteMk P b := by
          simpa [q] using restrictedGasPlaquetteEquiv_apply_mk S hS b
        _ = p := hpb
    change (restrictedGasPlaquetteEquiv S hS) q = p
    exact hmap

/-- A finite-cylinder contour, descended to the common infinite matching-cylinder contour
carrier. The sole sector premise identifies the horizontal period lattices. -/
@[expose] noncomputable def isingContourToMatchingSector
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂)
    (γ : IsingContour n Θ₁ Θ₂ H) : MatchingSectorContour n Θ₁ Θ₂ S :=
  matchingCylinderSupportContour n Θ₁ Θ₂ S
    (finiteCylinderContourMatching n Θ₁ Θ₂ H
      (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ
      (restrictedGas_sectorPeriod_iff S hS))

/-- The descended carrier has the same filling on every lifted cube. -/
theorem isingContourToMatchingSector_filling
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂)
    (γ : IsingContour n Θ₁ Θ₂ H) (c : Cube) :
    filling (isingContourToMatchingSector n Θ₁ Θ₂ H S hS γ)
      (QuotientAddGroup.mk c) = contourFilling n Θ₁ Θ₂ H γ c := by
  unfold isingContourToMatchingSector
  change MatchingCylinder.filling
      (matchingCylinderSupportContour n Θ₁ Θ₂ S
        (finiteCylinderContourMatching n Θ₁ Θ₂ H
          (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ
          (restrictedGas_sectorPeriod_iff S hS)))
      (QuotientAddGroup.mk c) = _
  rw [matchingCylinderSupportContour_filling]
  exact finiteCylinderContourMatching_filling_mk n Θ₁ Θ₂ H
    (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ
    (restrictedGas_sectorPeriod_iff S hS) c

/-- The finite-cylinder-to-sector contour map is injective. -/
theorem isingContourToMatchingSector_injective
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) :
    Function.Injective (isingContourToMatchingSector n Θ₁ Θ₂ H S hS) := by
  intro γ δ h
  apply Subtype.ext
  have hfill : contourFilling n Θ₁ Θ₂ H γ = contourFilling n Θ₁ Θ₂ H δ := by
    funext c
    have h' := congrArg
      (fun τ => MatchingCylinder.filling τ (QuotientAddGroup.mk c)) h
    simpa only [isingContourToMatchingSector_filling] using h'
  calc
    γ.1 = disagreementBonds (contourFilling n Θ₁ Θ₂ H γ) :=
      (contourFilling_spec n Θ₁ Θ₂ H γ).2.1.symm
    _ = disagreementBonds (contourFilling n Θ₁ Θ₂ H δ) := congrArg disagreementBonds hfill
    _ = δ.1 := (contourFilling_spec n Θ₁ Θ₂ H δ).2.1

/-- The descended contour has exactly the finite-cylinder plaquette count. -/
theorem isingContourToMatchingSector_mass
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂)
    (γ : IsingContour n Θ₁ Θ₂ H) :
    MatchingCylinder.mass (isingContourToMatchingSector n Θ₁ Θ₂ H S hS γ) =
      contourArea n Θ₁ Θ₂ H γ := by
  let P := S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let η := finiteCylinderContourMatching n Θ₁ Θ₂ H P γ
    (restrictedGas_sectorPeriod_iff S hS)
  have hcard : (η.boundary_finite.toFinset).card =
      (contourPlaquetteSupport n Θ₁ Θ₂ H γ).card := by
    have h := congrArg Finset.card (restrictedGas_contourSupport_map S hS H γ)
    simpa [η, P] using h.symm
  calc
    MatchingCylinder.mass (isingContourToMatchingSector n Θ₁ Θ₂ H S hS γ) =
        matchingCylinderContourSize η := by
      rw [isingContourToMatchingSector]
      exact matchingCylinderSupportContour_mass n Θ₁ Θ₂ S η
    _ = (η.boundary_finite.toFinset).card :=
      matchingCylinderContourSize_eq_support_card η
    _ = (contourPlaquetteSupport n Θ₁ Θ₂ H γ).card := hcard
    _ = contourArea n Θ₁ Θ₂ H γ := contourPlaquetteSupport_card n Θ₁ Θ₂ H γ

/-- Physical contour activity is unchanged by passage to the infinite sector carrier. -/
theorem isingContourToMatchingSector_activity
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (β : ℝ)
    (γ : IsingContour n Θ₁ Θ₂ H) :
    MatchingCylinder.activity β (isingContourToMatchingSector n Θ₁ Θ₂ H S hS γ) =
      contourActivity n Θ₁ Θ₂ H β γ := by
  simp [MatchingCylinder.activity, contourActivity,
    isingContourToMatchingSector_mass n Θ₁ Θ₂ H S hS γ]

/-- The image contour has precisely the plaquettes represented by its finite-cylinder bonds. -/
theorem isingContourToMatchingSector_support_iff
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂)
    (γ : IsingContour n Θ₁ Θ₂ H)
    (p : MatchingCylinderPlaquette
      (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    p ∈ (isingContourToMatchingSector n Θ₁ Θ₂ H S hS γ).val ↔
      ∃ b ∈ γ.1,
        matchingCylinderPlaquetteMk
          (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b = p := by
  let P := S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let η := finiteCylinderContourMatching n Θ₁ Θ₂ H P γ
    (restrictedGas_sectorPeriod_iff S hS)
  change p ∈ η.boundary_finite.toFinset ↔ _
  constructor
  · intro hp
    have hp' : p ∈ matchingCylinderBoundary P η.filling :=
      η.boundary_finite.mem_toFinset.mp hp
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective p.1
    let b : Bond := (c, p.2)
    have hpb : matchingCylinderPlaquetteMk P b = p := by
      apply Prod.ext
      · exact hc
      · rfl
    have hbound : matchingCylinderPlaquetteMk P b ∈ matchingCylinderBoundary P η.filling := by
      rw [hpb]
      exact hp'
    have hb : b ∈ γ.1 := by
      exact (finiteCylinderContourMatching_boundary_iff n Θ₁ Θ₂ H P γ
        (restrictedGas_sectorPeriod_iff S hS) b).mp (by simpa [η] using hbound)
    exact ⟨b, hb, hpb⟩
  · rintro ⟨b, hb, rfl⟩
    apply η.boundary_finite.mem_toFinset.mpr
    exact (finiteCylinderContourMatching_boundary_iff n Θ₁ Θ₂ H P γ
      (restrictedGas_sectorPeriod_iff S hS) b).mpr hb

/-- The finite-cylinder and descended contour gases have the same pairwise incompatibility
relation (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingContoursIncompatible_iff
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂)
    (γ δ : IsingContour n Θ₁ Θ₂ H) :
    contoursIncompatible γ δ ↔
      MatchingCylinder.Incompatible
        (isingContourToMatchingSector n Θ₁ Θ₂ H S hS γ)
        (isingContourToMatchingSector n Θ₁ Θ₂ H S hS δ) := by
  constructor
  · rintro ⟨b, hb, b', hb', hrel⟩
    let P := S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
    let p := matchingCylinderPlaquetteMk P b
    let q := matchingCylinderPlaquetteMk P b'
    refine ⟨p, (isingContourToMatchingSector_support_iff n Θ₁ Θ₂ H S hS γ p).2
      ⟨b, hb, rfl⟩, q, (isingContourToMatchingSector_support_iff n Θ₁ Θ₂ H S hS δ q).2
      ⟨b', hb', rfl⟩, ?_⟩
    rcases hrel with hsame | hadj
    · exact Or.inl ((restrictedGas_samePlaquette_iff S hS b b').mp hsame)
    · have hqadj := (restrictedGas_cylinderPlaquetteAdj_iff S hS b b').mp hadj
      change p = q ∨ (matchingCylinderPlaquetteGraph P).Adj p q
      by_cases hpq : p = q
      · exact Or.inl hpq
      · right
        change p ≠ q ∧
          (matchingCylinderPlaquetteAdj P p q ∨ matchingCylinderPlaquetteAdj P q p)
        exact ⟨hpq, Or.inl hqadj⟩
  · rintro ⟨p, hp, q, hq, hrel⟩
    obtain ⟨b, hb, rfl⟩ :=
      (isingContourToMatchingSector_support_iff n Θ₁ Θ₂ H S hS γ p).mp hp
    obtain ⟨b', hb', rfl⟩ :=
      (isingContourToMatchingSector_support_iff n Θ₁ Θ₂ H S hS δ q).mp hq
    change _ ∨ (matchingCylinderPlaquetteGraph
      (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))).Adj _ _ at hrel
    rcases hrel with hsame | hadj
    · exact ⟨b, hb, b', hb', Or.inl
        ((restrictedGas_samePlaquette_iff S hS b b').mpr hsame)⟩
    · change (matchingCylinderPlaquetteGraph
        (S.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))).Adj _ _ at hadj
      change _ ∧ (matchingCylinderPlaquetteAdj _ _ _ ∨
        matchingCylinderPlaquetteAdj _ _ _) at hadj
      rcases hadj.2 with hadj | hadj
      · exact ⟨b, hb, b', hb', Or.inr
          ((restrictedGas_cylinderPlaquetteAdj_iff S hS b b').mpr hadj)⟩
      · have hsrc := (restrictedGas_cylinderPlaquetteAdj_iff S hS b' b).mpr hadj
        exact ⟨b, hb, b', hb', Or.inr
          (restrictedGas_cylinderPlaquetteAdj_symm hsrc)⟩

/-- The ordered finite-cylinder cluster tuple mapped componentwise to the common carrier. -/
@[expose] noncomputable def isingUrsellTupleToMatchingSector
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) :
    (Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ H) →
      MatchingSectorUrsellTuple n Θ₁ Θ₂ S :=
  fun p => ⟨p.1, fun i => isingContourToMatchingSector n Θ₁ Θ₂ H S hS (p.2 i)⟩

/-- Tuple transport remains injective, because the contour transport is injective. -/
theorem isingUrsellTupleToMatchingSector_injective
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) :
    Function.Injective (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ H S hS) := by
  intro p q hpq
  rcases p with ⟨k, xs⟩
  rcases q with ⟨l, ys⟩
  have hk : k = l := congrArg Sigma.fst hpq
  cases hk
  have hxs :
      (fun i => isingContourToMatchingSector n Θ₁ Θ₂ H S hS (xs i)) =
        (fun i => isingContourToMatchingSector n Θ₁ Θ₂ H S hS (ys i)) :=
    eq_of_heq (Sigma.ext_iff.mp hpq).2
  have hxy : xs = ys := by
    funext i
    exact isingContourToMatchingSector_injective n Θ₁ Θ₂ H S hS (congrFun hxs i)
  cases hxy
  rfl

/-- Ordered tuple mass is preserved by the finite-cylinder carrier inclusion. -/
theorem isingUrsellTupleToMatchingSector_mass
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ H) :
    matchingSectorUrsellTupleMass
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ H S hS p) =
      ∑ i : Fin (p.1 + 1), contourArea n Θ₁ Θ₂ H (p.2 i) := by
  classical
  simp only [matchingSectorUrsellTupleMass, isingUrsellTupleToMatchingSector]
  apply Finset.sum_congr rfl
  intro i hi
  exact isingContourToMatchingSector_mass n Θ₁ Θ₂ H S hS (p.2 i)

/-- The product of physical contour activities is preserved on every ordered tuple. -/
theorem isingUrsellTupleToMatchingSector_activityProduct
    (n Θ₁ Θ₂ : ℕ+) (H : ℕ)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hS : S ∈ gammaCompatible n Θ₁ Θ₂) (β : ℝ)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ H) :
    (∏ i : Fin (p.1 + 1), MatchingCylinder.activity β
      (isingContourToMatchingSector n Θ₁ Θ₂ H S hS (p.2 i))) =
    ∏ i : Fin (p.1 + 1), contourActivity n Θ₁ Θ₂ H β (p.2 i) := by
  classical
  apply Finset.prod_congr rfl
  intro i hi
  exact isingContourToMatchingSector_activity n Θ₁ Θ₂ H S hS β (p.2 i)

end TiltedIsing.Impl.Ising

end
