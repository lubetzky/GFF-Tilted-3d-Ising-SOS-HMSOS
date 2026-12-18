-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRows
import TiltedIsing.Impl.RG.CanonicalMatchingSupport
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost
import TiltedIsing.Impl.Interface.ContactSharing

/-! # Singleton cover for the mark carriers on an auxiliary matching -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

private def auxiliaryBondTriangles (S : InterfaceMatchingSector) (b : Bond) :
    Finset (QuotientHexVertex (diagonalLattice S.n S.Θ₁ S.Θ₂)) :=
  (projectedPlaquetteTriangles b).image (quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂))

private theorem auxiliaryBondTriangles_eq_of_projection (S : InterfaceMatchingSector) {b b' : Bond}
    (h : interfaceCylinderPlaquetteProjection S b = interfaceCylinderPlaquetteProjection S b') :
    auxiliaryBondTriangles S b = auxiliaryBondTriangles S b' := by
  have hi : b.2 = b'.2 := congrArg Prod.fst h
  have hd : b.1 - b'.1 ∈ S.periodLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd h)
  rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range] at hd
  obtain ⟨d, hd⟩ := hd
  let k := matchingPeriodHom S.planeMatching d
  have hb : b = interfaceTranslateBond k b' := by
    apply Prod.ext
    · change b.1 = b'.1 + k
      change k = b.1 - b'.1 at hd
      rw [hd]
      abel
    · exact hi
  have hp : diagProj k = d.val := matchingPeriodHom_projection S.planeMatching d
  have hq (v : HexVertex) : quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂)
      (translateHex (diagProj k) v) = quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) v := by
    apply (quotientHex_eq_iff _ _ _).mpr
    change (v.1 + diagProj k - v.1) ∈ _ ∧ v.2 = v.2
    rw [hp, add_sub_cancel_left]
    exact ⟨d.property, rfl⟩
  ext q
  change q ∈ (projectedPlaquetteTriangles b).image _ ↔
    q ∈ (projectedPlaquetteTriangles b').image _
  rw [hb]
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    have hv' : v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond k b') : Set HexVertex) := hv
    rw [projectedPlaquetteTriangles_translateBond] at hv'
    obtain ⟨w, hw, rfl⟩ := hv'
    exact Finset.mem_image.mpr ⟨w, hw, (hq w).symm⟩
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_image.mpr
    refine ⟨translateHex (diagProj k) w, ?_, hq w⟩
    change translateHex (diagProj k) w ∈
      (projectedPlaquetteTriangles (interfaceTranslateBond k b') : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨w, hw, rfl⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "L" => diagonalLattice (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S)

private def auxiliaryContactTriangles (p : U.family.Plaquette (some s)) :
    Finset (QuotientHexVertex L) :=
  auxiliaryBondTriangles S (InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s p))

private theorem auxiliaryContactTriangles_card_le (p : U.family.Plaquette (some s)) :
    (auxiliaryContactTriangles U s p).card ≤ 2 := by
  unfold auxiliaryContactTriangles auxiliaryBondTriangles
  exact Finset.card_image_le.trans (Finset.card_insert_le _ _ |>.trans (by simp))

private theorem auxiliaryContactTriangles_mem_tile (p : ↥Ref) {v : QuotientHexVertex L}
    (hv : v ∈ auxiliaryContactTriangles U s p.val) :
    let t := auxiliaryContactReferenceTile U s p
    v = t.1 ∨ v = quotientNeighbor L t.1 t.2 := by
  obtain ⟨⟨c, j⟩, hc, he⟩ := (auxiliaryContactReferenceEquiv U s p).property
  change interfaceCylinderPlaquetteProjection S (c, j) = U.auxiliaryPlaquetteEquiv s p.val at he
  have hplat : IsSurfacePlaquette (auxiliaryReference S) c j :=
    (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S)
      (((c, j), auxiliaryReference S c)) ⟨hc, rfl⟩).2
  have htile := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s c j hplat p he.symm
  dsimp only at htile
  dsimp only
  rw [htile]
  unfold auxiliaryContactTriangles at hv
  rw [auxiliaryBondTriangles_eq_of_projection S
    ((interfaceCylinderPlaquetteProjection_liftOne S _).trans he.symm)] at hv
  let e := plaquetteEdge c j
  have hb : e.1.2 = true := by fin_cases j <;> rfl
  have he' : quotientNeighbor L (quotientHex L e.1) (edgeOrientation e.1 e.2) = quotientHex L e.2 := by
    rw [quotientNeighbor_mk]
    exact congrArg (quotientHex L) (lozengeNeighbor_edgeOrientation (plaquetteEdge_adj c j))
  change v ∈ ({e.1, e.2} : Finset HexVertex).image (quotientHex L) at hv
  change v = (projectPeriodicTile _ _ _ e).1 ∨
    v = quotientNeighbor L (projectPeriodicTile _ _ _ e).1 (projectPeriodicTile _ _ _ e).2
  simpa only [projectPeriodicTile, hb, ite_true, he'] using (show v = quotientHex L e.1 ∨ v = quotientHex L e.2 from by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hw]
      exact Or.inr rfl)

private theorem auxiliaryClosureFace_meets_carrierTriangles (x : U.family.Label (some s))
    (p : U.family.Plaquette (some s))
    (hp : interfacePlaquetteMeetsProjectedCarrier U (some s) p x) :
    ∃ v ∈ (U.family.carrier (some s) x).biUnion (auxiliaryContactTriangles U s),
      v ∈ auxiliaryContactTriangles U s p := by
  obtain ⟨q, hq, v, hv, d, hqv⟩ := hp
  obtain ⟨b, hb, hvb⟩ := hv
  obtain ⟨p', hp', hp'b⟩ := Finset.mem_map.mp hb.1
  change U.auxiliaryPlaquetteEquiv s p' = interfaceCylinderPlaquetteProjection S b at hp'b
  refine ⟨quotientHex L v, Finset.mem_biUnion.mpr ⟨p', hp', ?_⟩, ?_⟩
  · unfold auxiliaryContactTriangles
    rw [auxiliaryBondTriangles_eq_of_projection S
      ((interfaceCylinderPlaquetteProjection_liftOne S _).trans hp'b)]
    exact Finset.mem_image_of_mem _ hvb
  · have he : quotientHex L v = quotientHex L q := by
      rw [← hqv]
      apply (quotientHex_eq_iff _ _ _).mpr
      change (q.1 + d.val - q.1) ∈ L ∧ q.2 = q.2
      rw [add_sub_cancel_left]
      exact ⟨d.property, rfl⟩
    rw [he]
    exact Finset.mem_image_of_mem _ hq

/-- The closure of a mark carrier on the actual auxiliary matching has at
most two tiles per carrier plaquette. Distinct matching tiles cannot charge
the same projected carrier triangle (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryContactClosurePattern_card_le (x : U.family.Label (some s)) :
    (interfaceContactClosurePattern U (some s) Ref x).card ≤
      2 * C₀ * U.family.mass (some s) x := by
  let W := (U.family.carrier (some s) x).biUnion (auxiliaryContactTriangles U s)
  have hW : W.card ≤ 2 * (U.family.carrier (some s) x).card := by
    calc
      _ ≤ ∑ p ∈ U.family.carrier (some s) x, (auxiliaryContactTriangles U s p).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ U.family.carrier (some s) x, 2 :=
        Finset.sum_le_sum fun p _ => auxiliaryContactTriangles_card_le U s p
      _ = _ := by simp [Nat.mul_comm]
  have hC : (interfaceContactClosurePattern U (some s) Ref x).card ≤ W.card := by
    refine Finset.card_le_card_of_forall_subsingleton
      (fun (p : ↥Ref) (v : QuotientHexVertex L) => v ∈ auxiliaryContactTriangles U s p.val) ?_ ?_
    · intro p hp
      exact auxiliaryClosureFace_meets_carrierTriangles U s x p.val (Finset.mem_filter.mp hp).2
    · intro v _ p hp q hq
      apply (auxiliaryContactReferenceTile U s).injective
      exact canonicalMatchingTiles_eq_of_commonTriangle (U.sectorEquiv s).matching _ _
        (auxiliaryContactReferenceTile_mem U s p) (auxiliaryContactReferenceTile_mem U s q) v
        (auxiliaryContactTriangles_mem_tile U s p hp.2) (auxiliaryContactTriangles_mem_tile U s q hq.2)
  have hN := U.family.carrier_size_le (some s) x
  exact hC.trans (hW.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 hN))

/-- Matching-reference singleton tiles from either kind of actual normalized
mark are charged to that label's mass, before counting repeated occurrences. -/
theorem auxiliaryNormalizedMarkFootprint_card_le (l : AuxiliaryNormalizedMarkLabel U s) :
    (auxiliaryNormalizedMarkFootprint U s l).card ≤
      2 * C₀ * (l.elim (fun r => U.family.mass (some s) r.1) (U.family.mass (some s))) := by
  cases l with
  | inl r => exact Finset.card_image_le.trans (auxiliaryContactClosurePattern_card_le U s r.1)
  | inr x => exact Finset.card_image_le.trans (auxiliaryContactClosurePattern_card_le U s x)

/-- The distinct singleton additions from the marks of an actual gas term
cost at most twice the carrier constant times the total mark mass counted
with multiplicity (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_markUnion_card_le (g : (auxiliaryNormalizedGasData U s 0).Config) :
    let D := auxiliaryNormalizedGasData U s 0
    let F := g.support.filter fun o => match o with
      | .inl _ => False
      | .inr _ => True
    ((F.biUnion D.foot).card : ℝ) ≤
      2 * (C₀ : ℝ) * ∑ o ∈ F, (g o : ℝ) * auxiliaryGasObjectCost U s o := by
  intro D F
  have hcard : ((F.biUnion D.foot).card : ℝ) ≤ ∑ o ∈ F, ((D.foot o).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  apply hcard.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro (B | ⟨x, a⟩) ho
  · exact ((Finset.mem_filter.mp ho).2 : False).elim
  · have hg : (1 : ℝ) ≤ g (Sum.inr ⟨x, a⟩) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp ho).1)
    have hc := auxiliaryNormalizedMarkFootprint_card_le U s x
    have hc' : ((auxiliaryNormalizedMarkFootprint U s x).card : ℝ) ≤
        2 * (C₀ : ℝ) * (x.elim (fun r => U.family.mass (some s) r.1) (U.family.mass (some s)) : ℕ) := by
      exact_mod_cast hc
    cases x with
    | inl r =>
      change ((auxiliaryNormalizedMarkFootprint U s (.inl r)).card : ℝ) ≤
        2 * (C₀ : ℝ) * (g (Sum.inr ⟨.inl r, a⟩) * (U.family.mass (some s) r.1 : ℝ))
      simp only [Sum.elim_inl] at hc'
      have hm := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ)
        (U.family.mass (some s) r.1))
      rw [one_mul] at hm
      exact hc'.trans (mul_le_mul_of_nonneg_left hm (by positivity))
    | inr x =>
      change ((auxiliaryNormalizedMarkFootprint U s (.inr x)).card : ℝ) ≤
        2 * (C₀ : ℝ) * (g (Sum.inr ⟨.inr x, a⟩) * (U.family.mass (some s) x : ℝ))
      simp only [Sum.elim_inr] at hc'
      have hm := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ)
        (U.family.mass (some s) x))
      rw [one_mul] at hm
      exact hc'.trans (mul_le_mul_of_nonneg_left hm (by positivity))

end
end TiltedIsing.Impl.RG
