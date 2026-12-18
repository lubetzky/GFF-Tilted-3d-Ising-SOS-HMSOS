-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityCoefficient
public import TiltedIsing.Impl.Tetris.QuotientActivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint
public import TiltedIsing.Impl.Lozenge.TorusCardinality

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The physical periodic HMSOS activity

This connects the source transverse torus (§3.1.3 [`sec:periodic-hmsos`]) to the actual quotient
one-step activity (the proof of Lemma 2.15 [`lem:quotient-one-step`]). The transported activity is not a free weight.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

noncomputable section

local instance periodicLocalityTransverseDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A basis of the transverse period lattice, §3.1.3 [`sec:periodic-hmsos`]. -/
noncomputable def transversePeriodBasis (n Θ₁ Θ₂ : ℕ+) :
    Module.Basis (Fin 2) ℤ (transverseLattice n Θ₁ Θ₂) :=
  (Module.Basis.finTwoProd ℤ).map
    (AddMonoidHom.ofInjective (transversePeriods_injective n Θ₁ Θ₂)).toIntLinearEquiv

theorem transversePeriodBasis_coe (n Θ₁ Θ₂ : ℕ+) (i : Fin 2) :
    (transversePeriodBasis n Θ₁ Θ₂ i : transverseLattice n Θ₁ Θ₂) =
      transversePeriods n Θ₁ Θ₂ (Module.Basis.finTwoProd ℤ i) := by
  rw [transversePeriodBasis, Module.Basis.map_apply]
  rfl

theorem transversePeriodBasis_det (n Θ₁ Θ₂ : ℕ+) :
    (Module.Basis.finTwoProd ℤ).det (fun i =>
      ((transversePeriodBasis n Θ₁ Θ₂ i : transverseLattice n Θ₁ Θ₂) : HexCoord)) =
        ((n : ℕ) * (Θ₁ : ℕ) : ℤ) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  change (transversePeriodBasis n Θ₁ Θ₂ 0 : HexCoord).1 *
      (transversePeriodBasis n Θ₁ Θ₂ 1 : HexCoord).2 -
      (transversePeriodBasis n Θ₁ Θ₂ 1 : HexCoord).1 *
      (transversePeriodBasis n Θ₁ Θ₂ 0 : HexCoord).2 = _
  rw [transversePeriodBasis_coe, transversePeriodBasis_coe,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  simp [transversePeriods_apply]
  <;> ring

theorem transverseLattice_finiteIndex (n Θ₁ Θ₂ : ℕ+) :
    (transverseLattice n Θ₁ Θ₂).FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff]
  have hindex := AddSubgroup.index_eq_natAbs_det (Module.Basis.finTwoProd ℤ)
    (transverseLattice n Θ₁ Θ₂) (transversePeriodBasis n Θ₁ Θ₂)
  rw [transversePeriodBasis_det] at hindex
  rw [hindex]
  have hn : 0 < (n : ℕ) := n.pos
  have hΘ : 0 < (Θ₁ : ℕ) := Θ₁.pos
  simp [hn.ne', hΘ.ne']

/-- The period-coordinate isomorphism onto the transverse subgroup. -/
noncomputable def transversePeriodEquiv (n Θ₁ Θ₂ : ℕ+) :
    HexCoord ≃+ transverseLattice n Θ₁ Θ₂ :=
  AddMonoidHom.ofInjective (transversePeriods_injective n Θ₁ Θ₂)

@[simp] theorem transversePeriodEquiv_apply_val (n Θ₁ Θ₂ : ℕ+) (x : HexCoord) :
    ((transversePeriodEquiv n Θ₁ Θ₂ x : transverseLattice n Θ₁ Θ₂) : HexCoord) =
      transversePeriods n Θ₁ Θ₂ x := rfl

/-- The first physical coordinate, used as the sorted height offset. -/
def physicalFirstCoordinate : (ℤ × ℤ × ℤ) →+ ℤ where
  toFun c := c.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The finite quotient carrier with the physical height offset on each
transverse period, §3.1.3 [`sec:periodic-hmsos`]. -/
def periodicActivityQuotient (n Θ₁ Θ₂ : ℕ+) : FiniteTransverseQuotient where
  periods := transverseLattice n Θ₁ Θ₂
  finiteIndex := transverseLattice_finiteIndex n Θ₁ Θ₂
  heightOffset := physicalFirstCoordinate.comp
    ((physicalPeriods n Θ₁ Θ₂).comp
      (transversePeriodEquiv n Θ₁ Θ₂).symm.toAddMonoidHom)

theorem periodicActivityQuotient_heightOffset (n Θ₁ Θ₂ : ℕ+)
    (p : (periodicActivityQuotient n Θ₁ Θ₂).periods) :
    (periodicActivityQuotient n Θ₁ Θ₂).heightOffset p =
      (physicalPeriods n Θ₁ Θ₂ ((transversePeriodEquiv n Θ₁ Θ₂).symm p)).1 := rfl

/-- The transverse torus and the quotient carrier are the same quotient group. -/
def periodicTransverseSiteEquiv (n Θ₁ Θ₂ : ℕ+) :
    TransverseTorus n Θ₁ Θ₂ ≃+
      TransverseQuotientSites (periodicActivityQuotient n Θ₁ Θ₂) :=
  AddEquiv.refl _

/-- Transport supports between the two presentations of the transverse torus. -/
def periodicTransverseSupport (n Θ₁ Θ₂ : ℕ+)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    Finset (TransverseQuotientSites (periodicActivityQuotient n Θ₁ Θ₂)) :=
  D

/-- Supports have the same finite-set carrier in the two presentations of the transverse
torus. -/
def periodicTransverseSupportEquiv (n Θ₁ Θ₂ : ℕ+) :
    Finset (TransverseTorus n Θ₁ Θ₂) ≃
      Finset (TransverseQuotientSites (periodicActivityQuotient n Θ₁ Θ₂)) where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

@[simp] theorem mem_periodicTransverseSupport (n Θ₁ Θ₂ : ℕ+)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : TransverseTorus n Θ₁ Θ₂) :
    periodicTransverseSiteEquiv n Θ₁ Θ₂ x ∈ periodicTransverseSupport n Θ₁ Θ₂ D ↔
      x ∈ D := by
  rfl

theorem periodicTransverseSupport_card (n Θ₁ Θ₂ : ℕ+)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (periodicTransverseSupport n Θ₁ Θ₂ D).card = D.card := by
  rfl

theorem periodicSortingHeight_period (n Θ₁ Θ₂ : ℕ+)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexCoord) (p : HexCoord) :
    φ.height (v + transversePeriods n Θ₁ Θ₂ p) =
      φ.height v + (physicalPeriods n Θ₁ Θ₂ p).1 := by
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hcolumn : (fun z : ℤ => φ.spin (z, (v + transversePeriods n Θ₁ Θ₂ p).1,
      (v + transversePeriods n Θ₁ Θ₂ p).2)) =
      fun z => φ.spin (z - γ.1, v.1, v.2) := by
    funext z
    have hp := φ.periodic (z - γ.1, v.1, v.2) γ hγ
    change φ.spin (z, (v + transversePeriods n Θ₁ Θ₂ p).1,
      (v + transversePeriods n Θ₁ Θ₂ p).2) = φ.spin (z - γ.1, v.1, v.2)
    have hc : (z - γ.1, v.1, v.2) + γ =
        (z, (v + transversePeriods n Θ₁ Θ₂ p).1,
          (v + transversePeriods n Θ₁ Θ₂ p).2) := by
      simp [γ, transversePeriods, physicalPeriods, transverseProjection]
      rfl
    rw [← hc]
    exact hp
  have hs := charge_shift (fun z : ℤ => φ.spin (z, v.1, v.2))
    (φ.ends 0 (0, v.1, v.2)) γ.1
  change charge (fun z : ℤ => φ.spin
    (z, (v + transversePeriods n Θ₁ Θ₂ p).1,
      (v + transversePeriods n Θ₁ Θ₂ p).2)) =
    charge (fun z : ℤ => φ.spin (z, v.1, v.2)) + (physicalPeriods n Θ₁ Θ₂ p).1
  rw [hcolumn]
  simpa [γ] using hs

/-- The reference height descends with exactly its physical monodromy, §3.1.3 [`sec:periodic-hmsos`]. -/
def periodicReferenceHeight {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    QuotientPeriodicHeight (periodicActivityQuotient n Θ₁ Θ₂) := by
  refine ⟨φ.height, ?_⟩
  intro x p
  obtain ⟨q, hq⟩ := p.2
  have hq' : transversePeriods n Θ₁ Θ₂
      ((transversePeriodEquiv n Θ₁ Θ₂).symm p) = p.1 := by
    simpa using congrArg Subtype.val
      ((transversePeriodEquiv n Θ₁ Θ₂).apply_symm_apply p)
  have hp : (transversePeriodEquiv n Θ₁ Θ₂).symm p = q := by
    apply transversePeriods_injective n Θ₁ Θ₂
    exact hq'.trans hq.symm
  rw [periodicActivityQuotient_heightOffset, hp]
  rw [← hq]
  exact periodicSortingHeight_period n Θ₁ Θ₂ φ x q

/-- Relabel the original `x₁` sorting coordinate as the vertical Tetris coordinate. -/
def periodicSortingSpin {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) : Cube → Bool :=
  fun c => φ.spin (c.2.2, c.1, c.2.1)

theorem periodicSortingSpin_eq_quotientGraphSpin {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (c : Cube) :
    periodicSortingSpin φ c =
      quotientGraphSpin (periodicActivityQuotient n Θ₁ Θ₂)
        (periodicReferenceHeight φ) c := by
  rcases c with ⟨x, ⟨y, z⟩⟩
  change φ.spin (z, x, y) = decide (z < φ.height (x, y))
  exact φ.graph (x, y) z

/-- The relabelled reference spin is periodic under the quotient periods. -/
theorem periodicSortingSpin_periodic {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    IsQuotientPeriodicConfig (periodicActivityQuotient n Θ₁ Θ₂)
      (periodicSortingSpin φ) := by
  intro p c
  obtain ⟨q, hq⟩ := p.2
  have hq' : transversePeriods n Θ₁ Θ₂
      ((transversePeriodEquiv n Θ₁ Θ₂).symm p) = p.1 := by
    simpa using congrArg Subtype.val
      ((transversePeriodEquiv n Θ₁ Θ₂).apply_symm_apply p)
  have hp : (transversePeriodEquiv n Θ₁ Θ₂).symm p = q := by
    apply transversePeriods_injective n Θ₁ Θ₂
    exact hq'.trans hq.symm
  let γ := physicalPeriods n Θ₁ Θ₂ q
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨q, rfl⟩
  have hoff : (periodicActivityQuotient n Θ₁ Θ₂).heightOffset p = γ.1 := by
    rw [periodicActivityQuotient_heightOffset, hp]
  rcases c with ⟨x, ⟨y, z⟩⟩
  change φ.spin (z + (periodicActivityQuotient n Θ₁ Θ₂).heightOffset p,
      x + p.1.1, y + p.1.2) = φ.spin (z, x, y)
  rw [hoff]
  have hc : (z, x, y) + γ = (z + γ.1, x + p.1.1, y + p.1.2) := by
    have htrans : γ.2 = p.1 := by
      change transverseProjection (physicalPeriods n Θ₁ Θ₂ q) = p.1
      simpa [γ, transversePeriods] using hq
    apply Prod.ext
    · rfl
    · calc
        (x, y) + γ.2 = (x, y) + p.1 := congrArg (fun t : HexCoord => (x, y) + t) htrans
        _ = (x + p.1.1, y + p.1.2) := rfl
  rw [← hc]
  exact φ.periodic (z, x, y) γ hγ

/-- The actual `β` activity on a transverse support: quotient defect activity,
transported from `TransverseTorus` to the identical quotient carrier. §2.2 [`sec:enumeration`]. -/
def periodicActivity {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) : ENNReal :=
  quotientDefectActivity β (periodicActivityQuotient n Θ₁ Θ₂)
    (periodicReferenceHeight φ)
    (periodicTransverseSupport n Θ₁ Θ₂ D : Set _)

/-- The actual periodic mixed coefficient is the periodic sum evaluated
at the quotient defect activity (§4.1.1 [`sec:canonical-extension`]; §2.2 [`sec:enumeration`]). -/
def periodicActualCoefficient {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (B L R : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicLocalityCoefficient φ (periodicActivity β φ) B L R hR P

/-- The thin part of the actual periodic coefficient, with the source's
good-mass cutoff `d` (the proof of Proposition 3.12 [`prop:mixed-envelopes`]; §4.1.1 [`sec:canonical-extension`]). -/
def periodicActualThinCoefficient {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicMixedThinCoefficient φ (periodicActivity β φ) B L R d hR P

/-- The fat part of the actual periodic coefficient, with the complementary
strict good-mass cutoff (the proof of Proposition 3.12 [`prop:mixed-envelopes`]; §4.1.1 [`sec:canonical-extension`]). -/
def periodicActualFatCoefficient {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal :=
  periodicMixedFatCoefficient φ (periodicActivity β φ) B L R d hR P

theorem periodicActualCoefficient_split {n Θ₁ Θ₂ : ℕ+} (β : ℝ)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicActualCoefficient β φ B L R hR P =
      periodicActualThinCoefficient β φ B L R d hR P +
        periodicActualFatCoefficient β φ B L R d hR P := by
  exact (mixedEnvelopes_summandSplit φ (periodicActivity β φ) B L R d hR P).2

/-- The induced equivalence on finite subsets. This is the carrier map used when a
candidate defect support is moved by the intrinsic lift. -/
noncomputable def finsetImageEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β := by
  classical
  exact
    { toFun := fun s => s.image e
      invFun := fun s => s.image e.symm
      left_inv := by
        intro s
        ext x
        simp
      right_inv := by
        intro s
        ext x
        simp }

/-- The induced reindexing of finite families from an equivalence of support carriers. -/
noncomputable def finiteSupportFamilyEquiv {α β : Type*}
    (e : Finset α ≃ Finset β) : Finset (Finset α) ≃ Finset (Finset β) :=
  finsetImageEquiv e

/-- The transverse-column relabelling induced by a common diagonal lift
translation. Adding `(k,k,k)` to a lifted cube adds `(k,k)` to its transverse
coordinate, while preserving its diagonal honeycomb tile (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
def periodicLocalityColumnTranslation {n Θ₁ Θ₂ : ℕ+} (k : ℤ) :
    TransverseTorus n Θ₁ Θ₂ ≃ TransverseTorus n Θ₁ Θ₂ where
  toFun v := v + QuotientAddGroup.mk (k, k)
  invFun v := v - QuotientAddGroup.mk (k, k)
  left_inv v := by simp
  right_inv v := by simp

theorem periodicLocalityColumnTranslation_add {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (a b : TransverseTorus n Θ₁ Θ₂) :
    periodicLocalityColumnTranslation k (a + b) =
      periodicLocalityColumnTranslation k a + b := by
  dsimp [periodicLocalityColumnTranslation]
  abel

/-- The induced equivalence on finite candidate supports. -/
noncomputable def periodicLocalitySupportTranslation {n Θ₁ Θ₂ : ℕ+} (k : ℤ) :
    Finset (TransverseTorus n Θ₁ Θ₂) ≃ Finset (TransverseTorus n Θ₁ Θ₂) :=
  finsetImageEquiv (periodicLocalityColumnTranslation k)

/-- Translating a candidate support translates its full radius-two neighborhood,
including when the neighborhood wraps around the transverse torus. -/
theorem periodicFootprintNeighborhood_translate {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicFootprintNeighborhood n Θ₁ Θ₂
        (periodicLocalitySupportTranslation k D) =
      (periodicFootprintNeighborhood n Θ₁ Θ₂ D).image
        (periodicLocalityColumnTranslation k) := by
  classical
  let e := periodicLocalityColumnTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
  have he_add (v : TransverseTorus n Θ₁ Θ₂) (t : HexCoord) :
      e (v + QuotientAddGroup.mk t) = e v + QuotientAddGroup.mk t := by
    dsimp [e, periodicLocalityColumnTranslation]
    abel
  ext x
  change x ∈ (D.image e).biUnion
      (fun v => footprintOffsets.image fun t => v + QuotientAddGroup.mk t) ↔
    x ∈ (D.biUnion
      (fun v => footprintOffsets.image fun t => v + QuotientAddGroup.mk t)).image e
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨v, ⟨u, hu, huv⟩, t, ht, hx⟩
    refine ⟨u + QuotientAddGroup.mk t, ?_, ?_⟩
    · exact ⟨u, hu, t, ht, rfl⟩
    · calc
        e (u + QuotientAddGroup.mk t) = e u + QuotientAddGroup.mk t := he_add _ _
        _ = x := by rw [huv]; exact hx
  · rintro ⟨w, ⟨u, hu, t, ht, huw⟩, hwx⟩
    refine ⟨e u, ?_, ?_⟩
    · exact ⟨u, hu, rfl⟩
    · refine ⟨t, ht, ?_⟩
      calc
        e u + QuotientAddGroup.mk t = e (u + QuotientAddGroup.mk t) := (he_add _ _).symm
        _ = e w := congrArg e huw
        _ = x := hwx

/-- A common diagonal translation of matched lifted faces transports the
footprint selector together with its transverse support (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicFootprintFaces_translate {n Θ₁ Θ₂ : ℕ+} (k : ℤ)
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (q : SurfacePlaquette φ.spin) (r : SurfacePlaquette ψ.spin)
    (hcube : r.val.1 = q.val.1 + (k, k, k))
    (horient : r.val.2 = q.val.2) :
    q ∈ periodicFootprintFaces φ D ↔
      r ∈ periodicFootprintFaces ψ (periodicLocalitySupportTranslation k D) := by
  classical
  let e := periodicLocalityColumnTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
  let Sφ := periodicFootprintNeighborhood n Θ₁ Θ₂ D
  let Sψ := periodicFootprintNeighborhood n Θ₁ Θ₂
    (periodicLocalitySupportTranslation k D)
  have hcoord : transverseProjection r.val.1 = transverseProjection q.val.1 + (k, k) := by
    have h := congrArg (fun c : ℤ × ℤ × ℤ => c.2) hcube
    change transverseProjection r.val.1 = transverseProjection q.val.1 + (k, k)
    exact h
  have hbase : e (QuotientAddGroup.mk (transverseProjection q.val.1)) =
      QuotientAddGroup.mk (transverseProjection r.val.1) := by
    calc
      e (QuotientAddGroup.mk (transverseProjection q.val.1)) =
          QuotientAddGroup.mk (transverseProjection q.val.1) +
            QuotientAddGroup.mk (k, k) := rfl
      _ = QuotientAddGroup.mk
          (transverseProjection q.val.1 + (k, k)) := by simp
      _ = QuotientAddGroup.mk (transverseProjection r.val.1) := by rw [hcoord]
  have hsite (x : HexCoord) :
      e (QuotientAddGroup.mk (transverseProjection q.val.1 + x)) =
        QuotientAddGroup.mk (transverseProjection r.val.1 + x) := by
    calc
      e (QuotientAddGroup.mk (transverseProjection q.val.1 + x)) =
          e (QuotientAddGroup.mk (transverseProjection q.val.1) +
            QuotientAddGroup.mk x) := by simp
      _ = e (QuotientAddGroup.mk (transverseProjection q.val.1)) +
            QuotientAddGroup.mk x := periodicLocalityColumnTranslation_add k _ _
      _ = QuotientAddGroup.mk (transverseProjection r.val.1) +
            QuotientAddGroup.mk x := by rw [hbase]
      _ = QuotientAddGroup.mk (transverseProjection r.val.1 + x) := by simp
  have hmem (v : TransverseTorus n Θ₁ Θ₂) :
      v ∈ Sφ ↔ e v ∈ Sψ := by
    dsimp [Sφ, Sψ]
    rw [periodicFootprintNeighborhood_translate]
    constructor
    · intro hv
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    · intro hv
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hv
      have hwv : w = v := e.injective hwe
      simpa [hwv] using hw
  have hbaseMem :
      (QuotientAddGroup.mk (transverseProjection q.val.1) : TransverseTorus n Θ₁ Θ₂) ∈ Sφ ↔
        QuotientAddGroup.mk (transverseProjection r.val.1) ∈ Sψ := by
    rw [← hbase]
    exact hmem _
  have hneighborMem (d : Fin 2) :
      (QuotientAddGroup.mk (sortingNeighbor (transverseProjection q.val.1) d) :
        TransverseTorus n Θ₁ Θ₂) ∈ Sφ ↔
        QuotientAddGroup.mk (sortingNeighbor (transverseProjection r.val.1) d) ∈ Sψ := by
    have h := hsite (if d = 0 then (1, 0) else (0, 1))
    have h' : e (QuotientAddGroup.mk (sortingNeighbor (transverseProjection q.val.1) d)) =
        QuotientAddGroup.mk (sortingNeighbor (transverseProjection r.val.1) d) := by
      simpa [sortingNeighbor] using h
    rw [← h']
    exact hmem _
  simp only [periodicFootprintFaces, Set.mem_setOf_eq]
  dsimp [Sφ, Sψ] at hbaseMem hneighborMem ⊢
  simp only [horient, hbaseMem, hneighborMem]

/-- Reindexing the periodic coefficient sums, including its thin and fat restrictions.
This is the sum-level part of the family correspondence in
the proof of Lemma 4.10 [`lem:periodic-locality`]. The geometric work is to construct
`e` and prove the three predicate invariances and the product-weight identity from the
intrinsic lift. -/
theorem periodicMixedCoefficients_eq_of_reindex {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (zφ zψ : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (e : Finset (TransverseTorus n Θ₁ Θ₂) ≃ Finset (TransverseTorus n Θ₁ Θ₂))
    (hfull : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      IsPeriodicMixedSummand φ B L R hR P F ↔
        IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F))
    (hthin : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      (IsPeriodicMixedSummand φ B L R hR P F ∧
        d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B) ↔
      (IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F) ∧
        d * P.card ≤ periodicMixedGoodMass ψ
          (fun D : finiteSupportFamilyEquiv e F => D.val) B))
    (hfat : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      (IsPeriodicMixedSummand φ B L R hR P F ∧
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card) ↔
      (IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F) ∧
        periodicMixedGoodMass ψ
          (fun D : finiteSupportFamilyEquiv e F => D.val) B < d * P.card))
    (hweight : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      (∏ D ∈ F, zφ D) =
        ∏ D ∈ finiteSupportFamilyEquiv e F, zψ D) :
    periodicMixedCoefficient φ zφ B L R hR P =
        periodicMixedCoefficient ψ zψ B L R hR P ∧
      periodicMixedThinCoefficient φ zφ B L R d hR P =
        periodicMixedThinCoefficient ψ zψ B L R d hR P ∧
      periodicMixedFatCoefficient φ zφ B L R d hR P =
        periodicMixedFatCoefficient ψ zψ B L R d hR P := by
  classical
  let E := finiteSupportFamilyEquiv e
  have hsum (pφ : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop)
      (pψ : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop)
      [DecidablePred pφ] [DecidablePred pψ]
      (hp : ∀ F, pφ F ↔ pψ (E F)) :
      (∑' F, if pφ F then ∏ D ∈ F, zφ D else 0) =
        (∑' F, if pψ F then ∏ D ∈ F, zψ D else 0) := by
    calc
      (∑' F, if pφ F then ∏ D ∈ F, zφ D else 0) =
          ∑' F, if pψ (E F) then ∏ D ∈ E F, zψ D else 0 := by
        apply tsum_congr
        intro F
        by_cases hF : pφ F
        · have hEF : pψ (E F) := (hp F).mp hF
          calc
            (if pφ F then ∏ D ∈ F, zφ D else 0) = ∏ D ∈ F, zφ D := if_pos hF
            _ = ∏ D ∈ E F, zψ D := by simpa [E] using hweight F
            _ = (if pψ (E F) then ∏ D ∈ E F, zψ D else 0) := (if_pos hEF).symm
        · have hEF : ¬ pψ (E F) := fun h => hF ((hp F).mpr h)
          simp [hF, hEF]
      _ = ∑' G, if pψ G then ∏ D ∈ G, zψ D else 0 := by
        exact E.tsum_eq (fun G => if pψ G then ∏ D ∈ G, zψ D else 0)
  let thinφ : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop := fun F =>
    IsPeriodicMixedSummand φ B L R hR P F ∧
      d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B
  let thinψ : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop := fun F =>
    IsPeriodicMixedSummand ψ B L R hR P F ∧
      d * P.card ≤ periodicMixedGoodMass ψ (fun D : F => D.val) B
  let fatφ : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop := fun F =>
    IsPeriodicMixedSummand φ B L R hR P F ∧
      periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card
  let fatψ : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop := fun F =>
    IsPeriodicMixedSummand ψ B L R hR P F ∧
      periodicMixedGoodMass ψ (fun D : F => D.val) B < d * P.card
  letI : DecidablePred thinφ := fun F => by
    dsimp [thinφ]
    infer_instance
  letI : DecidablePred thinψ := fun F => by
    dsimp [thinψ]
    infer_instance
  letI : DecidablePred fatφ := fun F => by
    dsimp [fatφ]
    infer_instance
  letI : DecidablePred fatψ := fun F => by
    dsimp [fatψ]
    infer_instance
  have hthin' : ∀ F, thinφ F ↔ thinψ (E F) := by
    intro F
    simpa [thinφ, thinψ, E] using hthin F
  have hfat' : ∀ F, fatφ F ↔ fatψ (E F) := by
    intro F
    simpa [fatφ, fatψ, E] using hfat F
  have hsourceThin : periodicMixedThinCoefficient φ zφ B L R d hR P =
      (∑' F, if thinφ F then ∏ D ∈ F, zφ D else 0) := by
    unfold periodicMixedThinCoefficient
    apply tsum_congr
    intro F
    by_cases hF : thinφ F <;> simp [thinφ, hF]
  have htargetThin : periodicMixedThinCoefficient ψ zψ B L R d hR P =
      (∑' F, if thinψ F then ∏ D ∈ F, zψ D else 0) := by
    unfold periodicMixedThinCoefficient
    apply tsum_congr
    intro F
    by_cases hF : thinψ F <;> simp [thinψ, hF]
  have hsourceFat : periodicMixedFatCoefficient φ zφ B L R d hR P =
      (∑' F, if fatφ F then ∏ D ∈ F, zφ D else 0) := by
    unfold periodicMixedFatCoefficient
    apply tsum_congr
    intro F
    by_cases hF : fatφ F <;> simp [fatφ, hF]
  have htargetFat : periodicMixedFatCoefficient ψ zψ B L R d hR P =
      (∑' F, if fatψ F then ∏ D ∈ F, zψ D else 0) := by
    unfold periodicMixedFatCoefficient
    apply tsum_congr
    intro F
    by_cases hF : fatψ F <;> simp [fatψ, hF]
  refine ⟨?_, ?_, ?_⟩
  · simpa [periodicMixedCoefficient] using hsum _ _ hfull
  · calc
      periodicMixedThinCoefficient φ zφ B L R d hR P =
          (∑' F, if thinφ F then ∏ D ∈ F, zφ D else 0) := hsourceThin
      _ = ∑' F, if thinψ F then ∏ D ∈ F, zψ D else 0 := hsum thinφ thinψ hthin'
      _ = periodicMixedThinCoefficient ψ zψ B L R d hR P := htargetThin.symm
  · calc
      periodicMixedFatCoefficient φ zφ B L R d hR P =
          (∑' F, if fatφ F then ∏ D ∈ F, zφ D else 0) := hsourceFat
      _ = ∑' F, if fatψ F then ∏ D ∈ F, zψ D else 0 := hsum fatφ fatψ hfat'
      _ = periodicMixedFatCoefficient ψ zψ B L R d hR P := htargetFat.symm

end
end TiltedIsing.Impl.RG

/-!
## Conditional sum-reindexing statement

This helper is not the `lem:periodic-locality` node. Its hypotheses are the candidate-family
transport facts that the node proof must derive from the intrinsic lift (and, for the planar
clause, the embedded small lift).

Verbatim Lean statement:

```lean
theorem periodicMixedCoefficients_eq_of_reindex {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (zφ zψ : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (e : Finset (TransverseTorus n Θ₁ Θ₂) ≃ Finset (TransverseTorus n Θ₁ Θ₂))
    (hfull : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      IsPeriodicMixedSummand φ B L R hR P F ↔
        IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F))
    (hthin : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      (IsPeriodicMixedSummand φ B L R hR P F ∧
        d * P.card ≤ periodicMixedGoodMass φ (fun D : F => D.val) B) ↔
      (IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F) ∧
        d * P.card ≤ periodicMixedGoodMass ψ
          (fun D : finiteSupportFamilyEquiv e F => D.val) B))
    (hfat : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      (IsPeriodicMixedSummand φ B L R hR P F ∧
        periodicMixedGoodMass φ (fun D : F => D.val) B < d * P.card) ↔
      (IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F) ∧
        periodicMixedGoodMass ψ
          (fun D : finiteSupportFamilyEquiv e F => D.val) B < d * P.card))
    (hweight : ∀ F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)),
      (∏ D ∈ F, zφ D) =
        ∏ D ∈ finiteSupportFamilyEquiv e F, zψ D) :
    periodicMixedCoefficient φ zφ B L R hR P =
        periodicMixedCoefficient ψ zψ B L R hR P ∧
      periodicMixedThinCoefficient φ zφ B L R d hR P =
        periodicMixedThinCoefficient ψ zψ B L R d hR P ∧
      periodicMixedFatCoefficient φ zφ B L R d hR P =
        periodicMixedFatCoefficient ψ zψ B L R d hR P
```
-/

