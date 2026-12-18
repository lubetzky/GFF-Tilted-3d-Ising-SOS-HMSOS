-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylQuotient
public import TiltedIsing.Impl.Tetris.QuotientEnergyIdentity

/-! # Energy of a `P`-periodic configuration as a quotient bond count

For `P` without vertical period and with finite-index horizontal projection, the number
`cylEnergy P σ` of `range P`-orbits of disagreeing bonds of a `P`-periodic configuration with
vertical ends equals the dot-and-arrow bond energy `quotientIsingEnergy` of the generic transverse
quotient `cylQuotient P` (Lemma 2.15 [`lem:quotient-one-step`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube}
  (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)

/-- The representative cube of a transverse class at level `z`. -/
def cylRepCube (v : TransverseQuotientSites (cylQuotient P hinj hfin)) (z : ℤ) : Cube :=
  ((quotientSiteRepresentative (cylQuotient P hinj hfin) v).1,
    (quotientSiteRepresentative (cylQuotient P hinj hfin) v).2, z)

/-- Disagreeing bonds based at representative cubes. -/
def cylParamBonds (σ : Cube → Bool) :
    Set (TransverseQuotientSites (cylQuotient P hinj hfin) × Fin 3 × ℤ) :=
  {a | σ (cylRepCube hinj hfin a.1 a.2.2) ≠
    σ (cylRepCube hinj hfin a.1 a.2.2 + TiltedIsing.unitVec a.2.1)}

/-- The orbit of a representative bond. -/
def cylParamMap (a : TransverseQuotientSites (cylQuotient P hinj hfin) × Fin 3 × ℤ) :
    (Cube ⧸ P.range) × Fin 3 :=
  (QuotientAddGroup.mk (cylRepCube hinj hfin a.1 a.2.2), a.2.1)

theorem cylParamMap_injective : Function.Injective (cylParamMap hinj hfin) := by
  rintro ⟨v, j, z⟩ ⟨v', j', z'⟩ h
  have hj : j = j' := congrArg Prod.snd h
  have hmk : (QuotientAddGroup.mk (cylRepCube hinj hfin v z) : Cube ⧸ P.range) =
      QuotientAddGroup.mk (cylRepCube hinj hfin v' z') := congrArg Prod.fst h
  obtain ⟨t, ht⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hmk)
  have hproj : axisProjection 2 (P t) =
      quotientSiteRepresentative (cylQuotient P hinj hfin) v -
        quotientSiteRepresentative (cylQuotient P hinj hfin) v' := by
    rw [ht]
    simp [cylRepCube, axisProjection, axisPlanePoint]
    rfl
  have hmem : (quotientSiteRepresentative (cylQuotient P hinj hfin) v -
        quotientSiteRepresentative (cylQuotient P hinj hfin) v') ∈
      (cylQuotient P hinj hfin).periods := by
    rw [← hproj]
    exact ⟨t, rfl⟩
  have hvv : v = v' := by
    have h1 := quotientSiteRepresentative_spec (cylQuotient P hinj hfin) v
    have h2 := quotientSiteRepresentative_spec (cylQuotient P hinj hfin) v'
    rw [← h1, ← h2]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr hmem
  subst hvv
  subst hj
  have h0 : axisProjection 2 (P t) = 0 := by rw [hproj]; simp
  have hP := hinj t h0
  have h3 : (cylRepCube hinj hfin v z - cylRepCube hinj hfin v z').2.2 = 0 := by
    rw [← ht, hP]; rfl
  have : z - z' = 0 := by simpa [cylRepCube] using h3
  have hz : z = z' := by omega
  rw [hz]

/-- Every bond orbit has a representative based at a representative column. -/
theorem cylBondOrbits_eq {σ : Cube → Bool} (hper : CylPeriodic P σ) :
    (fun b : Bond => ((QuotientAddGroup.mk b.1 : Cube ⧸ P.range), b.2)) ''
      {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)} =
    cylParamMap hinj hfin '' cylParamBonds hinj hfin σ := by
  ext ⟨m, j⟩
  constructor
  · rintro ⟨⟨c, j'⟩, hb, hbm⟩
    have hmj : QuotientAddGroup.mk c = m ∧ j' = j := by simpa using hbm
    obtain ⟨hmk, rfl⟩ := hmj
    -- translate `c` to a representative column
    set x : Square := axisPlanePoint 2 c with hx
    obtain ⟨p, hp⟩ := quotientRepresentative_period (cylQuotient P hinj hfin) x
    set v : TransverseQuotientSites (cylQuotient P hinj hfin) := QuotientAddGroup.mk x with hv
    have hpP := Classical.choose_spec p.2
    set t := Classical.choose p.2 with ht
    have hproj : axisProjection 2 (P t) = p.1 := hpP
    have h1 : (P t).1 = p.1.1 := congrArg Prod.fst hproj
    have h2 : (P t).2.1 = p.1.2 := congrArg Prod.snd hproj
    have hx1 : c.1 = (quotientSiteRepresentative (cylQuotient P hinj hfin) v).1 + p.1.1 :=
      congrArg Prod.fst hp
    have hx2 : c.2.1 = (quotientSiteRepresentative (cylQuotient P hinj hfin) v).2 + p.1.2 :=
      congrArg Prod.snd hp
    set c' : Cube := c - P t with hc'
    have hc'rep : c' = cylRepCube hinj hfin v c'.2.2 := by
      ext
      · simp [hc', cylRepCube, h1, hx1]
      · simp [hc', cylRepCube, h2, hx2]
      · rfl
    have hσ1 : σ c' = σ c := by
      have := hper t c'
      rw [hc', sub_add_cancel] at this
      exact this.symm
    have hσ2 : σ (c' + TiltedIsing.unitVec j') = σ (c + TiltedIsing.unitVec j') := by
      have := hper t (c' + TiltedIsing.unitVec j')
      rw [show c' + TiltedIsing.unitVec j' + P t = c + TiltedIsing.unitVec j' by
        rw [hc']; abel] at this
      exact this.symm
    refine ⟨(v, j', c'.2.2), ?_, ?_⟩
    · show σ (cylRepCube hinj hfin v c'.2.2) ≠
        σ (cylRepCube hinj hfin v c'.2.2 + TiltedIsing.unitVec j')
      rw [← hc'rep, hσ1, hσ2]
      exact hb
    · show (QuotientAddGroup.mk (cylRepCube hinj hfin v c'.2.2), j') = (m, j')
      rw [← hc'rep, ← hmk]
      refine Prod.ext ?_ rfl
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact ⟨-t, by rw [hc']; simp⟩
  · rintro ⟨⟨v, j', z⟩, hb, hbm⟩
    exact ⟨(cylRepCube hinj hfin v z, j'), hb, hbm⟩

theorem cylEnergy_eq_ncard_param {σ : Cube → Bool} (hper : CylPeriodic P σ) :
    cylEnergy P σ = (cylParamBonds hinj hfin σ).ncard := by
  unfold cylEnergy
  rw [cylBondOrbits_eq hinj hfin hper,
    Set.ncard_image_of_injective _ (cylParamMap_injective hinj hfin)]

/-- The levels of disagreement of the representative bond of class `v` in direction `j`. -/
def cylParamLevels (σ : Cube → Bool) (v : TransverseQuotientSites (cylQuotient P hinj hfin))
    (j : Fin 3) : Set ℤ :=
  {z | (v, j, z) ∈ cylParamBonds hinj hfin σ}

theorem cylParamLevels_two (σ : Cube → Bool)
    (v : TransverseQuotientSites (cylQuotient P hinj hfin)) :
    cylParamLevels hinj hfin σ v 2 =
      dotLevels σ (quotientSiteRepresentative (cylQuotient P hinj hfin) v) := by
  ext z
  simp [cylParamLevels, cylParamBonds, cylRepCube, dotLevels, column, fiber, setCubeCoord,
    TiltedIsing.unitVec]

theorem cylParamLevels_horizontal (σ : Cube → Bool)
    (v : TransverseQuotientSites (cylQuotient P hinj hfin)) (k : Fin 2) :
    cylParamLevels hinj hfin σ v (Fin.castSucc k) =
      arrowLevels σ (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).1
          (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).2 ∪
        arrowLevels σ (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).2
          (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).1 := by
  ext z
  fin_cases k <;>
    simp [cylParamLevels, cylParamBonds, cylRepCube, arrowLevels, column, fiber, setCubeCoord,
      quotientEdgeLift, quotientDirectionVector, TiltedIsing.unitVec] <;>
    cases hσ1 : σ ((quotientSiteRepresentative (cylQuotient P hinj hfin) v).1,
        (quotientSiteRepresentative (cylQuotient P hinj hfin) v).2, z) <;> simp

theorem cylParamLevels_finite {σ : Cube → Bool} (hends : HasVerticalEnds σ)
    (v : TransverseQuotientSites (cylQuotient P hinj hfin)) (j : Fin 3) :
    (cylParamLevels hinj hfin σ v j).Finite := by
  fin_cases j
  · have := cylParamLevels_horizontal hinj hfin σ v 0
    change cylParamLevels hinj hfin σ v (Fin.castSucc 0) = _ at this
    show (cylParamLevels hinj hfin σ v (Fin.castSucc 0)).Finite
    rw [this]
    exact (arrows_finite hends).union (arrows_finite hends)
  · have := cylParamLevels_horizontal hinj hfin σ v 1
    show (cylParamLevels hinj hfin σ v (Fin.castSucc 1)).Finite
    rw [this]
    exact (arrows_finite hends).union (arrows_finite hends)
  · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, cylParamLevels_two]
    exact dotLevels_finite (hends _)

/-- The number of orbits of disagreeing bonds of a `P`-periodic configuration with vertical ends
is the dot-and-arrow energy of the transverse quotient. -/
theorem cylEnergy_eq_quotientIsingEnergy {σ : Cube → Bool} (hper : CylPeriodic P σ)
    (hends : HasVerticalEnds σ) :
    cylEnergy P σ = quotientIsingEnergy (cylQuotient P hinj hfin) σ := by
  haveI : Finite (TransverseQuotientSites (cylQuotient P hinj hfin)) :=
    transverseQuotientSites_finite _
  letI : Fintype (TransverseQuotientSites (cylQuotient P hinj hfin)) := Fintype.ofFinite _
  rw [cylEnergy_eq_ncard_param hinj hfin hper]
  have hcard : (cylParamBonds hinj hfin σ).ncard =
      ∑ a : TransverseQuotientSites (cylQuotient P hinj hfin) × Fin 3,
        (cylParamLevels hinj hfin σ a.1 a.2).ncard := by
    rw [← Nat.card_coe_set_eq]
    let e : ↥(cylParamBonds hinj hfin σ) ≃
        Σ a : TransverseQuotientSites (cylQuotient P hinj hfin) × Fin 3,
          ↥(cylParamLevels hinj hfin σ a.1 a.2) :=
      { toFun := fun x => ⟨(x.1.1, x.1.2.1), ⟨x.1.2.2, x.2⟩⟩
        invFun := fun y => ⟨(y.1.1, y.1.2, y.2.1), y.2.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    rw [Nat.card_congr e]
    haveI : ∀ a : TransverseQuotientSites (cylQuotient P hinj hfin) × Fin 3,
        Finite ↥(cylParamLevels hinj hfin σ a.1 a.2) :=
      fun a => (cylParamLevels_finite hinj hfin hends a.1 a.2).to_subtype
    rw [Nat.card_sigma]
    simp [Nat.card_coe_set_eq]
  rw [hcard]
  unfold quotientIsingEnergy
  have hhor : ∀ (v : TransverseQuotientSites (cylQuotient P hinj hfin)) (k : Fin 2),
      (cylParamLevels hinj hfin σ v (Fin.castSucc k)).ncard =
        arrows σ (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).1
          (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).2 +
        arrows σ (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).2
          (quotientEdgeLift (cylQuotient P hinj hfin) (v, k)).1 := by
    intro v k
    rw [cylParamLevels_horizontal]
    refine Set.ncard_union_eq ?_ (arrows_finite hends) (arrows_finite hends)
    rw [Set.disjoint_left]
    intro z h1 h2
    have := h1.1
    have := h2.1
    simp_all [arrowLevels]
  have hvert : ∀ v : TransverseQuotientSites (cylQuotient P hinj hfin),
      (cylParamLevels hinj hfin σ v 2).ncard =
        dots σ (quotientSiteRepresentative (cylQuotient P hinj hfin) v) := by
    intro v
    rw [cylParamLevels_two]
    rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun e : QuotientEdgeOrbit
    (cylQuotient P hinj hfin) => _)]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h0 := hhor v 0
  have h1 := hhor v 1
  have h2 := hvert v
  simp only [Fin.castSucc_zero] at h0
  rw [show (Fin.castSucc (1 : Fin 2) : Fin 3) = 1 from rfl] at h1
  rw [h0, h1, h2]
  ring

end
end TiltedIsing.Impl.Interface
end
