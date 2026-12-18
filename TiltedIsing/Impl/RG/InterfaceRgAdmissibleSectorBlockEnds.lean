-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorStages
import TiltedIsing.Impl.Interface.InterfacePerturbedCylEnergy
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Vertical ends of copied auxiliary stages -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem finite_column_differences {σ τ : Cube → Bool}
    (hσ : HasVerticalEnds σ) (hτ : HasVerticalEnds τ) (x : Square) :
    {z : ℤ | σ (x.1, x.2, z) ≠ τ (x.1, x.2, z)}.Finite := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hσ x
  obtain ⟨⟨l', hl'⟩, ⟨r', hr'⟩⟩ := hτ x
  refine (Set.finite_Icc (min l l') (max r r')).subset ?_
  intro z hz
  change σ (x.1, x.2, z) ≠ τ (x.1, x.2, z) at hz
  constructor
  · by_contra! h
    exact hz ((hl z (lt_of_lt_of_le h (min_le_left _ _))).trans
      (hl' z (lt_of_lt_of_le h (min_le_right _ _))).symm)
  · by_contra! h
    exact hz ((hr z (le_of_lt (lt_of_le_of_lt (le_max_left _ _) h))).trans
      (hr' z (le_of_lt (lt_of_le_of_lt (le_max_right _ _) h))).symm)

private theorem finite_changedCubeOrbits {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (hno : CylNoVerticalPeriod G) (hfin : CylFiniteIndex G)
    {σ τ : Cube → Bool} (hσ : CylSurface G σ) (hτ : CylSurface G τ) :
    ((QuotientAddGroup.mk : Cube → Cube ⧸ G.range) '' {c | σ c ≠ τ c}).Finite := by
  let Q := cylQuotient G hno hfin
  let rep := quotientSiteRepresentative Q
  haveI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite _
  let V (v : TransverseQuotientSites Q) :=
    (fun z => (QuotientAddGroup.mk ((rep v).1, (rep v).2, z) : Cube ⧸ G.range)) ''
      {z : ℤ | σ ((rep v).1, (rep v).2, z) ≠ τ ((rep v).1, (rep v).2, z)}
  have hV : (⋃ v, V v).Finite := Set.finite_iUnion
    (fun v => (finite_column_differences hσ.2 hτ.2 (rep v)).image _)
  refine hV.subset ?_
  rintro _ ⟨c, hc, rfl⟩
  let x := axisPlanePoint 2 c
  let v : TransverseQuotientSites Q := QuotientAddGroup.mk x
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  obtain ⟨d, hd⟩ := p.property
  have h₁ : c.1 = (rep v).1 + (G d).1 := by
    have e := congrArg Prod.fst hp
    simpa [x, v, rep, ← hd, axisProjection, axisPlanePoint] using e
  have h₂ : c.2.1 = (rep v).2 + (G d).2.1 := by
    have e := congrArg Prod.snd hp
    simpa [x, v, rep, ← hd, axisProjection, axisPlanePoint] using e
  let c₀ := ((rep v).1, (rep v).2, (c - G d).2.2)
  have hc₀ : c₀ + G d = c := by ext <;> simp [c₀, h₁, h₂]
  refine Set.mem_iUnion.mpr ⟨v, (c - G d).2.2, ?_, ?_⟩
  · change σ c₀ ≠ τ c₀
    change σ c ≠ τ c at hc
    rwa [← hc₀, hσ.1, hτ.1] at hc
  · change (QuotientAddGroup.mk c₀ : Cube ⧸ G.range) = QuotientAddGroup.mk c
    exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-d, by rw [map_neg, ← hc₀]; abel⟩

private theorem verticalEnds_of_finite_changedCubeOrbits {L : Type} [AddCommGroup L]
    {G : L →+ Cube} (hno : CylNoVerticalPeriod G) {σ τ : Cube → Bool}
    (hσ : HasVerticalEnds σ)
    (hfinite : ((QuotientAddGroup.mk : Cube → Cube ⧸ G.range) '' {c | τ c ≠ σ c}).Finite) :
    HasVerticalEnds τ := by
  intro x
  let f (z : ℤ) := (QuotientAddGroup.mk (x.1, x.2, z) : Cube ⧸ G.range)
  have hf : Function.Injective f := by
    intro z w h
    obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    have h0 : axisProjection 2 (G d) = 0 := by rw [hd]; simp [axisProjection, axisPlanePoint]
    have he := congrArg (fun c : Cube => c.2.2) (hd.symm.trans (hno d h0))
    exact sub_eq_zero.mp (by simpa using he)
  have hz : {z : ℤ | τ (x.1, x.2, z) ≠ σ (x.1, x.2, z)}.Finite :=
    (hfinite.preimage hf.injOn).subset (fun z hz => ⟨(x.1, x.2, z), hz, rfl⟩)
  obtain ⟨l, hl⟩ := hz.bddBelow
  obtain ⟨r, hr⟩ := hz.bddAbove
  obtain ⟨⟨l', hl'⟩, ⟨r', hr'⟩⟩ := hσ x
  refine ⟨⟨min l l', ?_⟩, ⟨max (r + 1) r', ?_⟩⟩
  · intro z h
    have he : τ (x.1, x.2, z) = σ (x.1, x.2, z) := by
      by_contra! hn
      exact (not_le.mpr (h.trans_le (min_le_left _ _))) (hl hn)
    exact he.trans (hl' z (h.trans_le (min_le_right _ _)))
  · intro z h
    have he : τ (x.1, x.2, z) = σ (x.1, x.2, z) := by
      by_contra! hn
      have h₀ := (le_max_left (r + 1) r').trans h
      have h₁ : z ≤ r := hr hn
      omega
    exact he.trans (hr' z ((le_max_right _ _).trans h))

/-- A vertically active cylinder stage with vertical ends also has ends
along every active sorting direction of its reference matching. The
difference from the reference contains only finitely many cube orbits,
and each such orbit meets a fixed active fiber at most once. -/
theorem auxiliarySector_hasFiberEnds_of_cylSurface (N : InterfaceMatchingSector)
    (h₃ : AuxiliarySectorVerticalActive N) {τ : Cube → Bool}
    (hτ : CylSurface (auxiliaryPeriodMap N) τ) (i : Fin 3)
    (hi : lozengeCount N.n N.Θ₁ N.Θ₂ N.matching i ≠ 0) :
    HasFiberEnds i τ := by
  let G := auxiliaryPeriodMap N
  let φ := auxiliaryReference N
  let e := cylRotQuotientEquiv G i
  have hf : ((QuotientAddGroup.mk : Cube → Cube ⧸ G.range) '' {c | τ c ≠ φ c}).Finite :=
    finite_changedCubeOrbits (cylNoVerticalPeriod_auxiliary N h₃) (cylFiniteIndex_auxiliary N h₃)
      hτ ⟨auxiliaryReference_periodic N, auxiliaryReference_hasVerticalEnds N h₃⟩
  have hr :
      ((QuotientAddGroup.mk : Cube → Cube ⧸ (cylRot i G).range) ''
        {c | axisRotatedConfig i τ c ≠ axisRotatedConfig i φ c}).Finite := by
    apply (hf.image e).subset
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨QuotientAddGroup.mk (axisUnrotateCube i c), ⟨axisUnrotateCube i c, hc, rfl⟩, ?_⟩
    rw [cylRotQuotientEquiv_mk, axisRotateCube_axisUnrotateCube]
  have he := verticalEnds_of_finite_changedCubeOrbits
    (cylRotNoVerticalPeriod_auxiliary N i (Nat.pos_of_ne_zero hi))
    (hasVerticalEnds_rot (auxiliaryReference_hasFiberEnds N i hi)) hr
  intro c
  have h : HasEnds (column (axisRotatedConfig i τ) (axisPlanePoint i c)) :=
    he (axisPlanePoint i c)
  rw [axisRotatedConfig_column, ← fiber_eq_sortingFiberBase] at h
  exact h

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- On an active auxiliary cylinder, periodizing the actual changed-cube
support preserves the vertical ends. The proof counts finitely many
source orbits and uses the common stabilizer to identify their images. -/
theorem auxiliaryNormalizedBlock_stage_verticalEnds_of_copySupport
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (hNno : CylNoVerticalPeriod (matchingPeriodHom N))
    (hNends : HasVerticalEnds (matchingSurface N))
    (σ τ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (A D : Cube)
    (hchanges : AuxiliaryStageCopySupport N (P.liftComponent root) A D (auxiliaryReference S₀) σ τ) :
    HasVerticalEnds τ := by
  have hσends : CylSurface (auxiliaryPeriodMap S₀) σ := by
    rcases hσ with rfl | rfl | rfl
    · exact B.val.history.lower.intermediatePeriodic
    · exact B.val.history.lower.finalPeriodic
    · exact ⟨B.val.history.interfaceAdmissible.1, B.val.history.interfaceAdmissible.2.1⟩
  apply verticalEnds_of_finite_changedCubeOrbits hNno hNends
  let G := auxiliaryPeriodMap S₀
  let G' := matchingPeriodHom N
  let S : Set Cube := {c | IsWCube (P.liftComponent root) c ∧
    σ (c - A) ≠ auxiliaryReference S₀ (c - A)}
  let f (c : Cube) := (QuotientAddGroup.mk (c - A) : Cube ⧸ G.range)
  let g (c : Cube) := (QuotientAddGroup.mk (c - D) : Cube ⧸ G'.range)
  have hf : (f '' S).Finite := (finite_changedCubeOrbits (cylNoVerticalPeriod_auxiliary S₀ h₃M)
    (cylFiniteIndex_auxiliary S₀ h₃M) hσends
    ⟨auxiliaryReference_periodic S₀, auxiliaryReference_hasVerticalEnds S₀ h₃M⟩).subset
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x - A, hx.2, rfl⟩)
  have he {x y : Cube} (hx : x ∈ S) (hy : y ∈ S) (hxy : f x = f y) : g x = g y := by
    obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
    have hxy' : y + G d = x := by change G d = x - A - (y - A) at hd; rw [hd]; abel
    have hs := auxiliaryBlockLift_period_eq N (S₀).planeMatching P hP hN hM root
      d hy.1 (hxy'.symm ▸ (show MeetsW (P.liftComponent root) x from ⟨0, hx.1 0⟩))
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    refine ⟨d, ?_⟩
    change G' d = x - D - (y - D)
    rw [hs, ← hxy']
    abel
  have : Finite ↥(f '' S) := hf
  let r (q : ↥(f '' S)) := q.property.choose
  have hg : (g '' S).Finite := (Set.finite_range (fun q => g (r q))).subset (by
    rintro _ ⟨x, hx, rfl⟩
    let q : ↥(f '' S) := ⟨f x, x, hx, rfl⟩
    exact ⟨q, he q.property.choose_spec.1 hx q.property.choose_spec.2⟩)
  refine hg.subset ?_
  rintro _ ⟨c, hc, rfl⟩
  have hc' : τ (c + D - D) ≠ matchingSurface N (c + D - D) := by rwa [add_sub_cancel_right]
  obtain ⟨d, hd, hdiff⟩ := (hchanges (c + D)).mp hc'
  let x := c + D - G' d
  refine ⟨x, ⟨hd, hdiff⟩, QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-d, ?_⟩⟩
  change G' (-d) = x - D - c
  rw [map_neg]
  dsimp [x]
  abel

/-- A copied stage of an actual auxiliary block has vertical ends on the
containing matching's active cylinder. Only finitely many changed cube
orbits are copied, including in a winding window (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_stageCopy_verticalEnds
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector)
    (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive N)
    (σ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    ∃ τ : Cube → Bool, CylSurface (matchingPeriodHom N') τ ∧
      (∀ c, MeetsW (P.liftComponent root) c →
        τ (c - (b, b, b)) = σ (c - (a, a, a))) ∧
      (∀ c, τ (c - (b, b, b)) ≠ matchingSurface N' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N' d
          IsWCube (P.liftComponent root) x ∧
            σ (x - (a, a, a)) ≠ auxiliaryReference S₀ (x - (a, a, a))) := by
  intro N' a b
  obtain ⟨τ, hτ, hcopy, hchanges⟩ := auxiliaryNormalizedBlock_stageCopy U s B P hP root hM hW
    N' hN σ hσ height
  have transported {L L' : AddSubgroup HexCoord} (e : L = L')
      (M : PeriodicHoneycombMatching L) (hno : CylNoVerticalPeriod (matchingPeriodHom M))
      (hends : HasVerticalEnds (matchingSurface M)) :
      CylNoVerticalPeriod (matchingPeriodHom (e ▸ M)) ∧ HasVerticalEnds (matchingSurface (e ▸ M)) := by
    cases e
    exact ⟨hno, hends⟩
  obtain ⟨hNno, hNends⟩ := transported hL N.planeMatching
    (cylNoVerticalPeriod_auxiliary N h₃N) (auxiliaryReference_hasVerticalEnds N h₃N)
  exact ⟨τ, ⟨hτ, auxiliaryNormalizedBlock_stage_verticalEnds_of_copySupport U s B P hP root
    hM N' hN h₃M hNno hNends σ τ hσ (a, a, a) (b, b, b) hchanges⟩, hcopy, hchanges⟩

end
end TiltedIsing.Impl.RG
