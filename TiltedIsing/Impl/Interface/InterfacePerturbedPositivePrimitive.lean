-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue

/-! # The positive primitive completion of an auxiliary sector

`eq:interface-perturbed-positive-primitive-completion`, §3.3.7 [`sec:interface-perturbed-positive-completion`]:
for a matching `M`, with `I_{M,𝒳}` the surface reconstructed from an auxiliary history `𝒳` over `M`
(`I_{M,∅} = M`),
`F^+_{t,Λ}(M) = Σ_{𝒳 auxiliary over M} exp(-t E(𝒳) + U_{t,Γ_M}(I_{M,𝒳}))`, and for `N_3(M) = 0`
`F^+(M) = e^{U_{t,Γ_M}(M)}`. The perturbation `U_{t,Γ_M}` is evaluated on the cylinder `ℤ³/Γ_M` of
the matching itself (§3.3.7 [`sec:interface-perturbed-positive-completion`]), i.e. in the world `some s` of the contact family with
`U.sectorEquiv s` the sector of `M`; the plaquettes of an interface `I` are the orbits of its faces
under `Γ_M`, in `InterfaceCylinderPlaquette`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

/-- The plaquettes of the cylinder `ℤ³/Γ_M` of a sector that belong to the interface `σ`: the orbits
of its disagreeing nearest-neighbour bonds (faces) with their normal retained. -/
def auxiliaryInterfacePlaquettes (S : InterfaceMatchingSector) (σ : Cube → Bool) :
    Set (InterfaceCylinderPlaquette S) :=
  interfaceCylinderPlaquetteProjection S '' {b : Bond | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}

section Contact

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- The finite set of contact-family plaquettes of the cylinder of the sector `U.sectorEquiv s`
that lie on the interface `σ` (meaningful when the interface has finite area per period, which holds
for every interface occurring below, `auxiliaryInterfacePlaquettes_finite`; the junk value `∅`
otherwise). -/
def interfacePerturbedContactFaces (σ : Cube → Bool) : Finset (U.family.Plaquette (some s)) :=
  if h : ((U.auxiliaryPlaquetteEquiv s).symm '' auxiliaryInterfacePlaquettes (U.sectorEquiv s) σ).Finite
  then h.toFinset else ∅

/-- The perturbation `U_{t,Γ_M}(σ)` of the interface `σ` on the cylinder of the matching of the sector
(eq. (3.27) [`eq:interface-contact-functional`]), in the world `some s`. -/
def interfacePerturbedEnergy (t : ℝ) (σ : Cube → Bool) : ℝ :=
  (interfaceContactFunctional U.family t (some s)).U (interfacePerturbedContactFaces U s σ)

/-- The positive primitive completion `F^+_{t,Λ}(M)` of the matching of the sector `U.sectorEquiv s`
(`eq:interface-perturbed-positive-primitive-completion`, §3.3.7 [`sec:interface-perturbed-positive-completion`]). -/
def interfacePerturbedPositivePrimitiveCompletion (t : ℝ) : ℝ≥0∞ :=
  if 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2 then
    ∑' X : AuxiliaryInterfaceHistory (U.sectorEquiv s),
      ENNReal.ofReal (Real.exp
        (-t * X.history.excess + interfacePerturbedEnergy U s t X.history.interface))
  else
    ENNReal.ofReal (Real.exp
      (interfacePerturbedEnergy U s t (auxiliaryReference (U.sectorEquiv s))))

/-- In a sector with `N_3(M) = 0` the completion is `e^{U_{t,Γ_M}(M)}` (§3.3.7 [`sec:interface-perturbed-positive-completion`]). -/
theorem interfacePerturbedPositivePrimitiveCompletion_of_noVertical (t : ℝ)
    (h : lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2 = 0) :
    interfacePerturbedPositivePrimitiveCompletion U s t =
      ENNReal.ofReal (Real.exp
        (interfacePerturbedEnergy U s t (auxiliaryReference (U.sectorEquiv s)))) := by
  unfold interfacePerturbedPositivePrimitiveCompletion
  simp [h]

end Contact

/-- An interface of a sector with `N_3(M) > 0` that is `g_M`-periodic with vertical ends meets only
finitely many plaquettes of the cylinder: its area per fundamental domain is finite. -/
theorem auxiliaryInterfacePlaquettes_finite (S : InterfaceMatchingSector)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) {σ : Cube → Bool}
    (hper : CylPeriodic (auxiliaryPeriodMap S) σ) (hends : HasVerticalEnds σ) :
    (auxiliaryInterfacePlaquettes S σ).Finite := by
  have hfinB := (cylParamBonds_finite (hinj := cylNoVerticalPeriod_auxiliary S h)
    (hfin := cylFiniteIndex_auxiliary S h) hends).image
      (cylParamMap (cylNoVerticalPeriod_auxiliary S h) (cylFiniteIndex_auxiliary S h))
  rw [← cylBondOrbits_eq (cylNoVerticalPeriod_auxiliary S h) (cylFiniteIndex_auxiliary S h)
    hper] at hfinB
  have hrange : (auxiliaryPeriodMap S).range = S.periodLattice :=
    (InterfaceMatchingSector.periodLattice_eq_periodHom_range S).symm
  let e : (Cube ⧸ (auxiliaryPeriodMap S).range) × Fin 3 →
      InterfaceCylinderPlaquette S := fun q =>
    (q.2, (QuotientAddGroup.quotientAddEquivOfEq hrange) q.1)
  refine (hfinB.image e).subset ?_
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩

/-- The lifted matching surface of any sector (including the frozen sectors) meets only finitely
many plaquettes of its cylinder: its faces are the lifted faces `matchingFaceCube` of the black
triangles, and translation of the triangle by a period `t` translates its face by `g_M t`
(`matchingFaceCube_translate`), so the plaquette of a face depends on the triangle only modulo `Λ`. -/
theorem auxiliaryReference_plaquettes_finite (S : InterfaceMatchingSector) :
    (auxiliaryInterfacePlaquettes S (auxiliaryReference S)).Finite := by
  let m := S.planeMatching
  let g : HexCoord → InterfaceCylinderPlaquette S := fun p =>
    (m.val (blackVertex p), QuotientAddGroup.mk (matchingFaceCube m p))
  have hg : ∀ (t : ↥(diagonalLattice S.n S.Θ₁ S.Θ₂)) (p : HexCoord), g (p + t.val) = g p := by
    intro t p
    have hor : m.val (blackVertex (p + t.val)) = m.val (blackVertex p) := by
      simpa [translateHex, blackVertex] using m.choice_translate t t.property (blackVertex p)
    have hmem : (matchingPeriodHom m t) ∈ S.periodLattice := by
      rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
      exact ⟨t, rfl⟩
    refine Prod.ext hor ?_
    change (QuotientAddGroup.mk (matchingFaceCube m (p + t.val)) : Cube ⧸ S.periodLattice) =
      QuotientAddGroup.mk (matchingFaceCube m p)
    rw [matchingFaceCube_translate m t p]
    exact (QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa using hmem))
  have hsub : auxiliaryInterfacePlaquettes S (auxiliaryReference S) ⊆ Set.range g := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, j⟩ := b
    have hmono : Monotone3 (matchingSurface m) := matchingSurface_monotone m
    have hsurf : IsSurfacePlaquette (matchingSurface m) c j := by
      change matchingSurface m c ≠ matchingSurface m (c + TiltedIsing.unitVec j) at hb
      refine ⟨?_, ?_⟩
      · by_contra hc
        have hc' : matchingSurface m c = false := by simpa using hc
        have h2 : matchingSurface m (c + TiltedIsing.unitVec j) = true := by
          cases h : matchingSurface m (c + TiltedIsing.unitVec j)
          · exact absurd (hc'.trans h.symm) hb
          · rfl
        have := hmono _ j h2
        rw [add_sub_cancel_right] at this
        exact hc (by simpa using this)
      · cases h : matchingSurface m (c + TiltedIsing.unitVec j)
        · rfl
        · by_contra hh
          have hc : matchingSurface m c = true := by
            have := hmono _ j h
            rwa [add_sub_cancel_right] at this
          exact hb (hc.trans h.symm)
    obtain ⟨p, hp, hcp⟩ := matchingSurface_face m c j hsurf
    exact ⟨p, by simp only [g, hp, hcp]; rfl⟩
  refine (Set.Finite.subset ?_ hsub)
  have hfin : (Set.range (fun q : DiagonalTorus S.n S.Θ₁ S.Θ₂ => g q.out)).Finite :=
    Set.finite_range _
  refine hfin.subset ?_
  rintro _ ⟨p, rfl⟩
  refine ⟨QuotientAddGroup.mk p, ?_⟩
  have hout : (QuotientAddGroup.mk p : DiagonalTorus S.n S.Θ₁ S.Θ₂).out - p ∈
      diagonalLattice S.n S.Θ₁ S.Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp (QuotientAddGroup.out_eq' _)
  have := hg ⟨p - (QuotientAddGroup.mk p : DiagonalTorus S.n S.Θ₁ S.Θ₂).out, by
    simpa using (neg_mem hout)⟩ (QuotientAddGroup.mk p : DiagonalTorus S.n S.Θ₁ S.Θ₂).out
  simpa using this.symm

section Contact2

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- For an interface of finite area per period, the finite set of plaquettes is the transport of its
cylinder plaquettes (no junk value is used). -/
theorem coe_interfacePerturbedContactFaces (σ : Cube → Bool)
    (h : (auxiliaryInterfacePlaquettes (U.sectorEquiv s) σ).Finite) :
    (↑(interfacePerturbedContactFaces U s σ) : Set (U.family.Plaquette (some s))) =
      (U.auxiliaryPlaquetteEquiv s).symm '' auxiliaryInterfacePlaquettes (U.sectorEquiv s) σ := by
  unfold interfacePerturbedContactFaces
  rw [dif_pos (h.image _)]
  simp

/-- In a sector with `N_3(M) > 0`, every auxiliary history reconstructs an interface of finite area
per period, so the perturbation in `F^+` is evaluated on its true plaquette set. -/
theorem auxiliaryHistory_plaquettes_finite
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (h : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2) :
    (auxiliaryInterfacePlaquettes (U.sectorEquiv s) X.history.interface).Finite :=
  auxiliaryInterfacePlaquettes_finite _ h X.history.interfaceAdmissible.1
    X.history.interfaceAdmissible.2.1

/-- The empty history (`I_{M,∅} = M`) contributes `e^{U_{t,Γ_M}(M)}` to `F^+`, in every sector:
the completion is at least the unperturbed-reference weight. -/
theorem interfacePerturbedPositivePrimitiveCompletion_reference_le (t : ℝ) :
    ENNReal.ofReal (Real.exp
        (interfacePerturbedEnergy U s t (auxiliaryReference (U.sectorEquiv s)))) ≤
      interfacePerturbedPositivePrimitiveCompletion U s t := by
  unfold interfacePerturbedPositivePrimitiveCompletion
  split_ifs with h
  · refine le_trans ?_ (ENNReal.le_tsum (auxiliaryEmptyHistory (U.sectorEquiv s) h))
    simp only [auxiliaryEmptyHistory_excess _ h, mul_zero, zero_add]
    exact le_of_eq rfl
  · exact le_rfl

end Contact2

end
end TiltedIsing.Impl.Interface
end

/-!
## `eq:interface-perturbed-positive-primitive-completion` (§3.3.7 [`sec:interface-perturbed-positive-completion`])

```lean
def interfacePerturbedPositivePrimitiveCompletion {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) : ℝ≥0∞ :=
  if 0 < lozengeCount (U.sectorEquiv s).n … (U.sectorEquiv s).matching 2 then
    ∑' X : AuxiliaryInterfaceHistory (U.sectorEquiv s),
      ENNReal.ofReal (Real.exp (-t * X.history.excess +
        interfacePerturbedEnergy U s t X.history.interface))
  else ENNReal.ofReal (Real.exp (interfacePerturbedEnergy U s t (auxiliaryReference (U.sectorEquiv s))))
```

* Source: `F^+_{t,Λ}(M) = Σ_{𝒳 auxiliary over M} exp(-tE(𝒳) + U_{t,Γ_M}(ℐ_{M,𝒳}))`; in a sector with
  `N_3 = 0`, `F^+(M) = e^{U_{t,Γ_M}(M)}` (§3.3.7 [`sec:interface-perturbed-positive-completion`]); the perturbation is evaluated on the cylinder
  of the matching itself (§3.3.7 [`sec:interface-perturbed-positive-completion`]).
* Matching `M`: the sector `U.sectorEquiv s : InterfaceMatchingSector` (the contact family is indexed
  by the sector; a consumer with a sector `S₀` takes `s := U.sectorEquiv.symm S₀` and transports along
  `U.sectorEquiv (U.sectorEquiv.symm S₀) = S₀`).
* `ℐ_{M,𝒳}`: `X.history.interface` (`interfaceIsPatch`, `verticalTetris`); `ℐ_{M,∅} = M` is
  `auxiliaryEmptyHistory` (interface = `auxiliaryReference`), an actual term of the sum
  (`interfacePerturbedPositivePrimitiveCompletion_reference_le`).
* `E(𝒳)`: `CylCompleteHistory.excess`. `U_{t,Γ_M}`: `interfacePerturbedEnergy` =
  `(interfaceContactFunctional U.family t (some s)).U` of the finite set of cylinder plaquettes of the
  interface (`auxiliaryInterfacePlaquettes`: orbits of disagreeing bonds, `interfaceCylinderPlaquetteProjection`),
  transported by `U.auxiliaryPlaquetteEquiv`. The junk value `∅` of `interfacePerturbedContactFaces`
  for an interface of infinite area per period is never used: the area is finite for every history of a
  sector with `N_3 > 0` (`auxiliaryHistory_plaquettes_finite`) and for the reference in every sector
  (`auxiliaryReference_plaquettes_finite`), and `coe_interfacePerturbedContactFaces` identifies the
  Finset.
* No constant: this is a definition; no `t`-range is imposed (the sum may be `∞` for small `t`; the
  a priori bound `interfacePerturbedAuxiliaryBudget` bounds the unperturbed part for large `t`).
* NOT proved here: the identification of `F^+` at `M ∈ M_Γ` with the physical
  `interfaceInputPositivePrimitiveCompletion` (needs the face identification; see the docstring of
  `physicalAuxiliaryHistoryEquiv`).
-/
