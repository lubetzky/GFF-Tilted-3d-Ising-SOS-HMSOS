-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorTileSum
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorConnectedWindows
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorInactiveSum
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySectorGas
public import TiltedIsing.Impl.RG.InterfaceRgAdmissiblePhysicalCompletion
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkedGeometry
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCoefficientEnvelope
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCompletion
import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference

/-! # Canonical connected-pattern expansion on active auxiliary matchings -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Match" => canonicalMatchingTiles (InterfaceMatchingSector.matching (U.sectorEquiv s))
local notation "Tile" => PeriodicTile (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "Contact" => U.family.Plaquette (some s)
local notation "G" => honeycombTorus (InterfaceMatchingSector.n (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "W" => auxiliaryContactWindowTriangleSupport U s
local notation "support" => periodicPatternSupport (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))

/-- Every active signed contact coefficient with disconnected support vanishes:
a decoration is a connected union of actual enlarged atom windows. -/
theorem auxiliaryGasActiveContactCoefficient_eq_zero_of_not_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset Contact)
    (hP : ¬ ((G).induce (W P)).Connected) :
    auxiliaryGasActiveContactCoefficient U s h₃ β L hL R hR t P = 0 := by
  let D := auxiliaryNormalizedGasData U s t
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
  let Atom := {g : D.Config // IsGroup D.ov g}
  let base : Atom → Finset Contact := fun g => D.pattern g.val
  let window : Atom → Finset Contact := fun g => Q g.val
  let : IsEmpty (SummandFiber base window P) := ⟨fun B => hP (by
    rw [← B.property.2]
    exact auxiliaryContactWindowFamily_connected U s h₃ β L hL R hR t
      B.val B.property.1.2.2)⟩
  change (∑' B : SummandFiber base window P, ∏ g ∈ B.val, D.weight g.val) = 0
  exact tsum_empty

/-- In the tile coordinates of the auxiliary matching, the active signed
coefficient is supported on connected tile patterns. -/
theorem auxiliaryGasActiveTileCoefficient_eq_zero_of_not_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset Tile)
    (hP : ¬ ((G).induce (support P : Set _)).Connected) :
    auxiliaryGasActiveTileCoefficient U s h₃ β L hL R hR t P = 0 := by
  unfold auxiliaryGasActiveTileCoefficient
  split_ifs with h
  · let e := auxiliaryReferencePatternTileEquiv U s
    let T := e.symm ⟨P, h⟩
    apply auxiliaryGasActiveContactCoefficient_eq_zero_of_not_connected U s h₃ β L hL R hR t
    have he := auxiliaryReferencePatternTileEquiv_val U s T
    have he' : e T = ⟨P, h⟩ := e.apply_symm_apply _
    change (e T).val = _ at he
    rw [he'] at he
    change ¬ ((G).induce (support ((T.val.subtype (· ∈ Ref)).map
      (auxiliaryContactReferenceTile U s)) : Set _)).Connected
    rwa [← he]
  · rfl

/-- The established finite signed active polynomial restricts to the canonical
collections of connected patterns, for every auxiliary matching (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceAuxiliaryPrimitive_eq_canonicalTileSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      let S := U.sectorEquiv s
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (∑ F ∈ canonicalCompletionCollections S.matching,
          ∏ P ∈ F, auxiliaryGasActiveTileCoefficient U s h₃ β L hL R hR t P) := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_finiteTilePatternSum_of_active U
  refine ⟨t₀, ?_⟩
  intro t ht s h₃ β L hL R hR S
  rw [ht₀ t ht s h₃ β L hL R hR]
  apply congrArg ENNReal.ofReal
  let c := auxiliaryGasActiveTileCoefficient U s h₃ β L hL R hR t
  let tile := PeriodicTile S.n S.Θ₁ S.Θ₂
  let supp := periodicPatternSupport S.n S.Θ₁ S.Θ₂
  let A : Finset (Finset (Finset tile)) := ((canonicalMatchingTiles S.matching).powerset.powerset).filter
    (fun F : Finset (Finset tile) => (F : Set (Finset tile)).PairwiseDisjoint supp)
  let B := canonicalCompletionCollections S.matching
  have hB : B ⊆ A := by
    intro F hF
    simp only [B, canonicalCompletionCollections, Finset.mem_filter, Finset.mem_powerset,
      canonicalCompletionPatterns] at hF
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (fun P hP => ?_), hF.2⟩
    have hp := hF.1 hP
    simp only [Finset.mem_filter, Finset.mem_powerset] at hp
    exact Finset.mem_powerset.mpr hp.1
  change (∑ F ∈ A, ∏ P ∈ F, c P) = ∑ F ∈ B, ∏ P ∈ F, c P
  symm
  refine Finset.sum_subset hB (fun F hFA hFB => ?_)
  have hex : ∃ P ∈ F, ¬ ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce (supp P : Set _)).Connected := by
    by_contra! hh
    apply hFB
    simp only [B, canonicalCompletionCollections, Finset.mem_filter, Finset.mem_powerset,
      canonicalCompletionPatterns]
    constructor
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.mem_powerset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hFA).1 hP), hh P hP⟩
    · exact (Finset.mem_filter.mp hFA).2
  obtain ⟨P, hP, hconn⟩ := hex
  exact Finset.prod_eq_zero hP
    (auxiliaryGasActiveTileCoefficient_eq_zero_of_not_connected U s h₃ β L hL R hR t P hconn)

/-- The canonical signed polynomial of each active matching can be evaluated
on any RG torus basis of the matching's diagonal lattice. -/
theorem interfaceAuxiliaryPrimitive_eq_rgTileSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape), ∀ (hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂),
      let S := U.sectorEquiv s
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (rgTorusPatternCompletion
          (fun P => auxiliaryGasActiveTileCoefficient U s h₃ β L hL R hR t
            (hmsosRgPattern T S.n S.Θ₁ S.Θ₂ hperiod P.val))
          (interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hperiod S.matching)) := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_canonicalTileSum_of_active U
  refine ⟨t₀, ?_⟩
  intro t ht s h₃ β L hL R hR T hperiod S
  let E := interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hperiod S.matching
  have h := interfaceRgTorusCompletion_eq_canonical_of_containment T S.n S.Θ₁ S.Θ₂ hperiod S.matching E
    (interfaceRgTorusPattern_containment_of_matching_image T S.n S.Θ₁ S.Θ₂ hperiod S.matching E
      (interfaceRgMatchingEdges_image T S.n S.Θ₁ S.Θ₂ hperiod S.matching))
    (auxiliaryGasActiveTileCoefficient U s h₃ β L hL R hR t)
  rw [h]
  exact ht₀ t ht s h₃ β L hL R hR

/-- The signed coefficient on the cylinder of a specified matching.
Inactive sectors keep exactly the reference-only marks. -/
def auxiliaryRgSectorCoefficient
    (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (T : RGTorusShape) (hperiod : rgPeriodLattice T.basis =
      diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂)
    (P : RGTorusPattern T) : ℝ :=
  let S := U.sectorEquiv s
  let Q := hmsosRgPattern T S.n S.Θ₁ S.Θ₂ hperiod P.val
  if h₃ : AuxiliarySectorVerticalActive S then
    auxiliaryGasActiveTileCoefficient U s h₃ β L hL R hR t Q
  else auxiliaryReferenceTileCoefficient U s t Q

/-- The signed coefficient of an active auxiliary sector is dominated
by its actual absolute thin and fat envelopes in RG pattern coordinates
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryRgSectorCoefficient_le_regroupedEnvelopes :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (h₃ : AuxiliarySectorVerticalActive S₀)
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape) (hperiod : rgPeriodLattice T.basis = diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂)
      (P : RGTorusPattern T),
      let q := auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod P
      ENNReal.ofReal |auxiliaryRgSectorCoefficient U s β L hL R hR t T hperiod P| ≤ q.1 + q.2 := by
  obtain ⟨t₀, hbound⟩ := auxiliaryGasActiveContactCoefficient_le_envelopes U s
  refine ⟨t₀, ?_⟩
  intro t ht h₃ β L hL R hR T hperiod P q
  unfold auxiliaryRgSectorCoefficient
  dsimp only
  rw [dite_eq_left h₃]
  unfold q auxiliaryGasActiveTileCoefficient auxiliaryRgRegroupedEnvelopes
  dsimp only
  split_ifs
  · exact hbound t ht h₃ β L hL R hR _
  · simp

/-- Statement for the matchingwise signed sum (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). Fix the admissible perturbation before the common large-weight-
temperature threshold. At every matching sector and every basis of its
diagonal lattice, the connected-pattern sum has positive real weight and
equals the primitive completion after embedding into the nonnegative reals.
The enlargement scales are arbitrary in this identity. -/
theorem interfaceAuxiliaryPrimitive_eq_rgSectorCompletion :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape), ∀ (hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂),
      let S := U.sectorEquiv s
      let Z := rgTorusPatternCompletion (auxiliaryRgSectorCoefficient U s β L hL R hR t T hperiod)
        (interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hperiod S.matching)
      0 < Z ∧ interfacePerturbedPositivePrimitiveCompletion U s t = ENNReal.ofReal Z := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_rgTileSum_of_active U
  refine ⟨max t₀ U.threshold, ?_⟩
  intro t ht s β L hL R hR T hperiod S Z
  have he : interfacePerturbedPositivePrimitiveCompletion U s t = ENNReal.ofReal Z := by
    by_cases h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)
    · exact (ht₀ t ((le_max_left _ _).trans ht) s h₃ β L hL R hR T hperiod).trans (by
        unfold Z auxiliaryRgSectorCoefficient
        simp only [dite_eq_left h₃]
        rfl)
    · have hzero : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2 = 0 :=
        Nat.eq_zero_of_not_pos h₃
      exact (interfaceAuxiliaryPrimitive_eq_rgReferenceSum_of_noVertical U s t
        ((le_max_right _ _).trans ht) hzero T hperiod).trans (by
          unfold Z auxiliaryRgSectorCoefficient
          simp only [dite_eq_right h₃]
          rfl)
  refine ⟨ENNReal.ofReal_pos.mp ?_, he⟩
  rw [← he]
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    (interfacePerturbedPositivePrimitiveCompletion_reference_le U s t)

/-- Statement (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). On every auxiliary
matching cylinder and every basis of its diagonal lattice, the real
connected-pattern completion equals the absolutely summable signed gas.
The weight-temperature cutoff is uniform in the matching, and the
reconstruction scales may be chosen independently of the weight temperature.
The statement includes the inactive sector. -/
theorem auxiliaryRgSectorCompletion_eq_sectorGas :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape), ∀ (hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂),
      let S := U.sectorEquiv s
      let gas := auxiliarySectorGasPresentation U s t
      let Z := rgTorusPatternCompletion (auxiliaryRgSectorCoefficient U s β L hL R hR t T hperiod)
        (interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hperiod S.matching)
      Summable (fun F => ‖gas.weight F‖) ∧ Z = ∑' F, gas.weight F := by
  obtain ⟨t₀, h₀⟩ := interfaceAuxiliaryPrimitive_eq_rgSectorCompletion U
  obtain ⟨t₁, h₁⟩ := interfaceAuxiliaryPrimitive_eq_sectorGas U
  refine ⟨max t₀ t₁, ?_⟩
  intro t ht s β L hL R hR T hperiod S gas Z
  obtain ⟨hz, he⟩ := h₀ t ((le_max_left _ _).trans ht) s β L hL R hR T hperiod
  obtain ⟨hs, hg⟩ := h₁ t ((le_max_right _ _).trans ht) s
  have heq : ENNReal.ofReal Z = ENNReal.ofReal (∑' F, gas.weight F) := he.symm.trans hg
  have hz' : 0 < Z := hz
  have hpos : 0 < ENNReal.ofReal Z := ENNReal.ofReal_pos.mpr hz'
  rw [heq] at hpos
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal hz'.le, ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hpos).le] at hreal
  exact ⟨hs, hreal⟩

/-- At the prescribed scales, the signed coefficient on each actual
physical matching's auxiliary cylinder gives its image mass
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; §6.5.1 [`sec:interface-rooting`]).

The perturbation is fixed before the large-β threshold.
All sizes in the local-embedding regime, winding parameters, torus bases,
and matchings in the selected physical sector follow that threshold.
The coefficient uses the stated ceilings at β, with physical weight
temperature t = β. The edge family is the selected-sector encoding. -/
theorem interfaceImageMass_eq_auxiliaryRgSectorCompletion_eventually :
    ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
      (hperiod : rgPeriodLattice T.basis = diagonalLattice n a b)
      (M : RootingVolumeTorusTiling n a b),
      let S := interfaceMatchingSectorOf n a b hn M.val
      let s := U.sectorEquiv.symm S
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R : ℝ := (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ)
      let hLattice : rgPeriodLattice T.basis =
          diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ := by
        rw [show U.sectorEquiv s = S from Equiv.apply_symm_apply _ _]
        exact hperiod
      ∃ (hL : 2 ≤ L) (hR : 2 ≤ R),
        ENNReal.ofReal (rgTorusPatternCompletion
          (auxiliaryRgSectorCoefficient U s β L hL R hR β T hLattice)
          (coefficientRgPhysicalSectorEquiv n a b hperiod M).val.val) =
            interfaceImageMass U β hn M := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_rgSectorCompletion U
  filter_upwards [eventually_ge_atTop t₀, interfaceImageMass_eq_finiteAuxiliaryTilePatternSum_eventually U]
    with β ht hscales
  intro n a b hn T hperiod M S s L R hLattice
  obtain ⟨_, hL, hR, _⟩ := hscales hn M
  have hS : U.sectorEquiv s = S := Equiv.apply_symm_apply _ _
  have he : interfaceRgMatchingEdges T (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      hLattice (U.sectorEquiv s).matching = (coefficientRgPhysicalSectorEquiv n a b hperiod M).val.val := by
    let f (D : InterfaceMatchingSector) (hD : rgPeriodLattice T.basis = diagonalLattice D.n D.Θ₁ D.Θ₂) :=
      interfaceRgMatchingEdges T D.n D.Θ₁ D.Θ₂ hD D.matching
    change f (U.sectorEquiv s) hLattice = _
    have hinvariant (D : InterfaceMatchingSector) (hD : D = S)
        (hd : rgPeriodLattice T.basis = diagonalLattice D.n D.Θ₁ D.Θ₂) :
        f D hd = f S hperiod := by
      subst D
      rfl
    have h' := hinvariant (U.sectorEquiv s) hS hLattice
    rw [h']
    change interfaceRgMatchingEdges T n a b hperiod M.val = _
    have h := interfaceRgMatchingEdges_eq_physicalSector hperiod M
    rwa [TiltedIsing.Impl.Sos.sosPhysicalImageReference_descend M] at h
  refine ⟨hL, hR, ?_⟩
  rw [← he, ← (ht₀ β ht s β L hL R hR T hLattice).2]
  exact interfaceAuxiliaryPrimitive_eq_imageMass U β hn M

/-- Along every admissible winding, the chosen physical completion equals
the matchingwise auxiliary completion as a real number on the full selected
physical sector. Both use the actual temperature and witness scales
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; §6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceRgChosenCompletion_eq_auxiliaryRgSectorCompletion_eventually
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∀ θ₁ θ₂, (θ₁, θ₂) ∈ K →
      ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
        ∀ᶠ n : ℕ+ in atTop, ∀ (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
          (hperiod : rgPeriodLattice T.basis = diagonalLattice n (Θ n).1 (Θ n).2)
          (M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2),
          let S := interfaceMatchingSectorOf n (Θ n).1 (Θ n).2 hn M.val
          let s := U.sectorEquiv.symm S
          let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
          let R : ℝ := (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ)
          let hLattice : rgPeriodLattice T.basis =
              diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ := by
            rw [Equiv.apply_symm_apply]
            exact hperiod
          let E := (coefficientRgPhysicalSectorEquiv n (Θ n).1 (Θ n).2 hperiod M).val.val
          ∃ (hL : 2 ≤ L) (hR : 2 ≤ R),
            rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β β T hperiod) E =
              rgTorusPatternCompletion
                (auxiliaryRgSectorCoefficient U s β L hL R hR β T hLattice) E := by
  filter_upwards [interfaceRgChosenCompletion_eq_imageMass_eventually K hK U,
    interfaceImageMass_eq_auxiliaryRgSectorCompletion_eventually U] with β hChosen hAux
  intro θ₁ θ₂ hθ Θ hΘ
  filter_upwards [hChosen θ₁ θ₂ hθ Θ hΘ] with n hChosen
  intro hn T hperiod M S s L R hLattice E
  obtain ⟨hL, hR, hAux⟩ := hAux hn T hperiod M
  have hChosen := hChosen hn T hperiod M
  have hpos : 0 < interfaceImageMass U β hn M := by
    rw [← interfaceAuxiliaryPrimitive_eq_imageMass U β hn M]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
      (interfacePerturbedPositivePrimitiveCompletion_reference_le U s β)
  have hPosChosen := ENNReal.ofReal_pos.mp (hChosen.symm ▸ hpos)
  have hPosAux := ENNReal.ofReal_pos.mp (hAux.symm ▸ hpos)
  refine ⟨hL, hR, ?_⟩
  have he := congrArg ENNReal.toReal (hChosen.trans hAux.symm)
  simpa only [ENNReal.toReal_ofReal hPosChosen.le, ENNReal.toReal_ofReal hPosAux.le] using he

end
end TiltedIsing.Impl.RG
