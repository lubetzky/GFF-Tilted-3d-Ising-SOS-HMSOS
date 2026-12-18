-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.HmsosRgPatternBridge
public import TiltedIsing.Impl.RG.SosRgTemperatureCoefficients
public import TiltedIsing.Impl.Sos.SosMarkedInputSixClassNode
public import TiltedIsing.Impl.Transfer.InterfaceActualRgFamilyLiftFirst
public import TiltedIsing.Impl.Transfer.SosPhysicalDiagonalLaw
public import TiltedIsing.Impl.Sos.InteractingWitnessTailStatement

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

open Sos Interface
open scoped Classical

local instance sosFintypePerfectEdgeMatching (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) :=
  Fintype.ofFinite _

/-- Ordinary SOS presentation with the native planar and torus coefficients. -/
def SosNative (K) (hK : CompactPositiveSlopes K) (G : TemperatureIndexedFamily (ℝ × ℝ)) : Prop :=
  K ⊆ G.parameterRange ∧
      CoefficientRgContainsDiagonalTori G K ∧ ∀ᶠ β in atTop, β ∈ (G.slice β).betaRange ∧
        (∀ x S, (G.slice β).planarCoefficient β x S = (Sos.sosRGPlanarParts β S).1.toReal) ∧
        ∃ cutoff : ℕ, ∃ ht : (G.slice β).tori = sosRgTemperatureTori (expandedSlopes K hK) β cutoff,
        ∀ x T (hT : T ∈ (G.slice β).tori) S, (G.slice β).torusCoefficient β x T hT S =
          (sosRgTemperatureTorusParts _ (expandedSlopes_positive K hK) β cutoff T (ht ▸ hT) S).1.toReal
/-- The marked SOS presentation required for the physical witness tail. -/
structure SosMarked (K) (hK : CompactPositiveSlopes K) where
  D : TemperatureIndexedFamily (ℝ × ℝ)
  native : SosNative K hK D
  marked : CoefficientRgMarkedEnvelopeFamily D
  actual : ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n a b : ℕ+, N ≤ (n : ℕ) →
    ∀ (_hsl : ((a : ℝ)/n,(b : ℝ)/n) ∈ K) (hd : (n,a,b) ∈ (D.slice β).diagonalTori),
    let F := D.slice β
    let T := coefficientRgSelectedDiagonalTorus F n a b hd
    let hT := coefficientRgSelectedDiagonalTorus_mem F n a b hd
    let hL := coefficientRgSelectedDiagonalTorus_lattice F n a b hd
    ∀ P : RGTorusPattern T,
      P ∈ (marked.slice β).marked β ((a : ℝ)/n,(b : ℝ)/n) T hT ↔
        periodicTilePattern n a b (hmsosRgPattern T n a b hL P.1) ∈
          sosMarkedInput_sixClassFamily_node β n a b
  budget : ∀ᶠ β : ℝ in atTop, Sos.historyBudget β ≤ (D.slice β).fatSize β

/-- The general coefficient-RG family attached to a marked SOS presentation. -/
def SosMarked.family {K hK} (P : SosMarked K hK) : Family :=
  ⟨P.D,K,P.native.1,some P.marked⟩

/-- A marked SOS presentation satisfies the general coefficient-RG admission conditions. -/
theorem sosMarked_family_admissible {K hK} (P : SosMarked K hK) : Admissible P.family := by
  let J := expandedSlopes K hK
  let hJ := expandedSlopes_positive K hK
  obtain ⟨hr,hd,he⟩ := P.native
  refine ⟨hK,?_,he.mono (fun _ h => h.1),hd⟩
  let S : Set RGTorusShape := {T | ∃ n a b : ℕ+, T = hmsosRgTorusShape n a b ∧
    ((a : ℝ)/n,(b : ℝ)/n) ∈ J}
  obtain ⟨C,_,hC⟩ := hmsosRgTorusShape_bounded J hJ
  refine ⟨S,C,?_,?_⟩
  · rintro _ ⟨n,a,b,rfl,hs⟩
    exact hC n a b hs
  filter_upwards [he,sosEnlargedScales_eventually_uniform] with β h hu
  obtain ⟨_,_,cut,ht,_⟩ := h
  obtain ⟨N,hN⟩ := hu
  refine ⟨max (max 1000 cut) N,?_⟩
  intro T hn
  change T ∈ (P.D.slice β).tori ↔ T ∈ S
  rw [ht]
  constructor
  · rintro ⟨⟨n,a,b⟩,h,rfl⟩
    exact ⟨n,a,b,rfl,h.2.1⟩
  · rintro ⟨n,a,b,rfl,hs⟩
    exact ⟨(n,a,b),⟨(le_max_left _ _).trans hn,hs,hN n a b ((le_max_right _ _).trans hn)⟩,rfl⟩

/-- Identification of the prescribed-sector limit with the SOS diagonal reference limit. -/
def SosSectorIdentification {K hK} (P : SosMarked K hK) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (P.D.slice β).betaRange) x y (hx : (x,y) ∈ K) ν,
    CoefficientRgPrescribedSectorLocalLimit (P.D.slice β) hb x y
      (coefficientRgSlopeMemSlice P.native.1 hx β) ν → SosDiagonalReferenceLimit β x y ν

/-- Comparison of the SOS witness event with the marked coefficient-RG event. -/
def SosEventTransfer {K hK} (P : SosMarked K hK) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (P.D.slice β).betaRange), ∃ N : ℕ,
    ∀ n a b : ℕ+, N ≤ (n : ℕ) →
    ∀ (hx : ((a : ℝ)/n,(b : ℝ)/n) ∈ K) (hd : (n,a,b) ∈ (P.D.slice β).diagonalTori),
      let F := P.D.slice β
      let T := coefficientRgSelectedDiagonalTorus F n a b hd
      let ht := coefficientRgSelectedDiagonalTorus_mem F n a b hd
      let hL := coefficientRgSelectedDiagonalTorus_lattice F n a b hd
      ∀ (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = coefficientRgDiagonalCounts n a b)
        (x : QuotientHexVertex (diagonalLattice n a b)) (s : ℕ), 1 ≤ s →
        Sos.sosInteractingWitnessProbability β n a b x s ≤
          coefficientRgPMFEventMass
            (coefficientRgSectorLaw F hb (coefficientRgSlopeMemSlice P.native.1 hx β) T ht _ hk)
            (fun M => coefficientRgEnvelopeMarkedTailEvent (P.marked.slice β) hb
              (coefficientRgSlopeMemSlice P.native.1 hx β) T ht ((rgQuotientVertexEquiv hL).symm x) s M)

/-- The SOS obligations for applying the general coefficient-RG statement. -/
def SosApplications : Prop := ∀ K hK, ∃ P : SosMarked K hK, SosSectorIdentification P ∧ SosEventTransfer P

end
end TiltedIsing.Impl.RG.Weak51
end
