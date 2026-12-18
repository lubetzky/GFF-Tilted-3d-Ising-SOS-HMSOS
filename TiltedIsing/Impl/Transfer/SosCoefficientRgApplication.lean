-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosCoefficientRgObligations
public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
import TiltedIsing.Impl.RG.CoefficientRgWeakAdmission
import TiltedIsing.Impl.RG.CoefficientRgWeakEventMass
import TiltedIsing.Impl.RG.SosRgTemperatureFamily

/-! # The conditional SOS application of Theorem 5.1 -/

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

open Sos Interface MeasureTheory Set
open scoped Classical ENNReal

def registerPhysicalDiagonalTori (F : TemperatureIndexedFamily (ℝ × ℝ)) : TemperatureIndexedFamily (ℝ × ℝ) :=
  { F with slice := fun β => { F.slice β with
      diagonalTori := {p | hmsosRgTorusShape p.1 p.2.1 p.2.2 ∈ (F.slice β).tori}
      contains_diagonal := fun _ hp => ⟨_,hp,rfl,hmsosRgPeriodBasis_lattice ..⟩ } }

/-- An ordinary SOS family is available with the native coefficients and physical diagonal labels. -/
theorem sosNativeFamily_exists (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ G : TemperatureIndexedFamily (ℝ × ℝ), K ⊆ G.parameterRange ∧
      CoefficientRgContainsDiagonalTori G K ∧ ∀ᶠ β in atTop, β ∈ (G.slice β).betaRange ∧
        (∀ x S, (G.slice β).planarCoefficient β x S = (Sos.sosRGPlanarParts β S).1.toReal) ∧
        ∃ cutoff : ℕ, ∃ ht : (G.slice β).tori = sosRgTemperatureTori (expandedSlopes K hK) β cutoff,
        ∀ x T (hT : T ∈ (G.slice β).tori) S, (G.slice β).torusCoefficient β x T hT S =
          (sosRgTemperatureTorusParts _ (expandedSlopes_positive K hK) β cutoff T (ht ▸ hT) S).1.toReal := by
  let J := expandedSlopes K hK
  have hJ := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2
  obtain ⟨F,hF,he⟩ := sosRgTemperatureFamily_exists J (expandedSlopes_positive K hK)
  refine ⟨registerPhysicalDiagonalTori F,?_,⟨J,subset_interior_iff_mem_nhdsSet.mp hJ,?_⟩,?_⟩
  · change K ⊆ F.parameterRange
    rw [hF]
    exact hJ.trans interior_subset
  · filter_upwards [he] with β ⟨_,_,_,_,_,N,hN⟩
    exact ⟨N,hN⟩
  · filter_upwards [he] with β ⟨ha,cut,ht,hp,hf,_⟩
    exact ⟨ha,hp,cut,ht,hf⟩

abbrev sosNativeFamily (K) (hK : CompactPositiveSlopes K) (m : Option (CoefficientRgMarkedEnvelopeFamily (sosNativeFamily_exists K hK).choose)) : Family :=
  ⟨_,K,(sosNativeFamily_exists K hK).choose_spec.1,m⟩

theorem sosNativeFamily_admissible (K) (hK : CompactPositiveSlopes K) (m) : Admissible (sosNativeFamily K hK m) := by
  let J := expandedSlopes K hK
  let hJ := expandedSlopes_positive K hK
  obtain ⟨hr,hd,he⟩ := (sosNativeFamily_exists K hK).choose_spec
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
  change T ∈ ((sosNativeFamily_exists K hK).choose.slice β).tori ↔ T ∈ S
  rw [ht]
  constructor
  · rintro ⟨⟨n,a,b⟩,h,rfl⟩
    exact ⟨n,a,b,rfl,h.2.1⟩
  · rintro ⟨n,a,b,rfl,hs⟩
    exact ⟨(n,a,b),⟨(le_max_left _ _).trans hn,hs,hN n a b ((le_max_right _ _).trans hn)⟩,rfl⟩

/-- The SOS diagonal and witness-tail clauses from Theorem 5.1 and the SOS application obligations. -/
theorem sosApplication_of_coefficientRgTheorem_and_sosApplications (g : CoefficientRgTheorem) (q : SosApplications) :
    PhysicalRg.Diagonal SosDiagonalReferenceLimit ∧ SosInteractingWitnessTailStatement := by
  constructor
  · intro x y hx hy
    let K : Set (ℝ × ℝ) := {(x,y)}
    let hK := compactPositiveSlopes_singleton x y hx hy
    obtain ⟨P,hid,_⟩ := q K hK
    filter_upwards [(g _ (sosMarked_family_admissible P)).1 x y (Set.mem_singleton _),hid] with β ⟨hb,ν,hl,hm,hh⟩ hi
    exact ⟨ν,hi hb x y (Set.mem_singleton _) ν hl,hm,hh⟩
  intro K hK
  obtain ⟨P,_,mark⟩ := q K hK
  have ad := sosMarked_family_admissible P
  obtain ⟨U,hU,hD⟩ := ad.2.2.2
  have hu : K ⊆ U := (subset_interior_iff_mem_nhdsSet.mpr hU).trans interior_subset
  obtain ⟨C,c,hC,hc,h⟩ := (g _ ad).2 P.marked rfl
  suffices hh : ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ (n a b : ℕ+), N ≤ (n : ℕ) →
      ((a : ℝ)/n,(b : ℝ)/n) ∈ K → ∀ (x : QuotientHexVertex (diagonalLattice n a b)) (s : ℕ), 1 ≤ s →
        sosInteractingWitnessProbability β n a b x s ≤ C * Real.exp (-c * max (s : ℝ) (Sos.historyBudget β)) by
    obtain ⟨t,ht⟩ := eventually_atTop.mp hh
    exact ⟨C,c,t,hC,hc,ht⟩
  filter_upwards [h,mark,P.budget,ad.2.2.1,hD] with β hbnd hm hbudget hb ⟨D,hD⟩
  obtain ⟨N,hN⟩ := hbnd hb
  obtain ⟨M,hM⟩ := hm hb
  refine ⟨max D (max M N),?_⟩
  intro n a b hn hx x s hs
  have hd := hD n a b ((le_max_left _ _).trans hn) (hu hx)
  have hMN := (le_max_right _ _).trans hn
  obtain ⟨hk,hbnd⟩ := hN n a b ((le_max_right _ _).trans hMN) hx hd
  have hz := hM n a b ((le_max_left _ _).trans hMN) hx hd hk x s hs
  exact (le_of_eventMass_le_of_event_eq hz rfl (hbnd _ s hs)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (max_le_max_left _ hbudget) (neg_nonpos.mpr hc.le))) hC.le)

end
end TiltedIsing.Impl.RG.Weak51
end
