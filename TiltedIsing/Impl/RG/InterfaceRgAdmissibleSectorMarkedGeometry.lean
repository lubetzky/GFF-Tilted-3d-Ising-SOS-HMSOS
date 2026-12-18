-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedBounds
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorPatternCoordinates
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleMarkedGeometry
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFatSupport
import TiltedIsing.Impl.RG.RGMarkedFatUnionLemma
import TiltedIsing.Impl.RG.RGMarkedFatSupports

/-! # The shared witness family and marked unions of auxiliary envelopes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Match" => canonicalMatchingTiles (InterfaceMatchingSector.matching S₀)

/-- The actual thin and fat auxiliary envelopes in RG pattern coordinates.
The matching-cylinder coefficients are extended by zero outside its matching
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryRgRegroupedEnvelopes
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (T : RGTorusShape)
    (hperiod : rgPeriodLattice T.basis = diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂)
    (P : RGTorusPattern T) : ℝ≥0∞ × ℝ≥0∞ :=
  let Q := hmsosRgPattern T (S₀).n (S₀).Θ₁ (S₀).Θ₂ hperiod P.val
  if hQ : Q ⊆ Match then
    let F := ((auxiliaryReferencePatternTileEquiv U s).symm ⟨Q, hQ⟩).val
    (auxiliaryGasRegroupedThinEnvelope U s h₃ β L hL R hR t F,
     auxiliaryGasRegroupedFatEnvelope U s h₃ β L hL R hR t F)
  else (0, 0)

/-- Statement (§4 [`sec:model-grassmann`]). For every sufficiently large
geometry temperature, every active sector and every weight temperature,
each nonzero auxiliary fat envelope lies in the shared interface witness
family. The RG pattern is read on the diagonal lattice of that sector. -/
theorem auxiliaryRgRegroupedFatEnvelope_mem_markedFamily :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
      let S := U.sectorEquiv s
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R := historyRadius β
      ∃ (hL : 2 ≤ L) (hR : 2 ≤ R), ∀ (t : ℝ) (T : RGTorusShape)
        (hperiod : rgPeriodLattice T.basis = diagonalLattice S.n S.Θ₁ S.Θ₂)
        (P : RGTorusPattern T),
        (auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod P).2 ≠ 0 →
        P ∈ interfaceRgMarkedFamily U β T hperiod := by
  filter_upwards [auxiliaryGasRegroupedFatEnvelope_witnessSupport_with_constant (C₀ := C₀),
    eventually_ge_atTop (0 : ℝ)] with β hsupport hβ
  intro s h₃ S L R
  obtain ⟨hL, hR, hs⟩ := hsupport U s h₃
  refine ⟨hL, hR, ?_⟩
  intro t T hperiod P hP
  unfold auxiliaryRgRegroupedEnvelopes at hP
  dsimp only at hP
  split_ifs at hP with hQ
  · let Q := hmsosRgPattern T S.n S.Θ₁ S.Θ₂ hperiod P.val
    let F := (auxiliaryReferencePatternTileEquiv U s).symm ⟨Q, hQ⟩
    have hF := (hs t F.val hP).1
    have he : (F.val.subtype (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference S))).map
        (auxiliaryContactReferenceTile U s) = Q := by
      rw [← auxiliaryReferencePatternTileEquiv_val, Equiv.apply_symm_apply]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    apply markedWitnessFamilyAtBudget_mono (interfaceAuxiliaryFatWitnessConstant_le_witnessConstantOf U)
      hβ (interfaceHistoryBudget_nonneg β)
    change periodicTilePattern S.n S.Θ₁ S.Θ₂ Q ∈
      markedWitnessFamilyAtBudget interfaceAuxiliaryFatWitnessConstant β
        (interfaceHistoryBudget β) S.n S.Θ₁ S.Θ₂
    rw [← he]
    exact hF
  · exact (hP rfl).elim

/-- Statement (§4 [`sec:model-grassmann`]). For every sufficiently large geometry
temperature and every active auxiliary matching, a nonzero fat allocation
in the marked union of the actual absolute envelopes has the shared
marked-union fatness error at radius `R/2`. Roots and size thresholds are
arbitrary, and the argument includes winding supports. -/
theorem auxiliaryRgRegroupedMarkedFatPart_isFat :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)),
      let S := U.sectorEquiv s
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R := historyRadius β
      ∃ (hL : 2 ≤ L) (hR : 2 ≤ R), ∀ (t : ℝ) (T : RGTorusShape)
        (hshape : T = hmsosRgTorusShape S.n S.Θ₁ S.Θ₂)
        (hperiod : rgPeriodLattice T.basis = diagonalLattice S.n S.Θ₁ S.Θ₂)
        (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (P : RGTorusPattern T),
        let ct := fun Q => (auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod Q).1.toReal
        let cf := fun Q => (auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod Q).2.toReal
        rgMarkedFatPart ct cf (interfaceRgMarkedFamily U β T hperiod)
          root m (historyThinThreshold β) P.val ≠ 0 →
        ∃ ε r : {x : ℝ // 0 < x}, ε.val = interfaceRgMarkedGeometryError U β ∧
          r.val = R / 2 ∧ rgIsFatTorusPattern T P ε r := by
  filter_upwards [auxiliaryRgRegroupedFatEnvelope_mem_markedFamily U,
    eventually_gt_atTop (0 : ℝ)] with β hmem hβ
  intro s h₃ S L R
  obtain ⟨hL, hR, hmem⟩ := hmem s h₃
  refine ⟨hL, hR, ?_⟩
  intro t T hshape hperiod root m P ct cf hP
  have hδ : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ.le _
  have hε : 0 < interfaceRgWitnessGeometryError U β := by
    unfold interfaceRgWitnessGeometryError
    have hRp : 0 < historyRadius β := by linarith
    have hL' : 0 ≤ historyLength β := by unfold historyLength; positivity
    have hB := interfaceHistoryBudget_nonneg β
    have hC := interfaceWitnessConstantOf_nonneg U
    positivity
  let ε : {x : ℝ // 0 < x} := ⟨interfaceRgWitnessGeometryError U β, hε⟩
  let r : {x : ℝ // 0 < x} := ⟨R / 2, by linarith⟩
  obtain ⟨W, C, G, hW, _, _, hWU, hC, hGC, hGmass, _, hFf⟩ :=
    rgMarkedFatPart_ne_zero ct cf _ root m (historyThinThreshold β) P.val hP
  have hCsz : ∑ Q ∈ C, rgTorusPatternSize Q ≤ P.val.card := by
    exact_mod_cast rgMarkedOverlapFamily_size_le hC
  have hWsz : rgTorusPatternSize W ≤ P.val.card := Finset.card_le_card hWU
  have hU : P.val = W.val ∪ ((C \ G) ∪ G).biUnion (fun Q => Q.val) := by
    rw [Finset.sdiff_union_of_subset hGC]
    exact hC.2.2.2.symm
  have hsize : rgTorusPatternSize W + ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ 2 * P.val.card := by
    have : ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ ∑ Q ∈ C, rgTorusPatternSize Q :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  have hfat : ∀ Q ∈ insert W (C \ G), rgIsFatTorusPattern T Q ε r := by
    intro Q hQ
    apply interfaceRgMarkedFamily_isFat U hβ hR T hshape hperiod Q _ ε r rfl rfl
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact hW
    · apply hmem t T hperiod Q
      intro hz
      exact hFf Q hQ ((congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero)
  exact ⟨_, _, rfl, rfl, rgMarkedUnion_isFat P W (C \ G) G _ hδ ε r hU hsize hGmass.le hfat⟩

/-- Statement (§4 [`sec:model-grassmann`]).
For an active matching, the insertion uses the actual regrouped auxiliary
thin and fat weights. A nonzero allocation has a contributing labelled
collection with a witness in the shared six-class family at the specified
root and threshold. The union contains that witness and has size at least
`max(m, B_I)`. The statement includes winding patterns. -/
theorem auxiliaryRgRegroupedMarked_parts_support
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (T : RGTorusShape)
    (hperiod : rgPeriodLattice T.basis = diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
    (V : Finset (RGTorusEdgeOrbit T)) :
    let ct := fun Q => (auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod Q).1.toReal
    let cf := fun Q => (auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod Q).2.toReal
    let marked := interfaceRgMarkedFamily U β T hperiod
    let δ := historyThinThreshold β
    rgMarkedThinPart ct cf marked root m δ V ≠ 0 ∨
      rgMarkedFatPart ct cf marked root m δ V ≠ 0 →
    ∃ j : RGMarkedLabel T, j ∈ rgMarkedLabels marked root m V ∧ rgLabelWeight ct cf j ≠ 0 ∧
      IsRGMarkedOverlapFamily j.1.val V j.2.1 ∧
      interfaceRgWitnessEdges T hperiod j.1 ∈ interfaceSixClassFamily U β (S₀).n (S₀).Θ₁ (S₀).Θ₂ ∧
      root ∈ rgTorusPatternSupport j.1 ∧ m ≤ rgTorusPatternSize j.1 ∧
      j.1.val ⊆ V ∧ root ∈ rgTorusEdgeFamilySupport V ∧
      max (m : ℝ) (interfaceHistoryBudget β) ≤ (V.card : ℝ) := by
  intro ct cf marked δ h
  have label : ∃ j ∈ rgMarkedLabels marked root m V, rgLabelWeight ct cf j ≠ 0 := by
    rcases h with ht | hf
    · obtain ⟨j, hj, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      exact ⟨j, Finset.mem_of_mem_filter j hj, hw⟩
    · obtain ⟨j, hj, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
      exact ⟨j, Finset.mem_of_mem_filter j hj, hw⟩
  obtain ⟨j, hj, hw⟩ := label
  obtain ⟨hW, hrest⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hC, _⟩ := Finset.mem_sigma.mp hrest
  exact ⟨j, hj, hw, (Finset.mem_filter.mp hC).2,
    interfaceRgAbsoluteInsertion_support U β T hperiod root m V j.1 hW⟩

/-- Both allocations of the actual auxiliary marked insertion vanish away
from the specified root or below the union-size threshold
(Definition 4.4 [`def:rg-witness`]). -/
theorem auxiliaryRgRegroupedMarked_parts_vanish
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (T : RGTorusShape)
    (hperiod : rgPeriodLattice T.basis = diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
    (V : Finset (RGTorusEdgeOrbit T))
    (h : root ∉ rgTorusEdgeFamilySupport V ∨
      (V.card : ℝ) < max (m : ℝ) (interfaceHistoryBudget β)) :
    let ct := fun Q => (auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod Q).1.toReal
    let cf := fun Q => (auxiliaryRgRegroupedEnvelopes U s h₃ β L hL R hR t T hperiod Q).2.toReal
    let marked := interfaceRgMarkedFamily U β T hperiod
    let δ := historyThinThreshold β
    rgMarkedThinPart ct cf marked root m δ V = 0 ∧
      rgMarkedFatPart ct cf marked root m δ V = 0 := by
  intro ct cf marked δ
  have impossible (hn : rgMarkedThinPart ct cf marked root m δ V ≠ 0 ∨
      rgMarkedFatPart ct cf marked root m δ V ≠ 0) : False := by
    obtain ⟨_, _, _, _, _, _, _, _, hr, hsize⟩ :=
      auxiliaryRgRegroupedMarked_parts_support U s h₃ β L hL R hR t T hperiod root m V hn
    exact h.elim (fun he => he hr) (fun he => (not_lt_of_ge hsize) he)
  exact ⟨not_ne_iff.mp (fun ht => impossible (Or.inl ht)),
    not_ne_iff.mp (fun hf => impossible (Or.inr hf))⟩

end
end TiltedIsing.Impl.RG
