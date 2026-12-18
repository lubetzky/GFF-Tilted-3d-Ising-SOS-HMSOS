-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReceivingOrbit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLocalInput
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionRelabel
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionReceivingOrbit
import Mathlib.Tactic

/-! # Colour support of the physical correction on native addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer

/-- A nonzero compensating coefficient uses one onsite quadratic word,
up to its original slot order. -/
theorem physicalT3_compensatingJet_support
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (a : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (h : (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value 2 a x ≠ 0) :
    (∀ i j, x i = x j) ∧ ∃ (w : Fin 2) (η : Option (Fin 2)) (π : Equiv.Perm (Fin 2)),
      a ∘ π = jetQuadraticWord w (η.elim JetMultiIndex.zero JetMultiIndex.unit) := by
  rw [vacuumPlanarSpatial_compensatingJet_eq_localize] at h
  change (∑ i : Fin 2 × Option (Fin 2),
    (jetLocalQuadratic p i.1 (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)
      (lastMode_compensatingJetCoefficient P i.1 i.2)).value 2 a x) ≠ 0 at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [jetLocalQuadratic, JetKernel.onsite_value] at hi
  by_cases hx : ∀ i j, x i = x j
  · have hδ : jetWordDelta (jetQuadraticWord i.1
        (i.2.elim JetMultiIndex.zero JetMultiIndex.unit)) a ≠ 0 := by
      intro hz
      exact hi (by rw [ite_eq_left hx, hz, mul_zero])
    obtain ⟨π, hπ⟩ := jetWordDelta_nonzero _ _ hδ
    exact ⟨hx, i.1, i.2, π, hπ⟩
  · exact False.elim (hi (ite_eq_right hx))

/-- The actual compensator has no two-white coefficient, even at coincident sites. -/
theorem physicalT3_compensatingJet_twoWhite_eq_zero
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (a : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (ha : ∀ i, (a i).1.val % 2 ≠ 0) :
    (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value 2 a x = 0 := by
  by_contra h
  obtain ⟨_, w, η, π, hπ⟩ := physicalT3_compensatingJet_support P p a x h
  apply ha (π 0)
  change ((a ∘ π) 0).1.val % 2 = 0
  rw [hπ]
  change (2 * w.val) % 2 = 0
  omega

/-- Six occurrences in the reference order of the binary correction.
The primitive has two slots of each colour. The sole contracted edge
joins label zero to one, and label two is the receiving slot of that
quadratic child. Labels one and two are both white. -/
@[expose] def physicalT3TwoWhiteCorrectionWord (a : Fin 6 → Pt) : Fin 6 → JetLeg × Pt :=
  fun i => ((![jetBlackLabel 0, jetWhiteLabel 0, jetWhiteLabel 1,
    jetWhiteLabel 0, jetBlackLabel 1, jetWhiteLabel 1] i, JetMultiIndex.zero), a i)

private theorem twoWhiteCorrection_reference_quadratic (j : Fin 2) :
    relabeledCorrectionOrbitOrder (receivingCorrectionRelabel 0) false 1 1 ⟨1, j⟩ =
      ![2,1] j := by
  fin_cases j <;> decide

private theorem twoWhiteCorrection_reference_quartic (j : Fin 4) :
    relabeledCorrectionOrbitOrder (receivingCorrectionRelabel 0) false 1 1 ⟨0, j⟩ =
      ![0,3,4,5] j := by
  fin_cases j <;> decide

private theorem twoWhiteCorrection_primitive_word (full : Fin 6 → JetLeg × Pt) :
    full ∘ (![0,3,4,5] : Fin 4 → Fin 6) = ![full 0, full 3, full 4, full 5] := by
  funext j
  fin_cases j <;> rfl

private theorem twoWhiteCorrection_sparse_word (full : Fin 6 → JetLeg × Pt) :
    full ∘ (![2,1] : Fin 2 → Fin 6) = ![full 2, full 1] := by
  funext j
  fin_cases j <;> rfl

/-- At the first positive order the raw correction carrier contains a
mask-compatible address joining a black primitive slot to a white
receiving slot. The physical compensator vanishes on its two-white child. -/
theorem physicalT3_twoWhiteCorrection_address [LinearOrder FieldOccurrence]
    (F : PhysicalT3PlanePrefixCutoff) (P : PhysicalDispersionSetup)
    (p : Fin 2 → ℝ × ℝ) (sites : Fin 6 → Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (test u z : ℂ) :
    let full := physicalT3TwoWhiteCorrectionWord sites
    let J := JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)
    ∃ G : PhysicalT3PlanePrefixCutoff,
      F.correction.branch ⊆ G.correction.branch ∧
      (∀ q, F.correction.internal q ⊆ G.correction.internal q) ∧
      ∃ b : BinaryBranchAddress G.correction,
        let d := b.1.val
        let ext := correctionOrbitExternal full b.1.property.2
        let word := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) b.2
        d.pairs = 1 ∧
        (d.family.words 0).length = 4 ∧ (d.family.words 1).length = 2 ∧
        binaryBranchLabels G.correction b = [0,3,4,5,2,1] ∧
        (∀ i, d.mask i (Prod.fst ∘ word i)) ∧
        (full 0).1.1.val % 2 ≠ (full 2).1.1.val % 2 ∧
        binaryBranchWeight G.correction full g K J test u z b = 0 := by
  intro full J
  have hB : (full 0).1.1.val % 2 = 0 := rfl
  have hW : (full 1).1.1.val % 2 ≠ 0 := by change (1 : ℕ) ≠ 0; decide
  obtain ⟨G, hb, hi, hBranch, hInternal⟩ :=
    physicalT3_receivingCorrectionOrbit_cutCover 0 F full hB hW
  let k : CorrectionOrbitIndex := (false, 1, 1)
  let ρ := receivingCorrectionRelabel 0
  let d := (relabeledCorrectionOrbitDatum ρ full hB hW k).val
  let D := relabeledCorrectionOrbitDatum ρ full hB hW k
  obtain ⟨v, _, hw, hl, hs⟩ := physicalT3_binaryCorrectionAddress_labels_of_order
    (correctionOrbitDegree k.1) (correctionOrbitDegree_even k.1)
    (relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2) full hB hW
    (receivingCorrectionOrbit_join 0 k)
    (relabeledCorrectionOrbitPerm ρ k.1 k.2.1 k.2.2)
    (relabeledCorrectionOrbitOrder_concat ρ k.1 k.2.1 k.2.2) G.correction (hInternal k)
  let b : BinaryBranchAddress G.correction := ⟨⟨d, hBranch k, D.property.2⟩, v⟩
  have hlabels : binaryBranchLabels G.correction b = [0,3,4,5,2,1] :=
    (binaryBranchLabels_mk G.correction d (hBranch k) D.property.1 D.property.2 v).trans
      (hl.trans (by decide))
  let ext := correctionOrbitExternal full D.property.2
  let word := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
  have mask (i : Fin 2) : d.mask i (Prod.fst ∘ word i) := by
    have hm := physicalT3_binaryQuarticCorrectionDatum_mask (correctionOrbitDegree k.1)
      (correctionOrbitDegree_even k.1) (relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2)
      (Prod.fst ∘ full) hB hW i
    have he := congrArg (fun f => Prod.fst ∘ f) (funext (hw i))
    exact he.symm ▸ hm
  have h₄ : (d.family.words 0).length = 4 := (d.length 0).trans rfl
  have h₂ : (d.family.words 1).length = 2 := (d.length 1).trans rfl
  let primitive : Fin 4 → JetLeg × Pt := ![full 0, full 3, full 4, full 5]
  have hPrim : word 0 = primitive ∘ (1 : Equiv.Perm (Fin 4)) ∘ Fin.cast h₄ := by
    funext j
    refine (hw 0 j).trans ?_
    let slot := Fin.cast h₄ j
    have hh := congrArg full (twoWhiteCorrection_reference_quartic slot)
    exact hh.trans (congrFun (twoWhiteCorrection_primitive_word full) slot)
  let Q : Fin 2 → JetLeg × Pt := ![full 2, full 1]
  have hQ : word 1 = Q ∘ (1 : Equiv.Perm (Fin 2)) ∘ Fin.cast h₂ := by
    funext j
    refine (hw 1 j).trans ?_
    let slot := Fin.cast h₂ j
    have hs := congrArg full (twoWhiteCorrection_reference_quadratic slot)
    exact hs.trans (congrFun (twoWhiteCorrection_sparse_word full) slot)
  have hJ : J.value 2 (Prod.fst ∘ Q) (Prod.snd ∘ Q) = 0 := by
    apply physicalT3_compensatingJet_twoWhite_eq_zero
    intro i
    fin_cases i
    · change (3 : ℕ) % 2 ≠ 0
      decide
    · change (1 : ℕ) % 2 ≠ 0
      decide
  refine ⟨G, hb, hi, b, D.property.1, (d.length 0).trans rfl, h₂, hlabels, mask, ?_, ?_⟩
  · change (0 : ℕ) % 2 ≠ 3 % 2
    decide
  · have hsign : (v.2.1.sign : ℂ) * d.family.wickSign =
        -(((1 : Equiv.Perm (Fin 4)).sign : ℂ) * ((1 : Equiv.Perm (Fin 2)).sign : ℂ)) := by
      refine hs.trans ?_
      change ((relabeledCorrectionOrbitPerm (receivingCorrectionRelabel 0) false 1 1).sign : ℂ) = _
      have h : (relabeledCorrectionOrbitPerm (receivingCorrectionRelabel 0) false 1 1).sign = -1 :=
        by decide
      simp [h]
    have hh := physicalT3_binaryQuarticCorrectionWeight_of_orderedChildren D.property.1
      D.property.2 v d.mask g (Prod.fst ∘ ext) (Prod.snd ∘ ext) 0 1 (by decide)
      h₄ h₂ mask primitive Q 1 1 hPrim hQ hsign K J test u z
    change binaryBranchWeight G.correction full g K J test u z b = _ at hh
    simpa only [hJ, mul_zero, zero_mul, neg_zero, zero_div] using hh

end TiltedIsing.Impl.RG.Packet3
