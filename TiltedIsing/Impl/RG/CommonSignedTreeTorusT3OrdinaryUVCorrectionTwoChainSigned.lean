-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainReadback
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainWeight
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainVertex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainRows
import Mathlib.Tactic

/-! # The signed two-link chain on a common physical cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

private theorem whiteTwoCompensator_wordLength (k : WhiteTwoCompensatorOrder)
    (leg : Fin 8 → JetLeg)
    (hB : ∀ j : Fin 8, j.val < 2 → (leg j).1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (leg j).1.val % 2 ≠ 0)
    (i : Fin 3) :
    let d := (physicalT3WhiteTwoCompensatorDatum k leg hB hW).val
    (d.family.words i).length = whiteTwoCompensatorDegree k.1 k.2.1 i + 2 := by
  intro d
  exact d.length i

private theorem whiteTwoCompensator_childLength (k : WhiteTwoCompensatorOrder)
    (i : Fin 3) :
    whiteTwoCompensatorDegree k.1 k.2.1 i + 2 =
      if i = (whiteTwoCompensatorChildRole k.1 k.2.1).symm 0 then 4 else 2 := by
  let role := whiteTwoCompensatorChildRole k.1 k.2.1
  change (if role i = 0 then 2 else 0) + 2 = if i = role.symm 0 then 4 else 2
  by_cases hi : i = role.symm 0
  · simp [hi]
  · simp [show role i ≠ 0 from fun h => hi (role.eq_symm_apply.mpr h), hi]

/-- Evaluate the native production address on the four original
receiving slots with the prescribed upper test. -/
@[expose] noncomputable def WhiteTwoCompensatorBranchAddress.weight
    {F : PhysicalT3PlaneShellCutoff} (b : WhiteTwoCompensatorBranchAddress F)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : SourceWord → Raw)
    (full : Fin 8 → JetLeg × Pt) (test : ℂ) : ℂ :=
  let d := b.1.val
  let ext (i : Fin d.external) := full (Fin.natAdd 4 (Fin.cast b.1.property.2 i))
  test * physicalT3ProductionVertexWeight d.mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) b.2

/-- All labelled orders of the two-link white chain occur on a common
enlargement of the physical cut. The 576 distinct native addresses sum
to the signed reciprocal chain term at the same upper test. -/
theorem physicalT3_whiteTwoCompensatorOrbit_sum_on_cut
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlanePrefixCutoff) (full : Fin 8 → JetLeg × Pt)
    (hB : ∀ j : Fin 8, j.val < 2 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (full j).1.1.val % 2 ≠ 0)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p) (test u z : ℂ) :
    let D (k : WhiteTwoCompensatorOrder) :=
      physicalT3WhiteTwoCompensatorDatum k (Prod.fst ∘ full) hB hW
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let P₀ : Fin 4 → JetLeg × Pt := full ∘ whiteTwoCompensatorBase ∘ Fin.castAdd 4
    let Q₁ : Fin 2 → JetLeg × Pt := full ∘ whiteTwoCompensatorBase ∘ Fin.natAdd 4 ∘ Fin.castAdd 2
    let Q₂ : Fin 2 → JetLeg × Pt := full ∘ whiteTwoCompensatorBase ∘ Fin.natAdd 4 ∘ Fin.natAdd 2
    let U : SourceWord → Raw := fun _ m b x =>
      (if m = 4 then u * P m b x else 0) + (if m = 2 then z * J.value m b x else 0)
    let X := g (full 0) (full 2) * g (full 1) (full 3) *
      P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀) *
      J.value 2 (Prod.fst ∘ Q₁) (Prod.snd ∘ Q₁) *
      J.value 2 (Prod.fst ∘ Q₂) (Prod.snd ∘ Q₂) * test
    ∃ G : PhysicalT3PlanePrefixCutoff,
      F.correction.branch ⊆ G.correction.branch ∧
      (∀ q, F.correction.internal q ⊆ G.correction.internal q) ∧
      ∃ f : WhiteTwoCompensatorOrder ↪ WhiteTwoCompensatorBranchAddress G.correction,
        (∀ k, (f k).1.val = (D k).val ∧ (f k).Labels k ∧
          (f k).weight g U full test = u * z^2 * (X/576)) ∧
        (∑ k, (f k).weight g U full test) = u * z^2 * X := by
  intro D P P₀ Q₁ Q₂ U X
  obtain ⟨G,hBr,hInt,hD,hZ⟩ := physicalT3_whiteTwoCompensator_cutCover F full hB hW
  refine ⟨G,hBr,hInt,?_⟩
  have H (k : WhiteTwoCompensatorOrder) :
      ∃ b : WhiteTwoCompensatorBranchAddress G.correction,
        b.1.val = (D k).val ∧ b.Labels k ∧
          b.weight g U full test = u * z^2 * (X/576) := by
    let d := (D k).val
    let ext (i : Fin d.external) := full (Fin.natAdd 4 (Fin.cast (D k).property.2 i))
    have hq : d.pairs = 2 := (D k).property.1
    have hn : d.external = 4 := (D k).property.2
    obtain ⟨hm, e, hword, howner, hblack, hwhite, hrecv⟩ :=
      whiteTwoCompensator_labelData k (Prod.fst ∘ full) hB hW
    obtain ⟨σ,τ,π,hσ,hτ,hπ⟩ := quarticCorrectionLabelBlocks hq hn e hblack hwhite hrecv
    have hlabels (i : Fin (d.pairs+d.pairs)) : (e (Fin.castAdd d.external i)).val < 4 := by
      refine Fin.addCases (m := d.pairs) (n := d.pairs) ?_ ?_ i
      · intro j
        have hb : (Fin.castAdd 4 (Fin.castAdd 2 (σ j))).val < 4 :=
          (σ j).isLt.trans (by decide)
        exact (congrArg (fun l : Fin 8 => l.val) (hσ j)).symm ▸ hb
      · intro j
        have hw : (Fin.castAdd 4 (Fin.natAdd 2 (τ j))).val < 4 := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          have := (τ j).isLt
          omega
        exact (congrArg (fun l : Fin 8 => l.val) (hτ j)).symm ▸ hw
    have hlen := whiteTwoCompensator_wordLength k (Prod.fst ∘ full) hB hW
    have htag (i : Fin 3) := (hlen i).trans (whiteTwoCompensator_childLength k i)
    have hc := physicalT3_whiteTwoCompensator_concat_of_words d.family e k hlen hword
    obtain ⟨v, _, hvπ, hvW, hvF⟩ :=
      physicalT3_whiteTwoCompensatorVertex_of_labels hq hn d.family k e σ τ π
        howner hσ hτ hπ htag hc G.correction full g (hZ k e hlabels)
    obtain ⟨hmask, hw⟩ : (∀ i, d.mask i
        (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i)) ∧
        ∀ i j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
          full (whiteTwoCompensatorOrderedSlots k ⟨i, Fin.cast (hlen i) j⟩) := by
      have hy (i : Fin 3) (j : Fin (d.family.words i).length) :=
        (hvW i j).trans (congrArg full (hword i j))
      refine ⟨fun i => ?_, hy⟩
      have he := congrArg (fun f => Prod.fst ∘ f) (funext (hy i))
      exact he.symm ▸ hm i
    let b : WhiteTwoCompensatorBranchAddress G.correction :=
      ⟨⟨d, hD k, hn⟩, v⟩
    refine ⟨b, rfl, ?_, ?_⟩
    · exact ⟨e, σ, τ, howner, hσ, hτ, hvπ.symm ▸ hπ, hc⟩
    · have hF : physicalT3PlaneVertexFactor g v =
          ((k.2.2.1.sign : ℂ) * (k.2.2.2.1.sign : ℂ) * (k.2.2.2.2.sign : ℂ)) *
            (g (full 0) (full 2) * g (full 1) (full 3)) / 576 := by
        rw [hvF, physicalT3_whiteTwoCompensatorOrder_sign]
      exact physicalT3_whiteTwoCompensatorWeight_of_words v d.mask k full ext hlen hw hmask g hF
        K J test u z
  choose f hf using H
  have hinj : Function.Injective f := by
    intro k l h
    obtain ⟨hl, hll, _⟩ := hf l
    rw [← h] at hl hll
    exact (f k).labels_unique k l (Prod.fst ∘ full) hB hW
      (hf k).1 hl (hf k).2.1 hll
  refine ⟨⟨f,hinj⟩, hf, ?_⟩
  change (∑ k, (f k).weight g U full test) = _
  simp_rw [fun k => (hf k).2.2]
  rw [Finset.sum_const, Finset.card_univ, physicalT3_whiteTwoCompensatorOrder_card]
  norm_num [Nat.factorial]
  ring

end TiltedIsing.Impl.RG.Packet3
