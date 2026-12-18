-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClassRecord
public import TiltedIsing.Impl.RG.RGMarkedLabels
public import TiltedIsing.Impl.RG.HmsosRgUnrestrictedActivity

import Mathlib.Tactic

/-!
# The enhanced insertion budget on the RG carrier for the HMSOS family

Eq. (4.11) [`eq:marked-collection-budget`]. For the six-class witness family and the canonical
coefficients, the enhanced absolute insertion
`∑_W ∑_C ∏_{P ∈ C} (c^t(P) e^{A|P|/2} + c^f(P)) ≤ e^{ε |U|}`, over all patterns of the quotient
torus (not only those in a periodic reference). The proof is that of
`hmsosRgSixClassRecord_tailOverlap` with the enhanced weights `g` in place of `q = c^t + c^f`
(the root activity of `g`, the unrestricted inner bound and the witness count are those of that
proof; the bound `ζ + 2a + E + 2 log B / B ≤ ε` is the displayed `hfinal`).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

local instance instDecidableEqEnhBudgetPattern (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _
local instance instDecidableEqEnhBudgetPatternFamily (T : RGTorusShape) :
    DecidableEq (Finset (RGTorusPattern T)) := Classical.decEq _

/-- The enhanced insertion budget for a nonempty outer sum (eq. (4.11) [`eq:marked-collection-budget`]). -/
theorem hmsosRg_enhancedBudget_of_witness
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (hgood : hmsosRgMarkedGood K hK β)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T))
    (W : RGTorusPattern T)
    (hW : W ∈ hmsosRgSixClassWitnessFamily K hK β T hT)
    (hWroot : root ∈ rgTorusPatternSupport W)
    (hWs : s ≤ rgTorusPatternSize W)
    (hWU : W.1 ⊆ U)
 :
    (∑ W' ∈ rgOuterWitnesses (hmsosRgSixClassWitnessFamily K hK β T hT) root s U,
      ∑ C ∈ rgInnerCollections W' U,
        ∏ P ∈ C, ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT P *
          Real.exp (((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) *
            (rgTorusPatternSize P : ℝ) / 2) +
          (hmsosRgAdmissible K hK).torusFatEnvelope β () T hT P)) ≤
      Real.exp (hmsosRgSixClassRecordEpsilon K hK β * (U.card : ℝ)) := by
  classical
  let D := hmsosRgAdmissible K hK
  let marked := hmsosRgSixClassWitnessFamily K hK β T hT
  let A := D.c₀ * Real.rpow β (2 / 5)
  let ζ := hmsosRgMarkedDamping K hK β
  let ct := D.torusThinEnvelope β () T hT
  let cf := D.torusFatEnvelope β () T hT
  let g : RGTorusPattern T → ℝ := fun P =>
    ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P
  rcases hgood with ⟨_, hBexp, hζpos, hζ1, hthinHalf, hthinA, htail,
    hinv, hrateNonneg, haNonneg, herr⟩
  have hβpos : 0 < β := D.beta_positive β hβ
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hfatBudget : D.fatSize β = historyBudget β := by
    simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg D.c₀_pos.le (Real.rpow_nonneg hβpos.le _)
  have hWsize := hmsosRgSixClassWitnessFamily_size K hK β T hT W hW
  have hcorr := hmsosRgSixClassRecord_shapeEntropy_le K hK β hβ T hT W hWsize
  have hcorr' : D.shapeConstant / (T.scale : ℝ) ≤
      D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
        Real.sqrt (historyBudget β) := by simpa [D] using hcorr
  have hEρ : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
      hmsosRgMarkedRate K hK β := by
    change D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
      D.epsilon β + D.shapeConstant * Real.sqrt
        (hmsosRgMarkedSizeConstant K hK) / Real.sqrt (historyBudget β)
    nlinarith [hcorr']
  have hεζ : 4 * (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ≤ ζ := by
    calc
      4 * (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ≤
          4 * hmsosRgMarkedRate K hK β :=
        mul_le_mul_of_nonneg_left hEρ (by norm_num)
      _ ≤ 4 * hmsosRgMarkedRate K hK β +
          (Real.sqrt (historyBudget β))⁻¹ :=
        le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = ζ := by simp [ζ, hmsosRgMarkedDamping, markedDamping,
        hmsosRgMarkedRate]
  have hactivity (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      unrestrictedTorusRootActivity v ct cf A ζ ≤
        hmsosRgMarkedActivityMajorant K hK β := by
    have hact := hmsosRgUnrestrictedRootActivity_le K hK β hβ T hT v ζ
      hζpos hζ1 hεζ hthinHalf hthinA
    have hact' : unrestrictedTorusRootActivity v ct cf A ζ ≤
        2 * Real.exp (-A / 3) +
          4 * ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) := by
      simpa [unrestrictedTorusRootActivity, A, ζ, ct, cf] using hact
    have htail' : ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) ≤
        Real.sqrt (historyBudget β) *
          Real.exp (-Real.sqrt (historyBudget β) / 2) := by
      simpa [hfatBudget] using htail
    have hmajorant : 2 * Real.exp (-A / 3) +
        4 * ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) ≤
        hmsosRgMarkedActivityMajorant K hK β := by
      have hthinEq : 2 * Real.exp (-A / 3) =
          2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) := by
        apply congrArg (fun z : ℝ => 2 * Real.exp z)
        dsimp [A]
      rw [hthinEq]
      have ht := mul_le_mul_of_nonneg_left htail'
        (by norm_num : (0 : ℝ) ≤ 4)
      have haEq : hmsosRgMarkedActivityMajorant K hK β =
          4 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
          4 * Real.sqrt (historyBudget β) *
            Real.exp (-Real.sqrt (historyBudget β) / 2) := by
        simp [hmsosRgMarkedActivityMajorant, D, hmsosRgAdmissible,
          hmsosRgAssemble, hfatBudget] <;> ring
      rw [haEq]
      calc
        2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) =
          2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * (ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2)) := by ring
        _ ≤ 2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * (Real.sqrt (historyBudget β) *
              Real.exp (-Real.sqrt (historyBudget β) / 2)) :=
          add_le_add le_rfl ht
        _ ≤ 4 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * (Real.sqrt (historyBudget β) *
              Real.exp (-Real.sqrt (historyBudget β) / 2)) := by
          have hpos := Real.exp_nonneg (-(D.c₀ * Real.rpow β (2 / 5)) / 3)
          nlinarith
        _ = 4 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * Real.sqrt (historyBudget β) *
              Real.exp (-Real.sqrt (historyBudget β) / 2) := by ring
    exact hact'.trans hmajorant
  have hgnonneg (P : RGTorusPattern T) : 0 ≤ g P := by
    dsimp [g, ct, cf]
    exact add_nonneg (mul_nonneg
      (D.torus_envelopes_nonneg β hβ () hξ T hT P).1 (Real.exp_nonneg _))
      (D.torus_envelopes_nonneg β hβ () hξ T hT P).2
  have hrootActivity : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤
          hmsosRgMarkedActivityMajorant K hK β := by
    intro v
    simpa [unrestrictedTorusRootActivity, g, ct, cf, A, ζ] using hactivity v
  let E := hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c
      hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β + D.shapeConstant / (T.scale : ℝ)
  have hE : 0 ≤ E := by
    dsimp [E]
    have hrate : 0 ≤ hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      unfold hmsosRgSixClassCountRate
      split_ifs <;> first | exact Real.log_nonneg (by norm_num) | exact abs_nonneg _
    exact add_nonneg hrate (div_nonneg D.shapeConstant_pos.le
      (Nat.cast_nonneg _))
  have hcount : ∀ m : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
          rgTorusPatternSize W = m)).card : ℝ) ≤ Real.exp (E * m) := by
    intro m
    let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
      root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧ rgTorusPatternSize W = m)
    have hsub : (F : Set (RGTorusPattern T)) ⊆
        rgTorusRootedPatterns T root m (fun P => P ∈ marked) := by
      intro P hP
      rcases (Finset.mem_filter.mp hP).2 with ⟨hrootP, hmarkP, hsizeP⟩
      change rgTorusPatternSize P = m ∧ P ∈ marked ∧
        root ∈ rgTorusPatternSupport P
      exact ⟨hsizeP, hmarkP, hrootP⟩
    have hcard := Set.ncard_le_ncard hsub
      (Set.toFinite (rgTorusRootedPatterns T root m (fun P => P ∈ marked)))
    rw [Set.ncard_coe_finset] at hcard
    have hcast : (F.card : ℝ) ≤
        (rgTorusRootedPatterns T root m (fun P => P ∈ marked)).ncard := by exact_mod_cast hcard
    have hbase := (hmsosRgSixClassRecordCountData K hK).rooted_count β hβ T hT root m
    have hbase' :
        ((rgTorusRootedPatterns T root m (fun P =>
          P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
        Real.exp (E * m) := by
      simpa [E] using hbase
    exact hcast.trans hbase'
  have hBexp' : Real.exp 1 ≤ historyBudget β := hBexp
  have hBU : historyBudget β ≤ (U.card : ℝ) := by
    have h2 : rgTorusPatternSize W ≤ U.card := Finset.card_le_card hWU
    exact hWsize.trans (by exact_mod_cast h2)
  have hrootActivity' : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤
          hmsosRgMarkedActivityMajorant K hK β := hrootActivity
  have houter := rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCount
    g g marked root s U (historyBudget β) E ζ
    (hmsosRgMarkedActivityMajorant K hK β)
    hζpos.le haNonneg hE hBexp' hBU hgnonneg hgnonneg (fun P => le_rfl) hrootActivity' hcount
  have hlog : 0 ≤ Real.log (historyBudget β) / historyBudget β := by
    have hBpos : 0 < historyBudget β := by unfold historyBudget; positivity
    apply div_nonneg
    · apply Real.log_nonneg
      have hBone : 1 ≤ historyBudget β := by
        calc
          (1 : ℝ) ≤ 2 := by norm_num
          _ ≤ Real.exp 1 := Real.exp_one_gt_two.le
          _ ≤ historyBudget β := hBexp
      exact hBone
    · exact hBpos.le
  have hbasebound : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
      (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
      2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedEpsilon K hK β := by
    have hh : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedCollectionError K hK β +
        Real.log (historyBudget β) / historyBudget β := by
      rw [hfatBudget] at *
      change 4 * hmsosRgMarkedRate K hK β +
        (Real.sqrt (historyBudget β))⁻¹ +
        2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
        markedCollectionError (hmsosRgMarkedRate K hK)
        (hmsosRgMarkedActivityMajorant K hK) β +
          Real.log (historyBudget β) / historyBudget β +
          Real.log (historyBudget β) / historyBudget β
      dsimp [markedCollectionError, markedDamping]
      nlinarith [hEρ]
    have herr' : 0 ≤ hmsosRgMarkedCollectionError K hK β := herr
    rw [hmsosRgMarkedEpsilon, if_pos hcut, abs_of_nonneg herr']
    exact hh.trans (le_add_of_nonneg_right
      (inv_nonneg.mpr (Real.sqrt_nonneg (historyBudget β))))
  have hfinal : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
      E + 2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgSixClassRecordEpsilon K hK β := by
    have hfatErr := hmsosRgSixClassRecordFatError_nonneg β hβpos
    have hh : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β + E +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedEpsilon K hK β +
        hmsosRgSixClassCountRate
          (hmsosRgSixClassRecordCountData K hK).C
          (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
          (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      dsimp [E]
      have heps : 0 ≤ D.epsilon β := (D.epsilon_pos β hβ).le
      have hbaseNoEps : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
          D.shapeConstant / (T.scale : ℝ) +
          2 * (Real.log (historyBudget β) / historyBudget β) ≤
          hmsosRgMarkedEpsilon K hK β := by
        nlinarith [hbasebound, heps]
      nlinarith [hbaseNoEps]
    rw [hmsosRgSixClassRecordEpsilon, if_neg (not_lt_of_ge hcut)]
    nlinarith [hh, hfatErr]
  have houter' : (∑ W' ∈ rgOuterWitnesses marked root s U, ∑ C ∈ rgInnerCollections W' U,
        ∏ P ∈ C, g P) ≤
        Real.exp ((ζ + 2 * hmsosRgMarkedActivityMajorant K hK β + E +
          2 * (Real.log (historyBudget β) / historyBudget β)) * (U.card : ℝ)) := by
    unfold rgOuterWitnesses rgInnerCollections
    convert houter using 2
  refine (houter'.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hfinal (Nat.cast_nonneg _)))).trans_eq' ?_
  rfl

end
end TiltedIsing.Impl.RG
end
