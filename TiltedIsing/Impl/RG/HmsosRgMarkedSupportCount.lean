-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedRateData
public import TiltedIsing.Impl.RG.RGMarkedRootSums
public import TiltedIsing.Impl.RG.RGMarkedFatUnionLemma
public import TiltedIsing.Impl.RG.HmsosRgUnrestrictedActivity

import Mathlib.Tactic

/-!
# The count of the supports of the fat allocation for the HMSOS family

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]; Definition 4.4 [`def:rg-witness`]. For `β` above the marked threshold, the number of
patterns of size `m` through `x` with nonzero fat allocation is at most
`exp((ε_rec + δ(log(1458/δ) + 2)) m)`, with `ε_rec = hmsosRgSixClassRecordEpsilon`: combine
`rgMarkedFatSupports_ncard_le` with the damped root sum of the fat-supported patterns (the
unrestricted activity estimate applied to the indicator weights `e^{E_f |P|} 1_{c^f(P) ≠ 0}`), the
thin root sum (`rgThinRootSum_le`) and the witness count (`rgWitnessCard_le`).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

/-- The damped root sum of the fat-supported patterns, at damping `ζ - E_f`
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem hmsosRg_fatRootSum_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori) (W : RGTorusPattern T)
    (hWsize : historyBudget β ≤ (rgTorusPatternSize W : ℝ))
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    attachedRootSum rgTorusPatternSupport rgTorusPatternSize
      (fun P => (hmsosRgAdmissible K hK).torusFatEnvelope β () T hT P ≠ 0)
      (hmsosRgMarkedDamping K hK β -
        ((hmsosRgAdmissible K hK).epsilon β +
          (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ))) v ≤
      hmsosRgMarkedActivityMajorant K hK β := by
  classical
  let D := hmsosRgAdmissible K hK
  let ζ := hmsosRgMarkedDamping K hK β
  let Ef := D.epsilon β + D.shapeConstant / (T.scale : ℝ)
  let A := D.c₀ * Real.rpow β (2 / 5)
  let cf := D.torusFatEnvelope β () T hT
  let cf' : RGTorusPattern T → ℝ := fun P =>
    if cf P ≠ 0 then Real.exp (Ef * (rgTorusPatternSize P : ℝ)) else 0
  have hgood := hmsosRgMarkedThreshold_spec K hK β hcut
  have hrate := hmsosRg_rateData K hK β hβ hcut T hT W hWsize
  rcases hgood with ⟨_, hBexp, hζpos, hζ1, hthinHalf, hthinA, htail, hinv, hrateNonneg, haNonneg, herr⟩
  have hβpos : 0 < β := D.beta_positive β hβ
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hfatBudget : D.fatSize β = historyBudget β := by
    simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hEf : 0 ≤ Ef := by
    have h1 := (D.epsilon_pos β hβ).le
    have h2 : 0 ≤ D.shapeConstant / (T.scale : ℝ) :=
      div_nonneg D.shapeConstant_pos.le (Nat.cast_nonneg _)
    exact add_nonneg h1 h2
  have hBpos : 0 < historyBudget β := by unfold historyBudget; positivity
  have hact := unrestrictedTorusRootActivity_le_of_envelopeBounds v (fun _ => (0 : ℝ)) cf'
    A (historyBudget β) D.C₀ Ef ζ D.C₀_pos.le hBpos.le hEf hζpos hζ1 hrate.1
    hthinHalf hthinA
    (fun P => Real.exp_nonneg _)
    (fun P => by
      dsimp only [cf']
      split_ifs
      · exact le_rfl
      · exact Real.exp_nonneg _)
    (fun P hP => by
      have hcfP : cf P ≠ 0 := by
        by_contra h
        exact hP (by simp [cf', h])
      have hfat := D.torus_fat_envelope_support β hβ () hξ T hT P hcfP
      have := D.torus_fat_size β hβ () hξ T hT P hfat
      rw [hfatBudget] at this
      exact this)
    (fun m => by
      have h0 : ((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
          v ∈ rgTorusPatternSupport P ∧ (fun _ => (0 : ℝ)) P ≠ 0 ∧
            rgTorusPatternSize P = m)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro P hP
        have := (Finset.mem_filter.mp hP).2.2.1
        exact this rfl
      rw [h0]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact pow_nonneg D.C₀_pos.le m)
    (fun m => by
      have hsub : ((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
          v ∈ rgTorusPatternSupport P ∧ cf' P ≠ 0 ∧ rgTorusPatternSize P = m) :
            Set (RGTorusPattern T)) ⊆
          rgTorusRootedPatterns T v m (D.torusFat β () T hT) := by
        intro P hP
        obtain ⟨-, hP2⟩ := Finset.mem_filter.mp hP
        have hcfP : cf P ≠ 0 := by
          by_contra h
          exact hP2.2.1 (by simp [cf', h])
        exact ⟨hP2.2.2, D.torus_fat_envelope_support β hβ () hξ T hT P hcfP, hP2.1⟩
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hc
      have hc' : (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
          v ∈ rgTorusPatternSupport P ∧ cf' P ≠ 0 ∧ rgTorusPatternSize P = m)).card : ℝ) ≤
          ((rgTorusRootedPatterns T v m (D.torusFat β () T hT)).ncard : ℝ) := by exact_mod_cast hc
      exact hc'.trans (D.torus_fat_root_count β hβ () hξ T hT v m))
  have hmaj : 2 * Real.exp (-A / 3) + 4 * ζ⁻¹ * Real.exp (-ζ * historyBudget β / 2) ≤
      hmsosRgMarkedActivityMajorant K hK β := by
    have ht : ζ⁻¹ * Real.exp (-ζ * historyBudget β / 2) ≤
        Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β) / 2) := by
      simpa [hfatBudget] using htail
    have haEq : hmsosRgMarkedActivityMajorant K hK β =
        4 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
        4 * Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β) / 2) := by
      simp [hmsosRgMarkedActivityMajorant, D, hmsosRgAdmissible, hmsosRgAssemble]
      ring
    rw [haEq]
    have hpos := Real.exp_nonneg (-A / 3)
    have h4 := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4)
    have hAeq : -A / 3 = -(D.c₀ * Real.rpow β (2 / 5)) / 3 := rfl
    rw [hAeq] at hpos ⊢
    nlinarith
  have hsum : attachedRootSum rgTorusPatternSupport rgTorusPatternSize
      (fun P => cf P ≠ 0) (ζ - Ef) v =
      unrestrictedTorusRootActivity v (fun _ => (0 : ℝ)) cf' A ζ := by
    unfold attachedRootSum unrestrictedTorusRootActivity
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro P _
    by_cases h1 : cf P ≠ 0
    · by_cases h2 : v ∈ rgTorusPatternSupport P
      · simp only [h1, h2, cf', ne_eq, not_false_eq_true, and_self, if_true, zero_mul, zero_add]
        rw [← Real.exp_add]
        congr 1
        ring
      · simp [h2]
    · simp [h1, cf']
  rw [hsum]
  exact hact.trans hmaj

/-- The count of the patterns of size `m` through `x` with nonzero fat allocation, for the HMSOS
family above the marked threshold (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem hmsosRg_fatSupports_ncard_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((rgTorusRootedPatterns T x m (fun P => rgMarkedFatPart
      ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
      ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
      (hmsosRgSixClassWitnessFamily K hK β T hT) x s δ P.1 ≠ 0)).ncard : ℝ) ≤
      Real.exp ((hmsosRgSixClassRecordEpsilon K hK β + δ * (Real.log (1458 / δ) + 2)) *
        (m : ℝ)) := by
  classical
  let D := hmsosRgAdmissible K hK
  let ct := D.torusThinEnvelope β () T hT
  let cf := D.torusFatEnvelope β () T hT
  let marked := hmsosRgSixClassWitnessFamily K hK β T hT
  by_cases hne : (rgTorusRootedPatterns T x m
      (fun P => rgMarkedFatPart ct cf marked x s δ P.1 ≠ 0)).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp only [Set.ncard_empty, Nat.cast_zero]
    exact Real.exp_nonneg _
  obtain ⟨P, hPm, hPne, hPx⟩ := hne
  obtain ⟨W, C, G, hWm, hWx, hWs, hWU, hCfam, hGC, hGmass, hGt, hFf⟩ :=
    rgMarkedFatPart_ne_zero ct cf marked x s δ P.1 hPne
  have hWsize := hmsosRgSixClassWitnessFamily_size K hK β T hT W hWm
  have hP1 : P.1.card = m := hPm
  have hWm' : rgTorusPatternSize W ≤ m := hP1 ▸ Finset.card_le_card hWU
  have hgood := hmsosRgMarkedThreshold_spec K hK β hcut
  have hrate := hmsosRg_rateData K hK β hβ hcut T hT W hWsize
  rcases hgood with ⟨_, hBexp, hζpos, hζ1, hthinHalf, hthinA, htail, hinv, hrateNonneg,
    haNonneg, herr⟩
  have hBm : historyBudget β ≤ (m : ℝ) := hWsize.trans (by exact_mod_cast hWm')
  have hβpos : 0 < β := D.beta_positive β hβ
  have hEf : 0 ≤ D.epsilon β + D.shapeConstant / (T.scale : ℝ) :=
    add_nonneg (D.epsilon_pos β hβ).le (div_nonneg D.shapeConstant_pos.le (Nat.cast_nonneg _))
  let E := hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c
      hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β + D.shapeConstant / (T.scale : ℝ)
  have hE : 0 ≤ E := by
    dsimp only [E]
    have hr : 0 ≤ hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      unfold hmsosRgSixClassCountRate
      split_ifs <;> first | exact Real.log_nonneg (by norm_num) | exact abs_nonneg _
    exact add_nonneg hr (div_nonneg D.shapeConstant_pos.le (Nat.cast_nonneg _))
  have hcount : ∀ k : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        x ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
          rgTorusPatternSize W = k)).card : ℝ) ≤ Real.exp (E * k) := by
    intro k
    let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧ rgTorusPatternSize W = k)
    have hsub : (F : Set (RGTorusPattern T)) ⊆
        rgTorusRootedPatterns T x k (fun P => P ∈ marked) := by
      intro P hP
      rcases (Finset.mem_filter.mp hP).2 with ⟨hrootP, hmarkP, hsizeP⟩
      exact ⟨hsizeP, hmarkP, hrootP⟩
    have hcard := Set.ncard_le_ncard hsub
      (Set.toFinite (rgTorusRootedPatterns T x k (fun P => P ∈ marked)))
    rw [Set.ncard_coe_finset] at hcard
    have hcast : (F.card : ℝ) ≤
        (rgTorusRootedPatterns T x k (fun P => P ∈ marked)).ncard := by exact_mod_cast hcard
    have hbase := (hmsosRgSixClassRecordCountData K hK).rooted_count β hβ T hT x k
    have hbase' :
        ((rgTorusRootedPatterns T x k (fun P =>
          P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
        Real.exp (E * k) := by
      simpa [E] using hbase
    exact hcast.trans hbase'
  have hNW := rgWitnessCard_le marked x m (historyBudget β) E hE hBexp hBm hcount
  have hmain := rgMarkedFatSupports_ncard_le ct cf marked x s δ m
    (hmsosRgMarkedDamping K hK β -
      (D.epsilon β + D.shapeConstant / (T.scale : ℝ))) (Real.log (1458 / δ))
    (hmsosRgMarkedActivityMajorant K hK β) δ
    (Real.exp ((E + 2 * (Real.log (historyBudget β) / historyBudget β)) * (m : ℝ)))
    (by linarith [hrate.1]) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)) haNonneg
    hδ.le
    (fun v => hmsosRg_fatRootSum_le K hK β hβ hcut T hT W hWsize v)
    (fun v => rgThinRootSum_le v (fun P => ct P ≠ 0) δ hδ hδ1 (fun k =>
      hmsosRgSixClassRecord_allRootedCount T (hmsosRgShapePeriods T hT).1
        (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2
        (hmsosRgShapePeriods_lattice T hT) v k |> fun h => by
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) h
          intro Q hQ
          simpa using hQ))
    hNW
  refine hmain.trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ((E + 2 * (Real.log (historyBudget β) / historyBudget β)) +
      (hmsosRgMarkedDamping K hK β - (D.epsilon β + D.shapeConstant / (T.scale : ℝ))) +
      2 * hmsosRgMarkedActivityMajorant K hK β) * (m : ℝ) ≤
      hmsosRgSixClassRecordEpsilon K hK β * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [hrate.2, hEf]) (Nat.cast_nonneg m)
  nlinarith [h1]

end
end TiltedIsing.Impl.RG
end
