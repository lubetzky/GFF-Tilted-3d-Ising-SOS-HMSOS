-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusFullFatGeometry
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarCounts
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarTranslation
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusRootedCharts

/-! # Rooted entropy for the complete lift-first torus envelope -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)

private theorem smallLiftFirst_count
    {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ)) (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
    (z : HexVertex) (hz : quotientHex (diagonalLattice n a b) z = rgQuotientVertexEquiv hΛ root) :
    let A := rgTorusRootedPatterns T root m (fun P =>
      IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val) ∧
        (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn false β β L hL R hR T hΛ P).toReal ≠ 0)
    let B := rgPlanarRootedPatterns z m (fun P => interfaceRgPlanarEnvelopeLiftFirst U false β β L R P ≠ 0)
    B.Finite → A.ncard ≤ B.ncard := by
  intro A B hB
  have choose (P : A) := interfaceRgLiftFirstGeometricLift_reanchor K hK hn T hΛ P.val
    P.property.2.1.1 P.property.2.2 z hz
  have read (P : A) : (choose P).choose ∈ B := by
    let S := (choose P).choose
    have hS := (choose P).choose_spec
    have hnon := P.property.2.1.2
    unfold interfaceRgTorusFullEnvelopeLiftFirst at hnon
    rw [dite_eq_left P.property.2.1.1] at hnon
    refine ⟨hS.2.2.1.trans P.property.1, ?_, hS.1⟩
    intro he
    apply hnon
    rw [interfaceRgPlanarEnvelopeLiftFirst_translation U false β β L R _ S hS.2.1,
      he, ENNReal.toReal_zero]
  let f (P : A) : B := ⟨(choose P).choose, read P⟩
  have hf : Function.Injective f := by
    intro P Q eq
    have he := congrArg (fun x : B => (hmsosRgPlanarEdges x.val).image (projectPeriodicTile n a b)) eq
    have he' : hmsosRgPattern T n a b hΛ P.val.val = hmsosRgPattern T n a b hΛ Q.val.val :=
      (choose P).choose_spec.2.2.2.symm.trans (he.trans (choose Q).choose_spec.2.2.2)
    exact Subtype.ext (Subtype.ext (hmsosRgPattern_injective T n a b hΛ he'))
  letI : Finite B := hB
  rw [← Nat.card_coe_set_eq A, ← Nat.card_coe_set_eq B]
  exact Nat.card_le_card_of_injective f hf

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The complete fat-envelope carrier has one vanishing rooted entropy rate
-- on compact slope ranges, including both planar and native torus branches.
theorem interfaceRgTorusFullFatEnvelopeLiftFirst_rootedCount :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ)),
        ((a : ℝ) / n, (b : ℝ) / n) ∈ K →
        ∀ (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
          (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
          (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
          let Q := rgTorusRootedPatterns T root m (fun P =>
            (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn false β β _ hL _ hR T hΛ P).toReal ≠ 0)
          (Q.ncard : ℝ) ≤ Real.exp (η β * (m : ℝ)) := by
  obtain ⟨η₀, hη₀, h₀⟩ := interfaceRgPlanarFatEnvelopeLiftFirst_rootedCount U
  obtain ⟨η₁, hη₁, h₁⟩ := interfaceRgTorusExtendableFatEnvelopeLiftFirst_rootedCount U K hK
  obtain ⟨_, _, hg⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_geometry U K hK
  have hB : Tendsto interfaceHistoryBudget atTop atTop := by
    unfold interfaceHistoryBudget
    exact historyBudget_tendsto_atTop.const_mul_atTop (by norm_num)
  have hcorr : Tendsto (fun β => Real.log 2 / interfaceHistoryBudget β) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hB).const_mul (Real.log 2))
  refine ⟨fun β => max (η₀ β) (η₁ β) + Real.log 2 / interfaceHistoryBudget β,
    by simpa only [max_self, zero_add] using (hη₀.max hη₁).add hcorr, ?_⟩
  filter_upwards [h₀, h₁, hg, eventually_gt_atTop (0 : ℝ)] with β hb₀ hb₁ hg hβ
  intro n a b hn hSl hL hR T hshape hΛ root m Q
  by_cases hm : interfaceHistoryBudget β ≤ (m : ℝ)
  · let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
    let R := historyRadius β
    let E := interfaceRgTorusFullEnvelopeLiftFirst U K hK hn false β β L hL R hR T hΛ
    let A := rgTorusRootedPatterns T root m (fun P =>
      IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val) ∧ (E P).toReal ≠ 0)
    let B := rgTorusRootedPatterns T root m (fun P =>
      (interfaceRgTorusExtendableEnvelopeLiftFirst U (by omega : 3 ≤ (n : ℕ))
        false β β L hL R hR T hΛ P).toReal ≠ 0)
    have hsub : Q ⊆ A ∪ B := by
      intro P hP
      by_cases hs : IsSmallCanonicalPattern K hK (hmsosRgPattern T n a b hΛ P.val)
      · exact Or.inl ⟨hP.1, ⟨hs, hP.2.1⟩, hP.2.2⟩
      · have hh : (E P).toReal ≠ 0 := hP.2.1
        unfold E interfaceRgTorusFullEnvelopeLiftFirst at hh
        rw [dite_eq_right hs] at hh
        exact Or.inr ⟨hP.1, hh, hP.2.2⟩
    obtain ⟨z, hz⟩ := quotientHex_surjective (diagonalLattice n a b) (rgQuotientVertexEquiv hΛ root)
    obtain ⟨hf, hAf⟩ := hb₀ z m
    have ha : (A.ncard : ℝ) ≤ Real.exp (η₀ β * (m : ℝ)) :=
      (Nat.cast_le.mpr (smallLiftFirst_count U K hK hn β L hL R hR T hΛ root m z hz hf)).trans hAf
    have hb : (B.ncard : ℝ) ≤ Real.exp (η₁ β * (m : ℝ)) :=
      hb₁ (by omega : 3 ≤ (n : ℕ)) hSl hL hR T hΛ root m β
    have bound {x : ℝ} (hx : x ≤ max (η₀ β) (η₁ β)) :
        Real.exp (x * (m : ℝ)) ≤ Real.exp (max (η₀ β) (η₁ β) * (m : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
    have hBp : 0 < interfaceHistoryBudget β := interfaceHistoryBudget_pos hβ
    have hc : Real.log 2 ≤ (Real.log 2 / interfaceHistoryBudget β) * (m : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hm
        (div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hBp.le)
      rwa [div_mul_cancel₀ _ hBp.ne'] at h
    calc
      (Q.ncard : ℝ) ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le A B)
      _ ≤ Real.exp (max (η₀ β) (η₁ β) * (m : ℝ)) +
          Real.exp (max (η₀ β) (η₁ β) * (m : ℝ)) :=
        add_le_add (ha.trans (bound (le_max_left _ _))) (hb.trans (bound (le_max_right _ _)))
      _ = Real.exp (max (η₀ β) (η₁ β) * (m : ℝ) + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ _ := by rw [add_mul]; exact Real.exp_le_exp.mpr (add_le_add (le_refl _) hc)
  · obtain ⟨_, _, hg⟩ := hg
    have hz : Q = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun P hP => by
      have hs := (hg hn hL hR T hshape hΛ P hP.2.1).1
      exact hm (by simpa only [hP.1] using hs)
    simp [hz, Real.exp_nonneg]

end
end TiltedIsing.Impl.RG
