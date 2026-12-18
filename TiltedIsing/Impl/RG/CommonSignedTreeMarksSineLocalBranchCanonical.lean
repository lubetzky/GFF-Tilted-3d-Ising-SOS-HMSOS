-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLocalBranchComponents
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchCanonical

import Mathlib.Tactic

/-! # Canonical branching weight for independent local components -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem sineBranch_reindex_child_color {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r) (A : (Fin (d.degree i + 2) → JetLeg) → ℝ) :
    (∑ l : Fin (d.family.words i).length → JetLeg, if d.mask i l then
      A (fun k => l (Fin.cast (d.length i).symm k)) else 0) =
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A l else 0 := by
  let e : (Fin (d.degree i + 2) → JetLeg) ≃ (Fin (d.family.words i).length → JetLeg) :=
    Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  change (if d.mask i (fun k => l (Fin.cast (d.length i) k)) then
    A (fun k => l (Fin.cast (d.length i) (Fin.cast (d.length i).symm k))) else 0) = _
  simp only [Fin.cast_cast, Fin.cast_eq_self, d.mask_original]

/-- Bound the literal signed exterior projection in the pre-trim norm. -/
theorem sineBranchChild_pretrimMass_le_of_finiteAt [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : InfraredShellData) (j : ℕ),
        JetSamplingKernel.Valid D (j + 1) →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
          {s c₁ cΓ radius b : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          (hS : S.HasDisplacementBound radius) (hr : 0 ≤ radius)
          (hs : s = infraredScale D j) (hb : 0 < b),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r q m : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
            (hm : 2 ≤ m)
            (heven : ∀ i, Even (d.words i).length)
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (⟨0, by omega⟩ : Fin m))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (X : Fin (r + 1) → SineBranchChild p) (hX : ∀ i, (X i).FiniteAt κ b s)
            (ζ : ℂ),
        let K i := (X i).kernel
        let A (i : Fin (r + 1)) (word : Fin (d.words i).length → JetLeg) :=
          if mask i word then (X i).chargedSlice κ s radius word else 0
        let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (m / 2)‖ *
          ‖((r + 1).factorial : ℂ)⁻¹‖ *
          (‖jetKernelOneStepDatumNormalization d‖ / (m.factorial : ℝ))
        let C₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
        let N := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim d.blackVertex d.whiteVertex j = v})) : ℝ)
        let o := ((JetKernel.oneStepMaskedContraction g d hm heven mask K).smul
          ((r + 1).factorial : ℂ)⁻¹).normalize ζ
        (wickJoinedReweight o κ s).pretrimNorm κ b s ≤
          if Nonempty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) then
            ENNReal.ofReal (W * (N * (C₀ * ∏ i, ∑ word, A i word))) else 0 := by
  obtain ⟨cap, hcap, hbound⟩ := sineBranchChild_completeLabelSum_le_of_finiteAt
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  have hbound := hbound κ hκ hκcap
  intro D j hvalid p g s c₁ cΓ radius b S hS hr hs hb hline r q m _ d hm
  obtain ⟨n, rfl⟩ : ∃ n, m = (n + 1) + 1 := ⟨m - 2, by omega⟩
  intro heven hdeg root pivot hpin mask X hX ζ K A W C₀ N o
  have hfin i : (K i).FiniteAt κ b s := (X i).kernel_finiteAt hκ.le S.scale_pos (hX i)
  have H₁ := sineBranch_pretrim_le_completeLabelSum_of_finite d S mask K hκ.le hb hfin
    hdeg heven root pivot hpin ζ
  have H₂ := hbound D j hvalid S hS hr hs hb hline d hdeg root pivot hpin mask X hX
  have hW : 0 ≤ W := by
    have hs' := S.scale_pos
    dsimp only [W]
    positivity
  by_cases h : Nonempty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
  · rw [ite_eq_left h]
    exact H₁.trans ((mul_le_mul_right H₂ (ENNReal.ofReal W)).trans_eq (ENNReal.ofReal_mul hW).symm)
  · rw [ite_eq_right h]
    haveI : IsEmpty (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) := not_nonempty_iff.mp h
    exact H₁.trans (by simp)

/-- Express the primitive estimate in the existing canonical assignment weight. -/
theorem sineBranchChild_canonicalPretrim_le_of_finiteAt [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : InfraredShellData) (j : ℕ),
        JetSamplingKernel.Valid D (j + 1) →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
          {s c₁ cΓ radius b : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          (hS : S.HasDisplacementBound radius) (hr : 0 ≤ radius)
          (hs : s = infraredScale D j) (hb : 0 < b),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
            (X : Fin (r + 2) → SineBranchChild p) (hX : ∀ i, (X i).FiniteAt κ b s)
            (ζ : ℂ), ζ ≠ 0 →
        let K i := (X i).kernel
        let o := ((JetKernel.oneStepColorContraction g (r + 2) d K).smul
          ((r + 2).factorial : ℂ)⁻¹).normalize ζ
        let P (i : Fin (r + 2)) (l : Fin (d.degree i + 2) → JetLeg) :=
          sineBranchDegreeWeight b s (d.degree i + 2) * (X i).chargedSlice κ s radius l
        (wickJoinedReweight o κ s).pretrimNorm κ b s ≤ ENNReal.ofReal
          (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
            ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then P i l else 0) := by
  obtain ⟨cap, hcap, hbound⟩ := sineBranchChild_pretrimMass_le_of_finiteAt
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  have hbound := hbound κ hκ hκcap
  intro D j hvalid p g s c₁ cΓ radius b S hS hr hs hb hline r d X hX ζ hζ K o P
  have hm : 2 ≤ d.external := d.nonconstant
  obtain ⟨root, pivot, hpin⟩ := d.retained_pivot_exists ⟨0, by omega⟩
  have heven i : Even (d.family.words i).length := by rw [d.length]; exact d.even i
  have hdeg i : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  have hc := hbound D j hvalid S hS hr hs hb hline
    (r := r + 1) (q := d.pairs) (m := d.external) d.family hm heven hdeg root pivot hpin d.mask X hX ζ
  refine hc.trans ?_
  split_ifs with hn
  · obtain ⟨hist⟩ := hn
    have hlen := wickSpanningTrees_card hist.1.property
    have hpair := contractionHistory_le hist.2.val
    simp only [Fintype.card_fin, Finset.length_toList] at hlen hpair
    have hpair' : r + 2 - 1 ≤ d.pairs := by omega
    have hengineering := sineBranchWeight_eq_engineering_of_history d hpair' b s c₁ cΓ ζ
      hb S.scale_pos S.gram_pos hζ
    dsimp only at hengineering
    apply le_of_eq
    congr 1
    have hsum (i : Fin (r + 2)) :
        (∑ word : Fin (d.family.words i).length → JetLeg,
          if d.mask i word then (X i).chargedSlice κ s radius word else 0) =
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          (X i).chargedSlice κ s radius l else 0 := by
      rw [← sineBranch_reindex_child_color d i ((X i).chargedSlice κ s radius)]
      apply Finset.sum_congr rfl
      intro word _
      have hcast {f g : ℕ} (e : f = g) (l : Fin f → JetLeg) :
          (X i).chargedSlice κ s radius l =
            (X i).chargedSlice κ s radius (fun k : Fin g => l (Fin.cast e.symm k)) := by
        subst g
        simp
      split_ifs with hmask
      · exact hcast (d.length i) word
      · rfl
    -- Pull the common child degree weight through its finite color sum.
    have hP (i : Fin (r + 2)) : (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        P i l else 0) = sineBranchDegreeWeight b s (d.degree i + 2) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
            (X i).chargedSlice κ s radius l else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> simp [P]
    let L (i : Fin (r + 2)) :=
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        (X i).chargedSlice κ s radius l else 0
    let M (i : Fin (r + 2)) :=
      ∑ word : Fin (d.family.words i).length → JetLeg,
        if d.mask i word then (X i).chargedSlice κ s radius word else 0
    let W := b ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 2).factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (d.external.factorial : ℝ))
    let V := (cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1)
    let T := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ)
    let N := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i)) : ℝ)
    let weight := sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ)
    have hTN : T = N := by
      exact congrArg (fun v : Fin (r + 2) → ℕ =>
        (Nat.card (JetKernelOneStepAssignedWickTrees v) : ℝ)) (funext d.capacity)
    have hM : (∏ i, M i) = ∏ i, L i :=
      Finset.prod_congr rfl (fun i _ => hsum i)
    have hWP : W * V * N = weight * ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := by
      simpa only [show r + 2 - 1 = r + 1 by omega] using hengineering
    calc
      _ = W * (T * (V * ∏ i, M i)) := rfl
      _ = (W * V * N) * ∏ i, L i := by rw [hM, hTN]; ring
      _ = _ := by rw [hWP]; simp only [hP, Finset.prod_mul_distrib, mul_assoc]; rfl
  · exact bot_le

end TiltedIsing.Impl.RG.Packet3
