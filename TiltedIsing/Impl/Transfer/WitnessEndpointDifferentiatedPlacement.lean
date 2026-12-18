-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointPlacementMass
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.Transfer.WitnessEndpointShellDatumMass
import TiltedIsing.Impl.Transfer.WitnessEndpointTranslationMajorant
import TiltedIsing.Impl.RG.JetKernelOneStepColorUnitData
import TiltedIsing.Impl.RG.JetKernelOneStepMaskedRows
import Mathlib.Tactic

/-! # Marked placement bounds with the differentiated shell factors -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- Absolute placement at one marked datum in the differentiated shell
coordinates with at least one marked slot. Moving the jet powers onto the input words retains the
dimensionless line cost and restores exactly one Gram scale per fast
pair. Extra marked slots use relative majorants with the same mass.
This is the coefficient estimate before summation over data
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_normalizedContraction_le_of_differentiatedRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (marked : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hrootMem : root ∈ marked)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hK : ∀ i, i ∉ marked → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (κ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (bulk : Fin (r + 1) → ℝ) (hbulk : ∀ i, 0 ≤ bulk i) :
    let W (i : Fin (r + 1)) (z : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z j).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun j => (z j).1) *
          K i (fun j => (z j).1) (fun j => (z j).2)‖
    (∀ i ∈ marked, Summable (W i)) →
    (∀ i ∈ marked, (∑' z, W i z) ≤ bulk i) →
    (∀ i ∉ marked, Summable (fun z : {z // (z (pivot i)).2 = 0} => W i z.val)) →
    (∀ i ∉ marked, (∑' z : {z // (z (pivot i)).2 = 0}, W i z.val) ≤ bulk i) →
    ∀ (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      s ^ jetWordOrder α * ‖jetKernelOneStepNormalizedContraction a g.value K α x‖ ≤
        ((cΓ * s) ^ q * ‖jetKernelOneStepDatumNormalization a‖ * s ^ 2) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
            Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
            ((∏ i, bulk i) * (c₁ / cΓ) ^ r)) := by
  intro W hMarked hMarkedB hBulk hBulkB α x
  let := S.normedGroup
  let := S.innerSpace
  let g' := jetKernelOneStepUnitPairing s cΓ g.value
  let K' (i : Fin (r + 1)) (b : Fin (a.words i).length → JetLeg)
      (u : Fin (a.words i).length → ℤ × ℤ) := (s : ℂ) ^ jetWordOrder b * K i b u
  let original (i : Fin (r + 1)) (z : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
    K' i (fun j => (z j).1) (fun j => (z j).2)
  let E := fun i => witnessEndpoint_rootDisplacementEquiv (pivot i)
  let major (i : Fin (r + 1)) (z : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
    ∑' v : ℤ × ℤ, ‖original i (E i ⟨v, ((E i).symm z).2⟩)‖
  let Kmaj (i : Fin (r + 1)) (b : Fin (a.words i).length → JetLeg)
      (u : Fin (a.words i).length → ℤ × ℤ) : ℂ :=
    if i ≠ root ∧ i ∈ marked then (major i (fun j => (b j, u j)) : ℂ) else K' i b u
  have hs₂ : s ^ 2 ≠ 0 := pow_ne_zero 2 S.scale_pos.ne'
  have hmajor (i) (hi : i ∈ marked) :=
    witnessEndpoint_relativeMajorant_of_absoluteRow (pivot i) (K' i) κ s (by
      apply ((hMarked i hi).mul_left (s ^ 2)).congr
      intro z
      dsimp only [W, K']
      rw [← mul_assoc (s ^ 2), ← mul_assoc (s ^ 2), mul_inv_cancel₀ hs₂, one_mul])
  have hord (i) (b) (u) (hi : ¬ (i ≠ root ∧ i ∈ marked)) :
      Kmaj i b u = K' i b u := ite_eq_right hi
  have hmajNorm (i) (b) (u) (hi : i ≠ root ∧ i ∈ marked) :
      ‖Kmaj i b u‖ = major i (fun j => (b j, u j)) := by
    simp only [Kmaj, ite_eq_left hi, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)
  have hrel (i) (hi : i ≠ root) (b) (u) (t : ℤ × ℤ) :
      ‖Kmaj i b (fun j => u j + t)‖ = ‖Kmaj i b u‖ := by
    by_cases hm : i ∈ marked
    · rw [hmajNorm _ _ _ ⟨hi, hm⟩, hmajNorm _ _ _ ⟨hi, hm⟩]
      exact (hmajor i hm).2.1 (fun j => (b j, u j)) t
    · rw [hord _ _ _ (fun h => hm h.2), hord _ _ _ (fun h => hm h.2)]
      simp only [K', norm_mul, hK i hm b u t]
  let Wmaj (i : Fin (r + 1)) (z : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
    (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z j).2) *
      ‖Kmaj i (fun j => (z j).1) (fun j => (z j).2)‖
  have hrootEq (z) : Wmaj root z = W root z := by
    simp only [Wmaj, W, hord _ _ _ (fun h => h.1 rfl), K']
  have hroot := (hMarked root hrootMem).congr (fun z => (hrootEq z).symm)
  have hrootM : (∑' z, Wmaj root z) ≤ bulk root := by
    simpa only [hrootEq] using hMarkedB root hrootMem
  have hrows (i : Fin (r + 1)) (hi : i ≠ root) :
      (Summable (fun z : {z // (z (pivot i)).2 = 0} => Wmaj i z.val)) ∧
      (∑' z : {z // (z (pivot i)).2 = 0}, Wmaj i z.val) ≤ bulk i := by
    by_cases hm : i ∈ marked
    · refine ⟨?_, ?_⟩
      · simpa only [Wmaj, hmajNorm _ _ _ ⟨hi, hm⟩, Prod.mk.eta, mul_assoc] using
          ((hmajor i hm).2.2.1).mul_left (s ^ 2)⁻¹
      · simp only [Wmaj, hmajNorm _ _ _ ⟨hi, hm⟩, Prod.mk.eta, mul_assoc, tsum_mul_left]
        refine (le_of_eq ?_).trans (hMarkedB i hm)
        rw [(hmajor i hm).2.2.2, ← tsum_mul_left]
        simp only [W, K', mul_assoc]
    · simpa only [Wmaj, W, hord _ _ _ (fun h => hm h.2), K'] using
        And.intro (hBulk i hm) (hBulkB i hm)
  have hm : Summable (fun z : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      (s ^ 2)⁻¹ * (jetPositionWeight (0 + κ) s (fun j => (z j).2 - (z (pivot root)).2) *
        jetKernelOneStepLineWeight 0 s (-(z (pivot root)).2)) *
        ‖Kmaj root (fun j => (z j).1) (fun j => (z j).2)‖) := by
    simpa only [zero_add, jetKernelOneStepLineWeight, zero_mul, Real.exp_zero, mul_one,
      jetPositionWeight, sub_eq_add_neg, jetPositionDiameter_translate, Wmaj] using hroot
  have hmM : (∑' z : Fin (a.words root).length → JetLeg × (ℤ × ℤ),
      (s ^ 2)⁻¹ * (jetPositionWeight (0 + κ) s (fun j => (z j).2 - (z (pivot root)).2) *
        jetKernelOneStepLineWeight 0 s (-(z (pivot root)).2)) *
        ‖Kmaj root (fun j => (z j).1) (fun j => (z j).2)‖) ≤ bulk root := by
    simpa only [zero_add, jetKernelOneStepLineWeight, zero_mul, Real.exp_zero, mul_one,
      jetPositionWeight, sub_eq_add_neg, jetPositionDiameter_translate, Wmaj] using hrootM
  obtain ⟨hT, hN, hprod, hprodB⟩ := witnessEndpoint_shellDatum_pivotMass
    a root pivot Kmaj 0 κ s (bulk root) bulk (fun i _ => hbulk i) hm hmM
      (fun i hi => by simpa only [zero_add, Wmaj] using (hrows i hi).1)
      (fun i hi => by simpa only [zero_add, Wmaj] using (hrows i hi).2)
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ root)] at hprodB
  simp only [jetKernelOneStepLineWeight, zero_add, zero_mul, Real.exp_zero, ite_self,
    one_mul, mul_assoc] at hT hN hprod hprodB
  obtain ⟨hgram, hleft, hright⟩ := jetKernelOneStep_unit_gram s cΓ S.scale_pos S.gram_pos
    g.value S.left S.right S.gram S.left_bound S.right_bound
  have hg (t : ℤ × ℤ) (l m : JetLeg × (ℤ × ℤ)) :
      g' (l.1, l.2 + t) (m.1, m.2 + t) = g' l m := by
    simp only [g', jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, g.translate]
  have hline := jetKernelOneStep_unit_line g.value κ s c₁ cΓ S.scale_pos S.gram_pos
    S.line_summable S.line_bound
  obtain ⟨habs, hbound⟩ := witnessEndpoint_placementMass_le_of_gram_and_rows a heven
    root pivot g' hg _ _ 1 zero_le_one hgram hleft hright Kmaj hrel κ s (c₁ / cΓ)
    S.kappa_nonneg S.scale_pos (div_nonneg S.line_pos.le S.gram_pos.le)
    (fun l m => (hline l m).1) (fun l m => (hline l m).2) _
    (by simpa only [mul_assoc] using hT) (by simpa only [mul_assoc] using hN) hprod α x
  let P (A : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    ‖jetKernelOneStepInputProduct a A (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g' z)‖
  have hdom (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) : P K' z ≤ P Kmaj z := by
    simp only [P, norm_mul, jetKernelOneStepInputProduct, norm_prod]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    by_cases hm : i ≠ root ∧ i ∈ marked
    · rw [hmajNorm _ _ _ hm]
      exact (hmajor i hm.2).1 _
    · rw [hord _ _ _ hm]
  have hactual : Summable (P K') :=
    habs.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have hcoeff := jetKernelOneStepNormalizedContraction_pairing_smul a heven
    (jetKernelOneStepJetPairing s g.value) K' (((cΓ * s : ℝ) : ℂ)⁻¹) α x
  change jetKernelOneStepNormalizedContraction a g' K' α x = _ at hcoeff
  have hjet : jetKernelOneStepNormalizedContraction a (jetKernelOneStepJetPairing s g.value) K' α x =
      (s : ℂ) ^ jetWordOrder α * jetKernelOneStepNormalizedContraction a g.value K α x :=
    jetKernelOneStepNormalizedContraction_jet_transport a heven g.value K s S.scale_pos α x
  rw [hjet] at hcoeff
  have hΓ : 0 < cΓ * s := mul_pos S.gram_pos S.scale_pos
  have hnorm : (cΓ * s) ^ q * ‖jetKernelOneStepNormalizedContraction a g' K' α x‖ =
      s ^ jetWordOrder α * ‖jetKernelOneStepNormalizedContraction a g.value K α x‖ := by
    rw [hcoeff]
    simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos S.gram_pos, abs_of_pos S.scale_pos, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hΓ.ne'), one_mul]
  rw [← hnorm, jetKernelOneStepNormalizedContraction, norm_mul, ← mul_assoc]
  rw [mul_assoc ((cΓ * s) ^ q * ‖jetKernelOneStepDatumNormalization a‖) (s ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hΓ.le _) (norm_nonneg _))
  rw [jetKernelOneStepContraction]
  refine (norm_tsum_le_tsum_norm hactual).trans ((hactual.tsum_le_tsum hdom habs).trans ?_)
  simp only [one_pow, mul_one] at hbound
  refine hbound.trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hprodB (pow_nonneg (div_nonneg S.line_pos.le S.gram_pos.le) _))
      (Nat.cast_nonneg _)) (sq_nonneg s)

end TiltedIsing.Impl.Transfer
