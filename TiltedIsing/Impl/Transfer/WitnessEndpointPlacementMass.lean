-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointRootedShellMass
public import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteLiftSum
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Absolute placement estimates for a spatially anchored raw contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped Classical InnerProductSpace

/-- At one choice of complete input words the absolute mass of the actual
Gaussian contraction is bounded by the marked pivot row and the ordinary
relative rows. The residual Gram cost is charged only for pairs outside
the tree. Fixing any external word can only decrease this absolute mass
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_placementMass_le_of_gram_and_rows
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × (ℤ × ℤ) → H) (R : ℝ) (hR : 0 ≤ R)
    (hGram : ∀ l m, g l m = ⟪U l, V m⟫_ℂ) (hU : ∀ l, ‖U l‖ ≤ R)
    (hV : ∀ m, ‖V m‖ ≤ R)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (κ s B : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hB : 0 ≤ B)
    (hsum : ∀ l m, Summable (fun z => ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hline : ∀ l m, (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ B / s ^ 2)
    (N : (ℤ × ℤ) → Fin (r + 1) → ℝ) :
    let T (v : ℤ × ℤ) (i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + if i = root then v else 0)‖
    (∀ v i, Summable (T v i)) → (∀ v i, (∑' y, T v i y) ≤ N v i) →
    Summable (fun v => ∏ i, N v i) →
    ∀ (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      let P (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
        jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
      Summable (fun z => ‖P z‖) ∧ (∑' z, ‖P z‖) ≤
        (s ^ 2 * R ^ (2 * (q - r))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
            Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
            ((∑' v, ∏ i, N v i) * B ^ r)) := by
  intro T hT hN hprod α x P
  let E := witnessEndpoint_rootDisplacementEquiv ((a.words root).get (pivot root))
  let mass (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
    ∑ h, finiteVolumeBBFLiftedHistoryMass a h g K κ s z
  have hmass := witnessEndpoint_liftedHistoryMass_sum_le a root pivot g hg K hK κ s B hs hB
    hsum hline N hT hN hprod
  have hsumMass : Summable mass := E.summable_iff.mp hmass.1
  let F (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
    jetKernelOneStepInputProduct a K z *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd n j)))
  let factor := s ^ 2 * R ^ (2 * (q - r))
  have hpoint (z) : ‖F z‖ ≤ factor * mass z := by
    let fast := fun j => z (Fin.castAdd n j)
    let C := jetKernelOneStepCovariance g fast
    have hc := jetKernelOneStep_cumulant_le_majorant a heven C
      (fun i => U (fast (Fin.castAdd q i))) (fun j => V (fast (Fin.natAdd q j))) R hR
      (fun i j => hGram _ _) (fun i => hU _) (fun j => hV _)
    change ‖jetKernelOneStepInputProduct a K z * renormalizedVertexCumulant a C‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ?_
    rw [jetKernelOneStep_majorant_eq_history_sum, Finset.mul_sum, show mass z = ∑ h,
      finiteVolumeBBFLiftedHistoryMass a h g K κ s z from rfl, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    have hcard : h.1.val.toList.length = r := by
      have hc := wickSpanningTrees_card h.1.property
      simp only [Finset.length_toList, Fintype.card_fin] at hc ⊢
      omega
    rw [finiteVolumeBBFLiftedHistoryMass_eq_root_area a h g K κ s hs]
    simp only [hcard]
    let position (i : Fin (r + 1)) := jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2)
    let line (j : Fin h.1.val.toList.length) := jetKernelOneStepLineWeight κ s
      ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))).2 -
        (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))).2)
    have hlo : 1 ≤ ∏ i, position i := by
      simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin (r + 1) => (1 : ℝ))
          (g := position) (fun _ _ => zero_le_one) (fun _ _ => Real.one_le_exp (by positivity)))
    have hli : 1 ≤ ∏ j, line j := by
      simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin h.1.val.toList.length => (1 : ℝ))
          (g := line) (fun _ _ => zero_le_one) (fun _ _ => Real.one_le_exp (by positivity)))
    have hs' : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
    have hweight := one_le_mul_of_one_le_of_one_le hlo hli
    let A := ‖jetKernelOneStepInputProduct a K z‖
    let B' := ‖contractionCovarianceProduct C h.2.val‖
    let D := R ^ (2 * (q - r))
    let W := (∏ i, position i) * ∏ j, line j
    change A * (B' * D) ≤ (s ^ 2 * D) * ((s ^ 2)⁻¹ * (A * B' * W))
    calc
      _ ≤ A * (B' * D) * W := le_mul_of_one_le_right (by dsimp [A, B', D]; positivity) hweight
      _ = _ := by
        rw [show s ^ 2 * D * ((s ^ 2)⁻¹ * (A * B' * W)) =
          (s ^ 2 * (s ^ 2)⁻¹) * (A * (B' * D) * W) by ring, mul_inv_cancel₀ hs', one_mul]
  have hF : Summable (fun z => ‖F z‖) :=
    (hsumMass.mul_left factor).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  let append (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) := jetKernelOneStepOccurrences z α x
  have hinj : Function.Injective append := by
    intro z z' h
    funext j
    simpa only [append, jetKernelOneStepOccurrences, Fin.append_left] using
      congrFun h (Fin.castAdd n j)
  have hP (z) : P z = F (append z) := by
    simp only [P, F, append, jetKernelOneStepOccurrences, Fin.append_left]
  simp only [hP]
  have hsub := hF.comp_injective hinj
  refine ⟨hsub, (hsub.tsum_le_tsum_of_inj append hinj (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hF).trans ?_⟩
  refine (hF.tsum_le_tsum hpoint (hsumMass.mul_left factor)).trans ?_
  rw [tsum_mul_left, ← E.tsum_eq mass]
  exact mul_le_mul_of_nonneg_left hmass.2 (by dsimp [factor]; positivity)

end TiltedIsing.Impl.Transfer
