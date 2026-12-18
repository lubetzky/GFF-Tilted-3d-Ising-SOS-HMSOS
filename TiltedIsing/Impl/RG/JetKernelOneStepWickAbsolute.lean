-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickPermutationBound
public import TiltedIsing.Impl.RG.JetKernelOneStepWickAnchor
public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
public import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-!
# Absolute summability of each signed Wick term on full low forms
 A single summable output
occurrence pays for unpinning, while the other external jets are bounded
by their spectral masses. The result includes every jet-label word.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The signed coefficient for one connected matching on complete
labelled occurrences, before the external low test is inserted. -/
@[expose] noncomputable def jetWickMatchingTerm
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (σ : Equiv.Perm (Fin q))
    (v : Fin (q + q + n) → L × X) : ℂ :=
  jetKernelOneStepInputProduct a K v *
    if (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient (jetKernelOneStepCovariance g (fun i => v (Fin.castAdd n i))) σ
    else 0

/-- Each matching in the selected contraction has absolutely summable
full low-form coefficients. All label restrictions in the input datum
are retained. The pinned hypothesis is the positive complete integrand
with the constant output weight. -/
theorem jetWickMatchingTerm_permutedLowForm_summable
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin s) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (σ : Equiv.Perm (Fin q))
    (R : ℝ) (hR : 0 < R) (hcov : ∀ l m, ‖g.value l m‖ ≤ R ^ 2)
    {B : ℝ} (φ : JetLowFamily B (n + 2)) (hφ : φ.SummableFirst)
    (π : Equiv.Perm (Fin (n + 2)))
    (hpin : Summable (fun v : {v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (q + q) 0)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
        R (fun _ _ => 1) v.val)) :
    Summable (fun v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) =>
      ‖jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask K) σ v *
        ∏ i : Fin (n + 2), φ.jetValue i
          (v (Fin.natAdd (q + q) (π i))).1 (v (Fin.natAdd (q + q) (π i))).2‖) := by
  let root : Fin (q + q + (n + 2)) := Fin.natAdd (q + q) 0
  let pin : Fin (q + q + (n + 2)) := Fin.natAdd (q + q) (π 0)
  let F := jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask K) σ
  have hF (v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)) (t : ℤ × ℤ) :
      ‖F (fun i => ((v i).1, (v i).2 + t))‖ = ‖F v‖ := by
    have hCg : jetKernelOneStepCovariance g.value
        (fun i => ((v (Fin.castAdd (n + 2) i)).1, (v (Fin.castAdd (n + 2) i)).2 + t)) =
        jetKernelOneStepCovariance g.value (fun i => v (Fin.castAdd (n + 2) i)) := by
      funext i j
      exact g.translate t _ _
    have hinput (i : Fin s) :
        ‖jetKernelOneStepMaskedInput a mask K i (fun j => (v ((a.words i).get j)).1)
          (fun j => (v ((a.words i).get j)).2 + t)‖ =
        ‖jetKernelOneStepMaskedInput a mask K i (fun j => (v ((a.words i).get j)).1)
          (fun j => (v ((a.words i).get j)).2)‖ := by
      rw [jetKernelOneStepMaskedInput_translate, norm_mul,
        renormalizedLatticeCharacter_norm, mul_one]
    simp only [F, jetWickMatchingTerm, jetKernelOneStepInputProduct, hCg, norm_mul, norm_prod,
      hinput]
  have hp : Summable (fun v : {v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) //
      (v root).2 = 0} => ‖F v.val‖) := by
    apply hpin.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro v
    simp only [F, jetWickMatchingTerm, jetKernelOneStepCompleteMajorant, norm_mul, one_mul]
    exact mul_le_mul_of_nonneg_left
      (jetKernelOneStep_wickPermutation_le_majorant a heven _ R hR
        (fun _ _ => hcov _ _) σ) (norm_nonneg _)
  let M (x : ℤ × ℤ) := ∑ l : JetLeg, ‖φ.jetValue 0 l x‖
  have hM : Summable M := summable_sum (fun l _ => hφ l)
  have hm (x : ℤ × ℤ) : 0 ≤ M x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hml (l : JetLeg) (x : ℤ × ℤ) : ‖φ.jetValue 0 l x‖ ≤ M x := by
    dsimp only [M]
    exact Finset.single_le_sum (f := fun k => ‖φ.jetValue 0 k x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  let T (v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)) :=
    ∏ i : Fin (n + 1), φ.jetValue i.succ
      (v (Fin.natAdd (q + q) (π i.succ))).1 (v (Fin.natAdd (q + q) (π i.succ))).2
  let mass (i : Fin (n + 2)) (l : JetLeg) :=
    ∫ w, ‖((φ i l.1).jet l.2).density w‖ ∂((φ i l.1).jet l.2).spectralMeasure
  let MT (i : Fin (n + 1)) := ∑ l : JetLeg, mass i.succ l
  have hmass (i : Fin (n + 2)) (l : JetLeg) : 0 ≤ mass i l :=
    MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hmt (i : Fin (n + 1)) : 0 ≤ MT i := Finset.sum_nonneg (fun l _ => hmass _ l)
  have ht (v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)) :
      ‖T v‖ ≤ ∏ i, MT i := by
    simp only [T, norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    apply (JetLowFunction.norm_value_le _ _).trans
    exact Finset.single_le_sum (fun l _ => hmass _ l) (Finset.mem_univ _)
  have hp' := jetWick_pinned_summable_of_pinned root pin (fun v => ‖F v‖) hF hp
  have hh := jetWick_full_summable_of_pinned pin F hF hp' (φ.jetValue 0) M hM hm hml
    T (∏ i, MT i) (Finset.prod_nonneg (fun i _ => hmt i)) ht
  simpa only [pin, F, T, Fin.prod_univ_succ, mul_assoc] using hh

end TiltedIsing.Impl.RG
