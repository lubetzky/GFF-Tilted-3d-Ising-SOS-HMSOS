-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # Unpinning the same positive mass used after splitting loops -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Insert a permuted low test into the complete positive integrand.
The chosen output occurrence pays for the common translation, even
after the residual entry bound has been enlarged for splitting loops. -/
theorem jetWickMajorant_permutedLowForm_summable
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + (n + 2)))
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin s) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (R : ℝ) (hR : 0 ≤ R)
    {B : ℝ} (φ : JetLowFamily B (n + 2)) (hφ : φ.SummableFirst)
    (π : Equiv.Perm (Fin (n + 2)))
    (hpin : Summable (fun v : {v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (q + q) 0)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
        R (fun _ _ => 1) v.val)) :
    Summable (fun v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) =>
      ‖∏ i : Fin (n + 2), φ.jetValue (π i)
        (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2‖ *
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
        R (fun _ _ => 1) v) := by
  let X := Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ)
  let root : Fin (q + q + (n + 2)) := Fin.natAdd (q + q) 0
  let pin : Fin (q + q + (n + 2)) := Fin.natAdd (q + q) (π.symm 0)
  let P : X → ℝ := jetKernelOneStepCompleteMajorant a g.value
    (jetKernelOneStepMaskedInput a mask K) R (fun _ _ => 1)
  have hP (v : X) : 0 ≤ P v := by
    unfold P jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    positivity
  let F (v : X) : ℂ := P v
  have hF (v : X) : ‖F v‖ = P v := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hP v)]
  have hshift (v : X) (t : ℤ × ℤ) :
      P (fun i => ((v i).1, (v i).2 + t)) = P v := by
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
    simp only [P, jetKernelOneStepCompleteMajorant, jetKernelOneStepInputProduct,
      hCg, norm_prod, hinput]
  let M (x : ℤ × ℤ) := ∑ l : JetLeg, ‖φ.jetValue 0 l x‖
  have hM : Summable M := summable_sum (fun l _ => hφ l)
  have hm (x : ℤ × ℤ) : 0 ≤ M x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hml (l : JetLeg) (x : ℤ × ℤ) : ‖φ.jetValue 0 l x‖ ≤ M x :=
    Finset.single_le_sum (f := fun k => ‖φ.jetValue 0 k x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  let T (v : X) := ∏ i : Fin (n + 1), φ.jetValue i.succ
    (v (Fin.natAdd (q + q) (π.symm i.succ))).1
    (v (Fin.natAdd (q + q) (π.symm i.succ))).2
  let mass (i : Fin (n + 2)) (l : JetLeg) :=
    ∫ w, ‖((φ i l.1).jet l.2).density w‖ ∂((φ i l.1).jet l.2).spectralMeasure
  let MT (i : Fin (n + 1)) := ∑ l : JetLeg, mass i.succ l
  have hmass (i : Fin (n + 2)) (l : JetLeg) : 0 ≤ mass i l :=
    MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hmt (i : Fin (n + 1)) : 0 ≤ MT i := Finset.sum_nonneg (fun l _ => hmass _ l)
  have ht (v : X) : ‖T v‖ ≤ ∏ i, MT i := by
    simp only [T, norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    apply (JetLowFunction.norm_value_le _ _).trans
    exact Finset.single_le_sum (f := fun l => mass i.succ l)
      (fun _ _ => hmass _ _) (Finset.mem_univ _)
  have hp : Summable (fun v : {v : X // (v pin).2 = 0} => ‖F v.val‖) := by
    simp only [hF]
    exact jetWick_pinned_summable_of_pinned root pin P hshift hpin
  have htrans (v : X) (t : ℤ × ℤ) :
      ‖F (fun i => ((v i).1, (v i).2 + t))‖ = ‖F v‖ :=
    (hF _).trans ((hshift v t).trans (hF v).symm)
  have hh := jetWick_full_summable_of_pinned pin F htrans hp
    (φ.jetValue 0) M hM hm hml T (∏ i, MT i) (Finset.prod_nonneg (fun i _ => hmt i)) ht
  apply hh.congr
  intro v
  have he : (∏ i : Fin (n + 2), φ.jetValue (π i)
        (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2) =
      φ.jetValue 0 (v pin).1 (v pin).2 * T v := by
    rw [← Equiv.prod_comp π.symm, Fin.prod_univ_succ]
    simp only [pin, T, Equiv.apply_symm_apply]
  rw [he, norm_mul, norm_mul, norm_mul, hF]
  change P v * ‖φ.jetValue 0 (v pin).1 (v pin).2‖ * ‖T v‖ =
    ‖φ.jetValue 0 (v pin).1 (v pin).2‖ * ‖T v‖ * P v
  ring

/-- Transport the unpinning calculation along the exact retained
degree of a complete datum. -/
theorem jetWickMajorant_permutedLowForm_summable_of_degree
    {p : Fin 2 → ℝ × ℝ} {s q n N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + N))
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin s) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p) (R : ℝ) (hR : 0 ≤ R)
    (hd : N = n + 2)
    {B : ℝ} (φ : JetLowFamily B N)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue (Fin.cast hd.symm 0) l x‖))
    (π : Equiv.Perm (Fin N))
    (hpin : Summable (fun v : {v : Fin (q + q + N) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (q + q) (Fin.cast hd.symm 0))).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
        R (fun _ _ => 1) v.val)) :
    Summable (fun v : Fin (q + q + N) → JetLeg × (ℤ × ℤ) =>
      ‖∏ i : Fin N, φ.jetValue (π i)
        (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2‖ *
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
        R (fun _ _ => 1) v) := by
  subst N
  exact jetWickMajorant_permutedLowForm_summable a g mask K R hR φ hφ π hpin

end TiltedIsing.Impl.RG
