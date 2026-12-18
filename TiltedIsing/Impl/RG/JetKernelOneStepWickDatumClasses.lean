-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumMatching
import Mathlib.Tactic

/-! # Signed class descent for the actual color-sector contraction -/

public section
open Classical
open scoped ContDiff BigOperators
namespace TiltedIsing.Impl.RG

/-- The full output form of a datum at its exact retained degree. -/
theorem jetWick_output_wick_sum
    {p : Fin 2 → ℝ × ℝ} {s q N n : ℕ} [Nonempty (Fin s)]
    (hd : N = n + 2) (a : GaussianOccurrenceFamily (Fin s) (q + q + N))
    (hn : 2 ≤ N) (heven : ∀ i, Even (a.words i).length)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin s) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p)
    (T : ℝ) (hT : 0 < T) (hcov : ∀ l m, ‖g.value l m‖ ≤ T ^ 2)
    {R : ℝ} (φ : JetLowFamily R N)
    (hφ : ∀ l, Summable (fun x => ‖φ.jetValue (Fin.cast hd.symm 0) l x‖))
    (hpin : Summable (fun v : {v : Fin (q + q + N) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (q + q) (Fin.cast hd.symm 0))).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
        T (fun _ _ => 1) v.val)) :
    (JetKernel.oneStepMaskedContraction g a hn heven mask K).lowForm n
      (fun j => φ (Fin.cast hd.symm j)) =
      (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin N),
        (Equiv.Perm.sign π : ℂ) *
          (((Nat.factorial (n + 2) : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a * a.wickSign) *
            ∑ σ : Equiv.Perm (Fin q),
              ∑' v : Fin (q + q + N) → JetLeg × (ℤ × ℤ),
                jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask K) σ v *
                  ∏ j : Fin N, φ.jetValue (π j)
                    (v (Fin.natAdd (q + q) j)).1 (v (Fin.natAdd (q + q) j)).2) := by
  subst N
  exact JetKernel.lowForm_oneStepMaskedContraction_eq_wick_sum a heven g mask K T hT hcov φ hφ hpin

set_option backward.isDefEq.respectTransparency false in
/-- A single change of representative preserves the output low form
for every complete canonical datum. The two pinned mass conditions are
proved on finite inputs. -/
theorem JetKernel.oneStepColorContraction_lowEquivalent_update_of_pinned
    {p : Fin 2 → ℝ × ℝ} {s : ℕ} {R : ℝ} (hR : R ≤ Real.pi)
    (F : Fin 2 → ℝ × ℝ → ℂ)
    (hF : ∀ w, ContDiff ℝ ∞ (F w))
    (hz : ∀ w (x : Fin 2 → ℝ), (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart (F w) x = 0)
    (hsupp : ∀ w (q : ℂ), F w (q.re, q.im) ≠ 0 → ‖q‖ ≤ R)
    (hG1 : ∀ m w, Summable (fun v => ‖jetShellMultiplierJets
      (fun v => jetShellInverseDensity 1 (F v)) JetMultiIndex.zero m w v‖))
    (slices : JetShellSlicesAt R (fun v => jetShellInverseDensity 1 (F v)))
    (d : JetKernelOneStepColorDatum s) (i : Fin s)
    (K L : Fin s → JetKernel p) (hother : ∀ j, j ≠ i → K j = L j)
    (hclass : (K i).LowEquivalent R (L i))
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hcov : ∀ l m, ‖jetKernelOneStepShellPairing
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))) l m‖ ≤ C₀)
    (hpin : ∀ V ∈ ({K, L} : Finset (Fin s → JetKernel p)), ∀ T : ℝ, 0 ≤ T →
      Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
        (v (Fin.natAdd (d.pairs + d.pairs) ⟨0, by have := d.nonconstant; change 2 ≤ d.external at this; omega⟩)).2 = 0} =>
        jetKernelOneStepCompleteMajorant d.family
          (jetKernelOneStepShellPairing (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w))))
          (jetKernelOneStepMaskedInput d.family d.mask V) T (fun _ _ => 1) v.val)) :
    let g := jetKernelOneStepShellPairingData p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (F w)))
    (JetKernel.oneStepColorContraction g s d K).LowEquivalent R
      (JetKernel.oneStepColorContraction g s d L) := by
  intro g n φ hφ
  letI : Nonempty (Fin s) := ⟨⟨0, d.arity_pos⟩⟩
  let heven (j : Fin s) : Even (d.family.words j).length := (d.length j).symm ▸ d.even j
  by_cases hd : d.external = n + 2
  · let ψ : JetLowFamily R d.external := fun j => φ (Fin.cast hd j)
    have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hd.symm 0) l x‖) := by
      simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
    have hp (V : Fin s → JetKernel p) (hV : V ∈ ({K, L} : Finset (Fin s → JetKernel p)))
        (T : ℝ) (hT : 0 ≤ T) :
        Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
          (v (Fin.natAdd (d.pairs + d.pairs) (Fin.cast hd.symm 0))).2 = 0} =>
          jetKernelOneStepCompleteMajorant d.family g.value
            (jetKernelOneStepMaskedInput d.family d.mask V) T (fun _ _ => 1) v.val) :=
      hpin V hV T hT
    let T := 1 + C₀
    have hT : 0 < T := by positivity
    have hCG (l m : JetLeg × (ℤ × ℤ)) : ‖g.value l m‖ ≤ T ^ 2 :=
      (hcov l m).trans (by dsimp [T]; nlinarith)
    have hK := jetWick_output_wick_sum hd d.family d.nonconstant heven g d.mask K T hT hCG ψ hψ
      (hp K (by simp) T hT.le)
    have hL := jetWick_output_wick_sum hd d.family d.nonconstant heven g d.mask L T hT hCG ψ hψ
      (hp L (by simp) T hT.le)
    have hψ_eq : (fun j => ψ (Fin.cast hd.symm j)) = φ := by
      funext j
      simp [ψ]
    rw [hψ_eq] at hK hL
    let W (V : Fin s → JetKernel p) (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs)) :=
      ∑' v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ),
        jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask V) σ v *
          ∏ j : Fin d.external, ψ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
            (v (Fin.natAdd (d.pairs + d.pairs) j)).2
    have hw (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs)) :
        W K π σ = W L π σ := by
      by_cases hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤
      · have hsumK := jetWickDatumMatching_tsum_eq_lowForm hR F hF hz hsupp hG1 slices d hd
          i K ψ hψ π σ hc C₀ hC₀ hcov (hp K (by simp))
        have hsumL := jetWickDatumMatching_tsum_eq_lowForm hR F hF hz hsupp hG1 slices d hd
          i L ψ hψ π σ hc C₀ hC₀ hcov (hp L (by simp))
        refine hsumK.1.trans (Eq.trans ?_ hsumL.1.symm)
        apply congrArg ((Nat.factorial (d.degree i + 2) : ℂ) * ·)
        apply tsum_congr
        intro u
        obtain ⟨t, ht⟩ := jetWickDatumSlice_exists_anchor slices d i ψ
          ⟨Fin.cast hd.symm 0, hψ⟩ π σ hc u
        have hh := hclass.lowForm_eq_of_summable_occurrence _ _ t ht
        erw [hh]
        unfold jetWickDatumCoefficient
        have hh' := jetWickMarkedCoefficient_congr_otherKernels g.value d.family i d.mask K L
          hother ψ π σ (jetWickOutsideConfiguration d.family i u.1)
        exact congrArg (· * (L i).lowForm (d.degree i) (jetWickDatumSlice slices d i ψ π σ u)) hh'
      · have hz (V : Fin s → JetKernel p) : W V π σ = 0 := by
          change (∑' v, jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask V) σ v *
            (∏ j : Fin d.external, ψ.jetValue (π j) (v (Fin.natAdd (d.pairs + d.pairs) j)).1
              (v (Fin.natAdd (d.pairs + d.pairs) j)).2)) = 0
          have he (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
              jetWickMatchingTerm d.family g.value (jetKernelOneStepMaskedInput d.family d.mask V) σ v = 0 := by
            erw [jetWickMatchingTerm, ite_eq_right hc, mul_zero]
          simp only [he, zero_mul, tsum_zero]
        rw [hz K, hz L]
    let c := (Nat.factorial (n + 2) : ℂ)⁻¹
    let b := c * jetKernelOneStepDatumNormalization d.family * d.family.wickSign
    exact hK.trans ((congrArg (c * ·) (show (∑ π : Equiv.Perm (Fin d.external),
      (Equiv.Perm.sign π : ℂ) * (b * ∑ σ, W K π σ)) = ∑ π : Equiv.Perm (Fin d.external),
        (Equiv.Perm.sign π : ℂ) * (b * ∑ σ, W L π σ) from
      Finset.sum_congr rfl fun π _ => congrArg (fun u => (Equiv.Perm.sign π : ℂ) * (b * u))
        (Finset.sum_congr rfl fun σ _ => hw π σ))).trans hL.symm)
  · have hzK (V : Fin s → JetKernel p) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
        (JetKernel.oneStepColorContraction g s d V).value (n + 2) a x = 0 := by
      unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
      simp only [JetKernel.oneStepSector]
      exact dite_eq_right (Ne.symm hd)
    simp only [JetKernel.lowForm, hzK, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.RG
