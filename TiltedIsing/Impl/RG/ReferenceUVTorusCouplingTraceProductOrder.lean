-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedProductLabels
public import TiltedIsing.Impl.RG.ReferenceUVTraceProductLabelSplit
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.RG.FirstSourcesSquarefreeConvolution
import Mathlib.Tactic

/-! # Coupling-order readout of the source-free trace and product -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem integratedBareWord_zeroSource
    {r : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (i : Fin (r+0)) :
    referenceUV_torusIntegratedBareWord L hL M v (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) i =
        referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v) := by
  obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := r) (n := 0)).surjective i
  unfold referenceUV_torusIntegratedBareWord
  simp only [Equiv.symm_apply_apply]
  cases k with
  | inl k => rfl
  | inr k => exact Fin.elim0 k

set_option backward.isDefEq.respectTransparency false in
/-- At zero remaining source order the two marked factors are indexed
by the split of the repeated coupling labels. Their label count is
exactly the binomial coefficient. -/
theorem referenceUV_torusCoupling_eq_markedTraceProduct_order
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let D := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    let ρ (ω : Bool) (z : T) := referenceUV_densityOnTorus L hL M ω z
    let K (k : ℕ) (ω : Bool) := referenceUV_torusOneMarkedCumulant (r := k)
      L hL M h n v (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) P ω
    gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V) =
      (∫ z : T × T, v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
          (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra D d)
            (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V)))) +
      ∑ k ∈ Finset.range (r+1), r.choose k •
        (∫ z : T × T, v (z.1-z.2) • (K k true z.1 * K (r-k) false z.2)) := by
  classical
  intro T D C V ρ K
  let I := Fin (r+3)
  let b : Fin r ↪ I := Fin.castAddEmb 3
  let S : Finset I := Finset.univ.map b
  let E : Fin r ≃ S := Equiv.ofBijective
    (fun i => ⟨b i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h => b.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  let g : I := Fin.natAdd r (0 : Fin 3)
  let p : I := Fin.natAdd r (1 : Fin 3)
  let m : I := Fin.natAdd r (2 : Fin 3)
  have hs {i : I} (hi : i ∈ S) : i.val < r := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.isLt
  have hg : g ∉ S := fun h => (Nat.lt_irrefl r) (hs h)
  have hp : p ∉ S := by intro h; have H := hs h; change r+1 < r at H; omega
  have hm : m ∉ S := by intro h; have H := hs h; change r+2 < r at H; omega
  have hgp : g ≠ p := by intro h; have H := congrArg Fin.val h; change r+0 = r+1 at H; omega
  have hgm : g ≠ m := by intro h; have H := congrArg Fin.val h; change r+0 = r+2 at H; omega
  have hpm : p ≠ m := by intro h; have H := congrArg Fin.val h; change r+1 = r+2 at H; omega
  let X (i : I) (z : T × T) := if i = g then ρ true z.1 * ρ false z.2 else
    if i = p then ρ true z.1 else if i = m then ρ false z.2 else V
  let W (i : I) (z : T × T) := referenceUV_externalSubstitution P (X i z)
  let B (Z : Finset I) (z : T × T) := gaussianCovarianceJointCumulant C (fun i : Z => W i z)
  have hV : GrassmannEven V :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL M 1 (referenceUV_potentialFourier L v)).1
  have hX (i : I) (z : T × T) : GrassmannEven (X i z) := by
    unfold X
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL M true _).mul
        (referenceUV_densityOnTorus_even L hL M false _)
    · exact referenceUV_densityOnTorus_even L hL M true _
    · exact referenceUV_densityOnTorus_even L hL M false _
    · exact hV
  have hCom (z : T × T) (i j : I) : Commute (W i z) (W j z) :=
    ((hX i z).commute (X j z)).map _
  have hBase (i : I) (hi : i ∈ S) (z : T × T) : W i z = referenceUV_externalSubstitution P V := by
    have h₁ : i ≠ g := fun h => hg (h ▸ hi)
    have h₂ : i ≠ p := fun h => hp (h ▸ hi)
    have h₃ : i ≠ m := fun h => hm (h ▸ hi)
    simp only [W, X, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
  have hPlus (z : T × T) : W p z = referenceUV_externalSubstitution P (ρ true z.1) := by
    simp [W, X, hgp.symm]
  have hMinus (z : T × T) : W m z = referenceUV_externalSubstitution P (ρ false z.2) := by
    simp [W, X, hgm.symm, hpm.symm]
  have hFormal := referenceUV_torusCumulant_insertInteraction_traceProduct
    L h (h+(n : ℤ)) M P (fun _ : I => V) (fun _ => hV) g p m hgp hgm hpm S hg hp hm v hv
  change gaussianCovarianceJointCumulant C
    (fun i : ↥(insert g S) => referenceUV_externalSubstitution P (if i.val = g then V else V)) =
      (∫ z : T × T, v (z.1-z.2) • B (insert m (insert p S)) z) +
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : T × T, v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z) at hFormal
  have hArg : (fun i : ↥(insert g S) =>
      referenceUV_externalSubstitution P (if i.val = g then V else V)) =
      (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V) := by
    funext i
    rw [ite_self]
  rw [hArg] at hFormal
  have hLHS : gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V) =
    gaussianCovarianceJointCumulant C (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V) :=
    referenceUV_gaussianCovarianceJointCumulant_equiv C
      (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V)
      (fun _ _ => Commute.refl (referenceUV_externalSubstitution P V)) (referenceUV_markedLabelEquiv S g hg E)
  refine hLHS.trans (hFormal.trans ?_)
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [] with z
    apply congrArg (v (z.1-z.2) • ·)
    have H := referenceUV_gaussianCovarianceJointCumulant_insert_two_last
      C S p m hp hm hpm E (fun i => W i z) (hCom z) (referenceUV_externalSubstitution P V)
      (fun i => hBase i i.property z)
    change B (insert m (insert p S)) z = _ at H
    rw [H, hPlus z, hMinus z]
  · rw [referenceUV_labelAntidiagonal_sum_eq_powerset S
      (fun a b => ∫ z : T × T, v (z.1-z.2) • (B (insert p a) z * B (insert m b) z))]
    let F (a b : ℕ) := ∫ z : T × T, v (z.1-z.2) • (K a true z.1 * K b false z.2)
    have hcard : S.card = r := by simp [S]
    refine (Finset.sum_congr rfl ?_).trans ((firstSource_subset_card_convolution S F).trans ?_)
    swap
    · exact congrArg (fun t : ℕ => ∑ k ∈ Finset.range (t+1), t.choose k • F k (t-k)) hcard
    intro U hU
    have hSub (Z : Finset I) (hZ : Z ⊆ S) (ω : Bool) (z : T × T) :
        B (insert (if ω then p else m) Z) z = K Z.card ω (if ω then z.1 else z.2) := by
      let a := if ω then p else m
      have haS : a ∉ S := by cases ω <;> simp [a, hp, hm]
      have ha : a ∉ Z := fun h => haS (hZ h)
      let J : Fin (Z.card+0) ≃ Z := (finCongr (by simp)).trans (Fintype.equivFin Z).symm
      refine referenceUV_torusOneMarkedCumulant_eq_of_labelEquiv (r := Z.card) (q := 0) L hL M h n v hv hev
        Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) P ω _ Z a ha J
        (fun i => W i z) (hCom z) ?_ ?_
      · intro i
        rw [integratedBareWord_zeroSource]
        exact hBase (J i) (hZ (J i).property) z
      · cases ω
        · exact hMinus z
        · exact hPlus z
    have hp' := hSub U (Finset.mem_powerset.mp hU) true
    have hm' := hSub (S \ U) Finset.sdiff_subset false
    unfold F
    apply integral_congr_ae
    filter_upwards [] with z
    rw [show B (insert p U) z = K U.card true z.1 from hp' z,
      show B (insert m (S \ U)) z = K (S \ U).card false z.2 from hm' z]
    have hd : (instDecidableEqFin (r+3) : DecidableEq I) = Classical.decEq I :=
      Subsingleton.elim _ _
    rw [hd]

end TiltedIsing.Impl.RG
