-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopAmbientBand
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumTrace
import TiltedIsing.Impl.Reference.NativeUVInputGaussianTrace
import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingTraceProductOrder
import Mathlib.Tactic

/-! # Coupling-order trace and product for the transported C.3 band -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The transported source-free derivative splits into the opposite-source
trace and the product with the binomial allocation of bare coupling labels
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). This holds on any auxiliary Fourier carrier. -/
theorem nativeUVC3TopCoupling_eq_markedTraceProduct_order
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let D := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let V := referenceDensityTorusInteraction L hL ambient 1 (referenceUV_potentialFourier L v)
    let ρ (ω : Bool) (z : T) := referenceUV_densityOnTorus L hL ambient ω z
    let K (k : ℕ) (ω : Bool) (z : T) := gaussianCovarianceJointCumulant C
      (Fin.lastCases (referenceUV_externalSubstitution P (ρ ω z))
        (fun _ : Fin k => referenceUV_externalSubstitution P V))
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
    (referenceDensityTorusInteraction_even_zeroScalar L hL ambient 1 (referenceUV_potentialFourier L v)).1
  have hX (i : I) (z : T × T) : GrassmannEven (X i z) := by
    unfold X
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL ambient true _).mul
        (referenceUV_densityOnTorus_even L hL ambient false _)
    · exact referenceUV_densityOnTorus_even L hL ambient true _
    · exact referenceUV_densityOnTorus_even L hL ambient false _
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
  have hFormal := nativeUVGaussianCumulant_insertInteraction_traceProduct
    L ambient C P (fun _ : I => V) (fun _ => hV) g p m hgp hgm hpm S hg hp hm v hv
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
      let z₀ := if ω then z.1 else z.2
      have hMark : W a z = referenceUV_externalSubstitution P (ρ ω z₀) := by
        cases ω
        · exact hMinus z
        · exact hPlus z
      have H := cumulant_insert_constant C Z a ha (fun i => W i z) (hCom z)
        (referenceUV_externalSubstitution P V) (fun i hi => hBase i (hZ hi) z)
      change B (insert a Z) z = gaussianCovarianceJointCumulant C
        (Fin.lastCases (W a z) (fun _ : Fin Z.card => referenceUV_externalSubstitution P V)) at H
      rw [hMark] at H
      exact H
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

end TiltedIsing.Impl.Reference
