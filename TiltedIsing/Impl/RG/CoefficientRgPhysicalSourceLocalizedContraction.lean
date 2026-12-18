-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAlternatingPairing
import Mathlib.Tactic

/-! # The localized marked bilinear in the selected contracted step -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators Classical

/-- Replace only the marked input by its localized black–white remainder.
The ordering is supplied by the two slots of the marked input word.
All ordinary inputs keep their original color masks. -/
@[expose] noncomputable def sourceRGRawLocalizedBilinearInput
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel) :
    (i : Fin (r + 1)) → (Fin (d.family.words i).length → JetLeg) →
      (Fin (d.family.words i).length → ℤ × ℤ) → ℂ :=
  Function.update (sourceRGRawMaskedInput d.family d.mask U) root fun α x =>
    if (α (b 0)).1.val % 2 = 0 ∧ (α (b 1)).1.val % 2 ≠ 0 ∧ d.mask root α then
      let K (y : Fin 2 → ℤ × ℤ) :=
        sourceRGRawMaskedInput d.family d.mask U root α (y ∘ b.symm)
      K (x ∘ b) - sourceBilinearLocal K (x ∘ b)
    else 0

/-- The centered mass controls the ordered low test of the actual normalized
contraction of a localized black–white marked input. The summability
conclusion also applies to every permuted family of retained low fields
and supplies the exchange needed for exterior alternation. -/
theorem JetKernelOneStepColorDatum.localizedOrderedPairing_of_centeredMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    {R L M : ℝ} (hL : 1 ≤ L) (hR : R ≤ L * s)
    (φ : JetLowFamily R d.external)
    (hM : ∀ q : Fin d.external → ℂ, (∀ t, ‖q t‖ ≤ R) →
      Summable (sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U) ∧
        (∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U v) ≤ M) :
    let F := jetKernelOneStepNormalizedContraction d.family g.value
      (sourceRGRawLocalizedBilinearInput d root b U)
    (∀ α, Summable (fun x => F α x * ∏ t, φ.jetValue t (α t) (x t))) ∧
      ‖∑ α, ∑' x, F α x * ∏ t, φ.jetValue t (α t) (x t)‖ ≤
        (L ^ (2 * d.external) * ((s ^ 2 * (d.external.factorial : ℝ)) * M)) *
          ∏ t, ∑ v : Fin 4, ∫ q, ‖(φ t v).density q‖ ∂(φ t v).spectralMeasure := by
  intro F
  let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
  let A := Fin (d.pairs + d.pairs + d.external) → JetLeg
  let i := (d.family.words root).get (b 0)
  let l := (d.family.words root).get (b 1)
  let z (α : A) (x : X) := fun j => (α j, x j)
  let w (α : A) (x : X) := sourceRGMarkedOccurrenceAssignment (z α x) i l 0
  let P (x : X) : Fin 2 → ℤ × ℤ := ![x i, x l]
  let K (α : A) (y : Fin 2 → ℤ × ℤ) := sourceRGRawMaskedInput d.family d.mask U root
    (fun j => α ((d.family.words root).get j)) (y ∘ b.symm)
  let J (α : A) (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) d.family *
      ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput d.family d.mask U u
        (fun j => α ((d.family.words u).get j)) (fun j => (v ((d.family.words u).get j)).2)
  let V (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    renormalizedVertexCumulant d.family (fun f j => g.value
      (v (sourceBlackBlock d.pairs d.external f)) (v (sourceWhiteBlock d.pairs d.external j)))
  let good (α : A) :=
    (α i).1.val % 2 = 0 ∧ (α l).1.val % 2 ≠ 0 ∧
      d.mask root (fun j => α ((d.family.words root).get j))
  let D (α : A) (x : X) :=
    if good α then (K α (P x) - sourceBilinearLocal (K α) (P x)) *
      (J α (w α x) * V (z α x))
    else 0
  let T (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    ∏ t, φ.jetValue t (v (sourceRetainedBlock d.pairs d.external t)).1
      (v (sourceRetainedBlock d.pairs d.external t)).2
  let c := jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) d.family
  let C (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :=
    c * jetKernelOneStepInputProduct d.family (sourceRGRawLocalizedBilinearInput d root b U) v *
      V v * T v
  have hC (α : A) (x : X) : C (z α x) = D α x * T (z α x) := by
    unfold C jetKernelOneStepInputProduct
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    have hP : (fun t : Fin 2 => x ((d.family.words root).get (b t))) = P x := by
      funext t
      fin_cases t <;> rfl
    have hroot :
        sourceRGRawLocalizedBilinearInput d root b U root
          (fun j => α ((d.family.words root).get j)) (fun j => x ((d.family.words root).get j)) =
        if good α then K α (P x) - sourceBilinearLocal (K α) (P x) else 0 := by
      unfold sourceRGRawLocalizedBilinearInput
      rw [Function.update_self]
      change (if good α then K α (fun t => x ((d.family.words root).get (b t))) -
          sourceBilinearLocal (K α) (fun t => x ((d.family.words root).get (b t))) else 0) = _
      rw [hP]
    have hOrd :
        (∏ u ∈ Finset.univ.erase root, sourceRGRawLocalizedBilinearInput d root b U u
          (fun j => (z α x ((d.family.words u).get j)).1)
          (fun j => (z α x ((d.family.words u).get j)).2)) =
        ∏ u ∈ Finset.univ.erase root, sourceRGRawMaskedInput d.family d.mask U u
          (fun j => α ((d.family.words u).get j)) (fun j => (w α x ((d.family.words u).get j)).2) := by
      apply Finset.prod_congr rfl
      intro u hu
      have hne := Finset.ne_of_mem_erase hu
      simp only [sourceRGRawLocalizedBilinearInput, Function.update_of_ne hne]
      congr 1
      funext j
      exact congrArg Prod.snd
        (sourceRGCenteredMarkedWord_ordinarySlot d.family (z α x) root u hne (b 0) (b 1) j 0).symm
    change c * (sourceRGRawLocalizedBilinearInput d root b U root
      (fun j => α ((d.family.words root).get j)) (fun j => x ((d.family.words root).get j)) * _) *
        V (z α x) * T (z α x) = _
    simp only [z] at hOrd ⊢
    rw [hroot, hOrd]
    by_cases h : good α
    · simp only [D, J, c, ite_eq_left h]
      ac_rfl
    · simp [D, h]
  obtain ⟨hcov, hOrd, hMark⟩ := hU.unweightedMasses_of_scale G.scale_pos hs₁ hb₀
  have hD (α : A) : Summable fun x => ‖D α x‖ := by
    by_cases h : good α
    · simp only [D, ite_eq_left h]
      have ht := (d.bilinearTest_absolute_and_centered_of_shellControl g G hs₁ root b α
        h.1 h.2.1 h.2.2 U 0 pivot hcov hOrd hMark).1
      exact ht
    · simp [D, h]
  have hsum : Summable fun v => ‖C v‖ := by
    apply sourceRGCompletePairing_summable_of_labelSums
    intro α
    let m (t : Fin d.external) :=
      let ψ := ((φ t (α (sourceRetainedBlock d.pairs d.external t)).1).jet
        (α (sourceRetainedBlock d.pairs d.external t)).2)
      ∫ q, ‖ψ.density q‖ ∂ψ.spectralMeasure
    have hm (x : X) : ‖T (z α x)‖ ≤ ∏ t, m t := by
      rw [show ‖T (z α x)‖ = ∏ t, ‖φ.jetValue t
          (α (sourceRetainedBlock d.pairs d.external t))
          (x (sourceRetainedBlock d.pairs d.external t))‖ by simp [T, z, norm_prod]]
      gcongr with t _
      exact JetLowFunction.norm_value_le _ _
    simpa only [z] using ((hD α).mul_right (∏ t, m t)).of_nonneg_of_le
      (fun x : X => norm_nonneg (C (z α x))) (fun x => by
        rw [hC, norm_mul]
        exact mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _))
  obtain ⟨hpair, heq⟩ := sourceRGOrderedContraction_pairing_of_summable
    d.family g.value (sourceRGRawLocalizedBilinearInput d root b U) φ hsum
  refine ⟨hpair, ?_⟩
  change (∑ α, ∑' x, F α x * ∏ t, φ.jetValue t (α t) (x t)) = ∑' v, C v at heq
  rw [heq, sourceRGCompletePairing_eq_labelSum_of_summable C hsum]
  have hlink :
      (∑ α : A, ∑' x : X, C (fun j => (α j, x j))) =
        ∑ α : A, ∑' x : X, D α x * T (z α x) :=
    Finset.sum_congr rfl fun α _ => tsum_congr (hC α)
  have hsplit : (∑ α : A, ∑' x, D α x * T (z α x)) =
      ∑ α : A, if good α then ∑' x, (K α (P x) - sourceBilinearLocal (K α) (P x)) *
        (J α (w α x) * V (z α x)) * T (z α x) else 0 := by
    apply Finset.sum_congr rfl
    intro α _
    by_cases h : good α <;> simp [D, h]
  rw [hlink, hsplit]
  exact d.bilinearTest_lowPairing_norm_le_of_centeredMass g G hs₁ root b U pivot hb₀ hU hL hR φ hM

/-- The selected physical marked bilinear estimate survives the signed exterior
average. The output factorial of the low form cancels the same factorial
in the selected occurrence bound (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedAlternatingPairing_norm_le_of_centeredMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    {R L M : ℝ} (hL : 1 ≤ L) (hR : R ≤ L * s)
    (φ : JetLowFamily R d.external)
    (hM : ∀ q : Fin d.external → ℂ, (∀ t, ‖q t‖ ≤ R) →
      Summable (sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U) ∧
        (∑' v, sourceRGCenteredColorMass g κ s d root (b 0) (b 1) q U v) ≤ M) :
    let F := jetKernelOneStepAlternatingContraction d.family g.value
      (sourceRGRawLocalizedBilinearInput d root b U)
    ‖(d.external.factorial : ℂ)⁻¹ *
      ∑ α, ∑' x, F α x * ∏ t, φ.jetValue t (α t) (x t)‖ ≤
      (L ^ (2 * d.external) * (s ^ 2 * M)) *
        ∏ t, ∑ v : Fin 4, ∫ q, ‖(φ t v).density q‖ ∂(φ t v).spectralMeasure := by
  intro F
  let mass (t : Fin d.external) :=
    ∑ v : Fin 4, ∫ q, ‖(φ t v).density q‖ ∂(φ t v).spectralMeasure
  let P := ∏ t, mass t
  let B := (L ^ (2 * d.external) * ((s ^ 2 * (d.external.factorial : ℝ)) * M)) * P
  let K := jetKernelOneStepNormalizedContraction d.family g.value
    (sourceRGRawLocalizedBilinearInput d root b U)
  have htest (π : Equiv.Perm (Fin d.external)) :=
    d.localizedOrderedPairing_of_centeredMass g G hs₁ root b U pivot hb₀ hU hL hR
      (fun t => φ (π t)) hM
  have hB (π : Equiv.Perm (Fin d.external)) :
      ‖∑ α, ∑' x, K α x *
        ∏ t, JetLowFamily.jetValue (fun i => φ (π i)) t (α t) (x t)‖ ≤ B := by
    have hh := (htest π).2
    change _ ≤ (L ^ (2 * d.external) * ((s ^ 2 * (d.external.factorial : ℝ)) * M)) *
      ∏ t, mass (π t) at hh
    rwa [Equiv.prod_comp] at hh
  have hout := sourceRGAlternatingPairing_norm_le_of_ordered
    d.nonconstant K φ (fun π => (htest π).1) hB
  change _ ≤ (L ^ (2 * d.external) * (s ^ 2 * M)) * P
  refine hout.trans_eq ?_
  have hfac : (d.external.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero d.external
  change B / (d.external.factorial : ℝ) = _
  dsimp only [B]
  generalize (d.external.factorial : ℝ) = f at hfac ⊢
  apply (div_eq_iff hfac).2
  ring

/-- The localized root word can be passed through the canonical raw
color entry point. Applying the same root mask again is idempotent.
Both values retain the signed exterior average. -/
theorem sourceRGRawColorContraction_localizedBilinear_value
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let K := sourceRGRawLocalizedBilinearInput d root b U
    let W := Function.update U root (sourceRGRawSector (K root))
    sourceRGRawColorContraction g (r + 1) d W d.external α x =
      jetKernelOneStepAlternatingContraction d.family g.value K α x := by
  intro K W
  have hK : sourceRGRawMaskedInput d.family d.mask W = K := by
    funext v a y
    by_cases hv : v = root
    · subst v
      unfold sourceRGRawMaskedInput
      dsimp only [W]
      rw [Function.update_self, sourceRGRawSector, dite_eq_left rfl]
      by_cases hm : d.mask root a
      · simp only [ite_eq_left hm]
      · rw [ite_eq_right hm]
        simp only [K, sourceRGRawLocalizedBilinearInput, Function.update_self,
          hm, and_false, ite_false]
    · simp only [W, K, sourceRGRawLocalizedBilinearInput, Function.update_of_ne hv,
        sourceRGRawMaskedInput]
  change sourceRGRawSector (n := d.external)
    (jetKernelOneStepAlternatingContraction d.family g.value
    (sourceRGRawMaskedInput d.family d.mask W)) d.external α x = _
  rw [hK, sourceRGRawSector, dite_eq_left rfl]
  rfl

end TiltedIsing.Impl.RG
