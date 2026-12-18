-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceDyadic
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickDeterminant
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Dyadic dilation in the signed routed reference integral -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private noncomputable def referenceHalfMomentum : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  ({ (1 / 2 : ℝ) • LinearMap.id with
    invFun := fun x => (2 : ℝ) • x
    left_inv := fun x => by
      change (2 : ℝ) • ((1 / 2 : ℝ) • x) = x
      rw [smul_smul]
      norm_num
    right_inv := fun x => by
      change (1 / 2 : ℝ) • ((2 : ℝ) • x) = x
      rw [smul_smul]
      norm_num } : ReferenceSamplingPlane ≃ₗ[ℝ] ReferenceSamplingPlane).toContinuousLinearEquiv

private theorem referenceHalfMomentum_det :
    |LinearMap.det referenceHalfMomentum.toLinearEquiv.toLinearMap| = 1 / 4 := by
  change |LinearMap.det ((1 / 2 : ℝ) •
    (LinearMap.id : ReferenceSamplingPlane →ₗ[ℝ] ReferenceSamplingPlane))| = 1 / 4
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  norm_num [ReferenceSamplingPlane]

private theorem referenceHalfMomentum_angular (x : ReferenceSamplingPlane) :
    referenceWickAngularMomentum (referenceHalfMomentum x) =
      (1 / 2 : ℝ) • referenceWickAngularMomentum x := by
  change referencePairCoordinates ((2 * Real.pi) • -((1 / 2 : ℝ) • x)) =
    (1 / 2 : ℝ) • referencePairCoordinates ((2 * Real.pi) • (-x))
  rw [← smul_neg, smul_comm (2 * Real.pi) (1 / 2 : ℝ), map_smul]

private theorem referenceHalfShell_multiplier
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells (criticalHalfCutoff D) z true j w ((1 / 2 : ℝ) • q) =
      2 * criticalComplexShells D z true j w q := by
  let z' (k : ℕ) := z (k - 1)
  have hs : (fun k => z' (k + 1)) = z := by
    funext k
    simp only [z', Nat.add_sub_cancel]
  conv_lhs => rw [← hs, physicalPacketFour_referenceMultiplier_rebase]
  exact physicalPacketFour_referenceMultiplier_dyadic D z z' j
    (by simp only [z', Nat.add_sub_cancel]) w q

private theorem referenceDyadic_weight (q r b m : ℕ) (hr : r ≤ q + 1) (hb : b = q + 1 - r + m) :
    (1 / 4 : ℂ) ^ (q + 1 - r) * (2 ^ q * (2 ^ b / 2 ^ r)) = 2 ^ m / 2 := by
  let L := q + 1 - r
  have hExp : q + b + 1 = 2 * L + r + m := by dsimp [L]; omega
  have hTwo : (2 : ℂ) ≠ 0 := by norm_num
  change (1 / 4 : ℂ) ^ L * (2 ^ q * (2 ^ b / 2 ^ r)) = 2 ^ m / 2
  rw [show (1 / 4 : ℂ) = (2 ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul, ← div_eq_inv_mul]
  calc
    _ = (2 : ℂ) ^ (q + b) / 2 ^ (2 * L + r) := by
      rw [pow_add, pow_add]
      field_simp
    _ = 2 ^ m / 2 := by
      apply (div_eq_div_iff (pow_ne_zero _ hTwo) hTwo).mpr
      rw [← pow_succ, ← pow_add, hExp]
      congr 1
      omega

/-- Dyadic dilation of a signed, connected Wick integral under transport of its
actual vertex symbols. The internal lines double and each independent loop
measure contributes a quarter. The net factor is one for the quartic and
one half for the quadratic symbol (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_referenceWickRoutedIntegral_dyadic_of_vertexSymbols
    (D₀ : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2) (heven : ∀ v, Even (d v))
    (K : Fin r → JetKernel (criticalHalfCutoff D₀).shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hK : ∀ v, (K v).ReferenceFlavorNeutral) (hK₀ : ∀ v, (K₀ v).ReferenceFlavorNeutral) :
    let T : (ℝ × ℝ) → ℝ × ℝ := fun u => (1 / 2 : ℝ) • u
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let slot (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
    (∀ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤,
      (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) = 0 →
      let G := diracWickConnectedIncidence (A.owner (Fin.natAdd (q + q) 0))
        A.blackVertex A.whiteVertex σ hc
      let a := A.wickCenterCharges σ D₀.shell.p w α u
      ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
        let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
        (∀ e, criticalComplexShells D₀ z true j (w e) (t e) ≠ 0) →
        ∀ v, mask v (b ∘ slot v) →
          (K v).symbol (d v + 1) (b ∘ slot v) (T ∘ ℓ ∘ slot v) =
            ((2 : ℂ) ^ (d v / 2) / 2) * (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v)) →
    coefficientRgReferenceWickRoutedIntegral (criticalHalfCutoff D₀) z j A σ w α (T ∘ u) d hd K mask =
      ((2 : ℂ) ^ ((n - 1) / 2) / 2) *
        coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w α u d hd K₀ mask := by
  intro T b slot hvertex
  let D := criticalHalfCutoff D₀
  let R := referenceHalfMomentum
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (1 / 2 : ℝ) • LinearMap.id
  change coefficientRgReferenceWickRoutedIntegral D z j A σ w α (T ∘ u) d hd K mask =
    _ * coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w α u d hd K₀ mask
  have hR (x : ReferenceSamplingPlane) :
      referenceWickAngularMomentum (R x) = T (referenceWickAngularMomentum x) :=
    referenceHalfMomentum_angular x
  have hu (i : Fin (n + 1)) :
      jetLabelSign (α i) • (T ∘ u) i = T (jetLabelSign (α i) • u i) :=
    (S.map_smul _ _).symm
  have hS : Function.Injective S := by
    intro x y h
    change (1 / 2 : ℝ) • x = (1 / 2 : ℝ) • y at h
    exact smul_right_injective (ℝ × ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0) h
  have hzero : (∑ i, infraredPhysicalMomenta D.shell.p α (T ∘ u) i) = 0 ↔
      (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) = 0 := by
    rw [jetPhysicalMomentum_sum, jetPhysicalMomentum_sum,
      referenceWordMomentum_eq_zero_of_flavorNeutral _ (fun i => (α i, JetMultiIndex.zero)) hα,
      referenceWordMomentum_eq_zero_of_flavorNeutral _ (fun i => (α i, JetMultiIndex.zero)) hα,
      zero_add, zero_add]
    unfold jetQuasiMomentum
    simp only [hu]
    change (∑ i, S (jetLabelSign (α i) • u i)) = 0 ↔ _
    rw [← map_sum S]
    exact map_eq_zero_iff S hS
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · simp only [coefficientRgReferenceWickRoutedIntegral, dite_eq_left hc]
    by_cases hm : (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) = 0
    · simp only [hm, hzero.mpr hm, ite_true]
      let G := diracWickConnectedIncidence (A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1))))
        A.blackVertex A.whiteVertex σ hc
      let a := A.wickCenterCharges σ D₀.shell.p w α u
      let a' := A.wickCenterCharges σ D.shell.p w α (T ∘ u)
      let B := coefficientRgReferenceRoutedSymbol D₀ z j A σ w α u d hd K₀ mask
      let B' := coefficientRgReferenceRoutedSymbol D z j A σ w α (T ∘ u) d hd K mask
      change jetKernelOneStepDatumNormalization A *
          ((Equiv.Perm.sign σ : ℤ) * ∫ k, B' (G.routeMomenta a' k)) =
        ((2 : ℂ) ^ ((n - 1) / 2) / 2) * (jetKernelOneStepDatumNormalization A *
          ((Equiv.Perm.sign σ : ℤ) * ∫ k, B (G.routeMomenta a k)))
      by_cases hneutral : ∀ v, ∑ i : Fin (A.words v).length,
          referenceFlavorCharge (b ((A.words v).get i)) = 0
      · have hcharge (p : Fin 2 → ℝ × ℝ) (v : Fin r) :
            jetWordMomentum p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) = 0 :=
          referenceWordMomentum_eq_zero_of_flavorNeutral _ _ (hneutral v)
        have ha : a' = R ∘ a := by
          funext v
          apply referenceWickAngularMomentum_injective
          simp only [a', a, Function.comp_apply, hR,
            GaussianOccurrenceFamily.wickCenterCharges, referenceWickAngularMomentum_center]
          change jetWordMomentum D.shell.p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
              ∑ i, (if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • (T ∘ u) i else 0) =
            T (jetWordMomentum D₀.shell.p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) +
              ∑ i, (if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0))
          rw [hcharge, hcharge, zero_add, zero_add]
          change _ = S (∑ i : Fin (n + 1),
            if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0)
          rw [map_sum S]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs
          · exact hu i
          · exact S.map_zero.symm
        have hsize : r ≤ q + 1 := by
          have h := Fintype.card_congr G.treeLoopEquiv
          rw [Fintype.card_sum, Fintype.card_fin,
            Fintype.card_subtype_compl (· = G.root), Fintype.card_subtype_eq, Fintype.card_fin] at h
          omega
        have hpoint (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
            B' (R ∘ G.routeMomenta a k) = (2 ^ q * ((2 : ℂ) ^ (∑ v, d v / 2) / 2 ^ r)) * B (G.routeMomenta a k) := by
          let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
          let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
          have ht : referenceWickAngularMomentum ∘ (R ∘ G.routeMomenta a k) = T ∘ t :=
            funext fun e => hR (G.routeMomenta a k e)
          have hℓ : Fin.append (Fin.append ((T ∘ t) ∘ σ.symm) (T ∘ t)) (T ∘ u) =
              T ∘ ℓ := by
            funext i
            refine Fin.addCases (fun l => ?_) (fun l => ?_) i
            · refine Fin.addCases (fun e => ?_) (fun e => ?_) l <;> simp only [ℓ, Fin.append_left, Fin.append_right, Function.comp_apply]
            · simp only [ℓ, Fin.append_right, Function.comp_apply]
          have hline (e : Fin q) :
              criticalComplexShells D z true j (w e) (T (t e)) =
                2 * criticalComplexShells D₀ z true j (w e) (t e) :=
            referenceHalfShell_multiplier D₀ z j (w e) (t e)
          unfold B' B coefficientRgReferenceRoutedSymbol
          simp only [ht, hℓ]
          change ((∏ e, criticalComplexShells D z true j (w e) (T (t e))) *
              ∏ v, if mask v (b ∘ slot v) then
                (K v).symbol (d v + 1) (b ∘ slot v) (T ∘ ℓ ∘ slot v) else 0) =
            (2 ^ q * ((2 : ℂ) ^ (∑ v, d v / 2) / 2 ^ r)) * ((∏ e, criticalComplexShells D₀ z true j (w e) (t e)) *
              ∏ v, if mask v (b ∘ slot v) then
                (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0)
          simp only [hline]
          by_cases hactive : ∀ e, criticalComplexShells D₀ z true j (w e) (t e) ≠ 0
          · have hv (v : Fin r) :
                (if mask v (b ∘ slot v) then
                  (K v).symbol (d v + 1) (b ∘ slot v) (T ∘ ℓ ∘ slot v) else 0) =
                ((2 : ℂ) ^ (d v / 2) / 2) *
                  (if mask v (b ∘ slot v) then
                    (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0) := by
              split_ifs with h
              · exact hvertex hc hm k hactive v h
              · simp
            simp only [hv, Finset.prod_mul_distrib, Finset.prod_div_distrib,
              Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring
          · push Not at hactive
            obtain ⟨e, he⟩ := hactive
            have he' : (2 : ℂ) * criticalComplexShells D₀ z true j (w e) (t e) = 0 :=
              mul_eq_zero.mpr (Or.inr he)
            rw [Finset.prod_eq_zero (Finset.mem_univ e) he',
              Finset.prod_eq_zero (Finset.mem_univ e) he, zero_mul, zero_mul, mul_zero]
        have hI : (∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
              B' (G.routeMomenta (R ∘ a) k)) =
            ((|LinearMap.det R.toLinearEquiv.toLinearMap| ^ (q + 1 - r) : ℝ) : ℂ) *
              (2 ^ q * ((2 : ℂ) ^ (∑ v, d v / 2) / 2 ^ r)) *
              ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
                B (G.routeMomenta a k) := by
          simpa only [Fintype.card_fin] using
            G.integral_routeMomenta_scaling_of_product R a B B' _ hpoint
        rw [ha, hI, show |LinearMap.det R.toLinearEquiv.toLinearMap| = 1 / 4
          from referenceHalfMomentum_det]
        push_cast
        rw [referenceDyadic_weight q r _ _ hsize (A.sum_referenceDegreeWeights d hd heven hsize)]
        ring
      · push Not at hneutral
        obtain ⟨v, hv⟩ := hneutral
        have hslot (i : Fin (A.words v).length) :
            slot v (Fin.cast (hd v) i) = (A.words v).get i := by
          simp [slot, GaussianOccurrenceFamily.routedSlotsEquiv, GaussianOccurrenceFamily.wordSlotsEquiv]
        have hv' : (∑ i : Fin (d v + 2), referenceFlavorCharge ((b ∘ slot v) i)) ≠ 0 := by
          rw [← (finCongr (hd v)).sum_comp (fun i => referenceFlavorCharge ((b ∘ slot v) i))]
          simpa only [finCongr_apply, Function.comp_apply, hslot] using hv
        have hB (k) : B k = 0 := by
          unfold B coefficientRgReferenceRoutedSymbol
          apply mul_eq_zero.mpr
          right
          apply Finset.prod_eq_zero (Finset.mem_univ v)
          split_ifs
          · exact (hK₀ v).symbol_eq_zero _ _ hv'
          · rfl
        have hB' (k) : B' k = 0 := by
          unfold B' coefficientRgReferenceRoutedSymbol
          apply mul_eq_zero.mpr
          right
          apply Finset.prod_eq_zero (Finset.mem_univ v)
          split_ifs
          · exact (hK v).symbol_eq_zero _ _ hv'
          · rfl
        simp only [hB, hB', MeasureTheory.integral_zero, mul_zero]
    · simp only [hm, mt hzero.mp hm, ite_false, MeasureTheory.integral_zero, mul_zero]
  · simp only [coefficientRgReferenceWickRoutedIntegral, dite_eq_right hc, mul_zero]

end TiltedIsing.Impl.RG.Packet3
