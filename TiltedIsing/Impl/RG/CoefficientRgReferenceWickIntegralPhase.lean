-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteSymmetry
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Phase transport for the complete signed Wick integral -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceFlavorCharge_sum_eq_zero_iff
    {n : ℕ} (b : Fin n → Fin 4) (E : Fin 4 → Fin 4) (F : Fin 2 ≃ Fin 2)
    (hF : ∀ a f, referenceFlavorCharge (E a) (F f) = referenceFlavorCharge a f) :
    (∑ i, referenceFlavorCharge (E (b i))) = 0 ↔
      (∑ i, referenceFlavorCharge (b i)) = 0 := by
  simp only [funext_iff, Finset.sum_apply, Pi.zero_apply]
  constructor
  · intro h f
    simpa only [hF] using h (F f)
  · intro h f
    obtain ⟨g, rfl⟩ := F.surjective f
    simpa only [hF] using h g

/-- Transport a pointwise phase of the complete routed product
through its signed matching integral. The covariance of the vertex
charges follows from exact separate flavor conservation. If any
original child word has nonzero charge, both signed integrals vanish.
The step keeps the same Wick permutation and loop variables,
including graphs with self- and parallel lines (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgReferenceWickRoutedIntegral_phase_of_routedSymbol
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (d : Fin r → ℕ)
    (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hK : ∀ v, (K v).ReferenceFlavorNeutral)
    (E : Fin 4 → Fin 4) (F : Fin 2 ≃ Fin 2)
    (hF : ∀ a f, referenceFlavorCharge (E a) (F f) = referenceFlavorCharge a f)
    (hB : ∀ f, E (jetBlackLabel f) = jetBlackLabel (F f))
    (hW : ∀ f, E (jetWhiteLabel f) = jetWhiteLabel (F f))
    (R : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane) (hR : MeasurePreserving R)
    (T : (ℝ × ℝ) ≃+ (ℝ × ℝ))
    (hT : ∀ x, referenceWickAngularMomentum (R x) = T (referenceWickAngularMomentum x))
    (u' : Fin (n + 1) → ℝ × ℝ)
    (hu : ∀ i, jetLabelSign (E (α i)) • u' i = T (jetLabelSign (α i) • u i))
    (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (c : ℂ)
    (hphase : ∀ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤,
      (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 →
      let root := A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1)))
      let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
      let a := A.wickCenterCharges σ D.shell.p w α u
      ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        coefficientRgReferenceRoutedSymbol D z j A σ (F ∘ w) (E ∘ α)
            u' d hd K mask (R ∘ G.routeMomenta a k) =
          c * coefficientRgReferenceRoutedSymbol D z j A σ w α u d hd K mask (G.routeMomenta a k)) :
    coefficientRgReferenceWickRoutedIntegral D z j A σ (F ∘ w) (E ∘ α) u' d hd K mask =
      c * coefficientRgReferenceWickRoutedIntegral D z j A σ w α u d hd K mask := by
  let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
    (fun e => jetWhiteLabel (w e))) α
  let b' := Fin.append (Fin.append (fun e => jetBlackLabel ((F ∘ w) (σ.symm e)))
    (fun e => jetWhiteLabel ((F ∘ w) e))) (E ∘ α)
  have hlabel : b' = E ∘ b := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [b, b', Fin.append_left, Function.comp_apply, hB]
      · simp only [b, b', Fin.append_left, Fin.append_right, Function.comp_apply, hW]
    · simp only [b, b', Fin.append_right, Function.comp_apply]
  have hα' : ∑ i, referenceFlavorCharge ((E ∘ α) i) = 0 :=
    (referenceFlavorCharge_sum_eq_zero_iff α E F hF).mpr hα
  have hzero : (∑ i, infraredPhysicalMomenta D.shell.p (E ∘ α) u' i) = 0 ↔
      (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 := by
    rw [jetPhysicalMomentum_sum, jetPhysicalMomentum_sum,
      referenceWordMomentum_eq_zero_of_flavorNeutral _ (fun i => ((E ∘ α) i, JetMultiIndex.zero)) hα',
      referenceWordMomentum_eq_zero_of_flavorNeutral _ (fun i => (α i, JetMultiIndex.zero)) hα,
      zero_add, zero_add]
    unfold jetQuasiMomentum
    simp only [Function.comp_apply, hu, ← map_sum, map_eq_zero_iff T T.injective]
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · simp only [coefficientRgReferenceWickRoutedIntegral, dite_eq_left hc]
    by_cases hm : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0
    · simp only [hm, hzero.mpr hm, ite_true]
      let root := A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1)))
      let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
      let S := coefficientRgReferenceRoutedSymbol D z j A σ w α u d hd K mask
      let S' := coefficientRgReferenceRoutedSymbol D z j A σ (F ∘ w) (E ∘ α) u' d hd K mask
      by_cases hwords : ∀ v, ∑ i : Fin (A.words v).length,
          referenceFlavorCharge (b ((A.words v).get i)) = 0
      · have hcharge (v : Fin r) :
            jetWordMomentum D.shell.p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) = 0 :=
          referenceWordMomentum_eq_zero_of_flavorNeutral _ _ (hwords v)
        have hcharge' (v : Fin r) :
            jetWordMomentum D.shell.p (fun i => (b' ((A.words v).get i), JetMultiIndex.zero)) = 0 := by
          apply referenceWordMomentum_eq_zero_of_flavorNeutral
          rw [hlabel]
          exact (referenceFlavorCharge_sum_eq_zero_iff _ E F hF).mpr (hwords v)
        have hroute := A.wickCenterCharges_map_of_fermiNeutral σ D.shell.p w (F ∘ w)
          α (E ∘ α) u u' R.toLinearEquiv.toAddEquiv.toAddMonoidHom T.toAddMonoidHom hT hu hcharge hcharge'
        let a := A.wickCenterCharges σ D.shell.p w α u
        change A.wickCenterCharges σ D.shell.p (F ∘ w) (E ∘ α) u' = R ∘ a at hroute
        change jetKernelOneStepDatumNormalization A *
            ((Equiv.Perm.sign σ : ℤ) * ∫ k, S' (G.routeMomenta
              (A.wickCenterCharges σ D.shell.p (F ∘ w) (E ∘ α) u') k)) =
          c * (jetKernelOneStepDatumNormalization A *
            ((Equiv.Perm.sign σ : ℤ) * ∫ k, S (G.routeMomenta a k)))
        rw [hroute]
        let Loop := {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
        let Q := MeasurableEquiv.piCongrRight
          (fun _ : {e : Fin q // e ∉ Set.range G.parentLine} => R.toHomeomorph.toMeasurableEquiv)
        have hQ : MeasurePreserving Q := volume_preserving_pi (fun _ => hR)
        have hi : (∫ k : Loop, S' (G.routeMomenta (R ∘ a) k)) =
            c * ∫ k : Loop, S (G.routeMomenta a k) := by
          rw [← hQ.integral_comp' (fun k => S' (G.routeMomenta (R ∘ a) k)), ← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with k
          change S' (G.routeMomenta (R ∘ a) (R ∘ k)) = c * S (G.routeMomenta a k)
          have hmap : G.routeMomenta (R ∘ a) (R ∘ k) = R ∘ G.routeMomenta a k :=
            G.routeMomenta_map R.toLinearEquiv.toAddEquiv.toAddMonoidHom a k
          rw [hmap]
          exact hphase hc hm k
        rw [hi]
        ring
      · push Not at hwords
        obtain ⟨v, hv⟩ := hwords
        let slot (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
        have hslot (i : Fin (A.words v).length) :
            slot (Fin.cast (hd v) i) = (A.words v).get i := by
          simp [slot, GaussianOccurrenceFamily.routedSlotsEquiv, GaussianOccurrenceFamily.wordSlotsEquiv]
        have hv' : (∑ i : Fin (d v + 2), referenceFlavorCharge (b (slot i))) ≠ 0 := by
          rw [← (finCongr (hd v)).sum_comp (fun i => referenceFlavorCharge (b (slot i)))]
          simpa only [finCongr_apply, hslot] using hv
        have hv'' : (∑ i : Fin (d v + 2), referenceFlavorCharge (b' (slot i))) ≠ 0 := by
          rw [hlabel]
          exact mt (referenceFlavorCharge_sum_eq_zero_iff _ E F hF).mp hv'
        have hvanish (y : Fin q → ReferenceSamplingPlane) : S y = 0 := by
          unfold S coefficientRgReferenceRoutedSymbol
          apply mul_eq_zero.mpr
          right
          apply Finset.prod_eq_zero (Finset.mem_univ v)
          split_ifs
          · exact (hK v).symbol_eq_zero _ _ hv'
          · rfl
        have hvanish' (y : Fin q → ReferenceSamplingPlane) : S' y = 0 := by
          unfold S' coefficientRgReferenceRoutedSymbol
          apply mul_eq_zero.mpr
          right
          apply Finset.prod_eq_zero (Finset.mem_univ v)
          split_ifs
          · exact (hK v).symbol_eq_zero _ _ hv''
          · rfl
        change jetKernelOneStepDatumNormalization A *
            ((Equiv.Perm.sign σ : ℤ) * ∫ k, S' (G.routeMomenta _ k)) =
          c * (jetKernelOneStepDatumNormalization A *
            ((Equiv.Perm.sign σ : ℤ) * ∫ k, S (G.routeMomenta _ k)))
        simp only [hvanish, hvanish', integral_zero, mul_zero]
    · simp only [hm, mt hzero.mp hm, ite_false, integral_zero, mul_zero]
  · simp only [coefficientRgReferenceWickRoutedIntegral, dite_eq_right hc, mul_zero]

end TiltedIsing.Impl.RG
