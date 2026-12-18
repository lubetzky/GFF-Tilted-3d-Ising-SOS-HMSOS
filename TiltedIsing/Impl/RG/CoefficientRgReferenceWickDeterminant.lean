-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickJacobian
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOrderedIntegral
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # The determinant factor of a signed reference matching -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The loop change of coordinates, written in the reference sampling
plane. It compares the two physical momenta at the same adapted
momentum (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
@[expose] noncomputable def coefficientRgReferenceChartMap
    (D D₀ : AdaptedInfraredCutoffData) : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  referencePairCoordinates.trans
    ((D₀.A.trans D.A.symm).trans referencePairCoordinates.symm)

/-- The angular momentum convention commutes with the loop coordinate change. -/
theorem coefficientRgReferenceChartMap_angular (D D₀ : AdaptedInfraredCutoffData)
    (x : ReferenceSamplingPlane) :
    referenceWickAngularMomentum (coefficientRgReferenceChartMap D D₀ x) =
      D.A.symm (D₀.A (referenceWickAngularMomentum x)) := by
  unfold referenceWickAngularMomentum
  simp only [← map_neg, ← map_smul]
  simp [coefficientRgReferenceChartMap]

/-- The loop Jacobian is the ratio of inverse chart determinants. -/
theorem coefficientRgReferenceChartMap_det (D D₀ : AdaptedInfraredCutoffData) :
    |LinearMap.det (coefficientRgReferenceChartMap D D₀).toLinearEquiv.toLinearMap| =
      |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| /
        |LinearMap.det D.A.toLinearEquiv.toLinearMap| := by
  let T := (D₀.A.trans D.A.symm).toLinearEquiv
  let P := referencePairCoordinates.symm.toLinearEquiv
  have hdet : LinearMap.det (coefficientRgReferenceChartMap D D₀).toLinearEquiv.toLinearMap =
      LinearMap.det T.toLinearMap := by
    change LinearMap.det (P.toLinearMap.comp (T.toLinearMap.comp P.symm.toLinearMap)) = _
    rw [← LinearMap.comp_assoc]
    exact LinearMap.det_conj T.toLinearMap P
  have hsymm : LinearMap.det D.A.symm.toLinearEquiv.toLinearMap =
      (LinearMap.det D.A.toLinearEquiv.toLinearMap)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right D.A.toLinearEquiv.det_mul_det_symm
  rw [hdet, show T.toLinearMap = D.A.symm.toLinearEquiv.toLinearMap.comp
    D₀.A.toLinearEquiv.toLinearMap from rfl, LinearMap.det_comp, hsymm, abs_mul, abs_inv]
  ring

/-- The exact occurrence partition balances the incoming field-degree
powers against the loop count and outgoing field-degree power. A
quadratic word has weight zero and a quartic word has weight one. -/
theorem GaussianOccurrenceFamily.sum_referenceDegreeWeights
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (heven : ∀ v, Even (d v)) (hsize : r ≤ q + 1) :
    ∑ v, d v / 2 = (q + 1 - r) + (n - 1) / 2 := by
  have hc : (∑ v, d v) + 2 * r = q + q + (n + 1) := by
    calc
      _ = ∑ v, (d v + 2) := by simp [Finset.sum_add_distrib, mul_comm]
      _ = _ := by simpa only [Fintype.card_sigma, Fintype.card_fin] using
        Fintype.card_congr (A.routedSlotsEquiv d hd)
  have hd' (v : Fin r) : d v = 2 * (d v / 2) := by
    obtain ⟨a, ha⟩ := heven v
    omega
  have hsum : 2 * (∑ v, d v / 2) = ∑ v, d v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (hd' v).symm
  rw [← hsum] at hc
  have hc' : 2 * (∑ v, d v / 2) + 2 * r = 2 * q + n + 1 := by omega
  have hn : 1 ≤ n := by omega
  have hdiv : 2 * ((n - 1) / 2) = n - 1 := by omega
  omega

/-- Scaling the neutral incoming symbols at the active routed momenta
gives the correct determinant power for the actual signed Wick
matching. Incoming two-leg terms are unchanged and quartic terms
carry one ratio of determinants. The same sign, masks and occurrence
weights are used on both charts (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgReferenceWickRoutedIntegral_detScaling_of_vertices
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2) (heven : ∀ v, Even (d v))
    (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hK : ∀ v, (K v).ReferenceFlavorNeutral) (hK₀ : ∀ v, (K₀ v).ReferenceFlavorNeutral) :
    let T := D₀.A.trans D.A.symm
    let Δ := (|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
      |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ)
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
            (Δ : ℂ) ^ (d v / 2) * (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v)) →
    coefficientRgReferenceWickRoutedIntegral D z j A σ w α (T ∘ u) d hd K mask =
      (Δ : ℂ) ^ ((n - 1) / 2) *
        coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w α u d hd K₀ mask := by
  intro T Δ b slot hvertex
  let R := coefficientRgReferenceChartMap D D₀
  have hR (x : ReferenceSamplingPlane) :
      referenceWickAngularMomentum (R x) = T (referenceWickAngularMomentum x) :=
    coefficientRgReferenceChartMap_angular D D₀ x
  have hu (i : Fin (n + 1)) :
      jetLabelSign (α i) • (T ∘ u) i = T (jetLabelSign (α i) • u i) :=
    (T.toContinuousLinearMap.map_smul _ _).symm
  have hzero : (∑ i, infraredPhysicalMomenta D.shell.p α (T ∘ u) i) = 0 ↔
      (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) = 0 := by
    rw [jetPhysicalMomentum_sum, jetPhysicalMomentum_sum,
      referenceWordMomentum_eq_zero_of_flavorNeutral _ (fun i => (α i, JetMultiIndex.zero)) hα,
      referenceWordMomentum_eq_zero_of_flavorNeutral _ (fun i => (α i, JetMultiIndex.zero)) hα,
      zero_add, zero_add]
    unfold jetQuasiMomentum
    simp only [hu]
    change (∑ i, T.toContinuousLinearMap (jetLabelSign (α i) • u i)) = 0 ↔ _
    rw [← map_sum T.toContinuousLinearMap]
    exact map_eq_zero_iff T T.injective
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
        (Δ : ℂ) ^ ((n - 1) / 2) * (jetKernelOneStepDatumNormalization A *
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
          change _ = T.toLinearEquiv.toAddEquiv.toAddMonoidHom _
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs
          · exact hu i
          · exact T.map_zero.symm
        have hsize : r ≤ q + 1 := by
          have h := Fintype.card_congr G.treeLoopEquiv
          rw [Fintype.card_sum, Fintype.card_fin,
            Fintype.card_subtype_compl (· = G.root), Fintype.card_subtype_eq, Fintype.card_fin] at h
          omega
        have hpoint (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
            B' (R ∘ G.routeMomenta a k) = (Δ : ℂ) ^ (∑ v, d v / 2) * B (G.routeMomenta a k) := by
          let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
          let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
          have ht : referenceWickAngularMomentum ∘ (R ∘ G.routeMomenta a k) = T ∘ t :=
            funext fun e => coefficientRgReferenceChartMap_angular D D₀ (G.routeMomenta a k e)
          have hℓ : Fin.append (Fin.append ((T ∘ t) ∘ σ.symm) (T ∘ t)) (T ∘ u) =
              T ∘ ℓ := by
            funext i
            refine Fin.addCases (fun l => ?_) (fun l => ?_) i
            · refine Fin.addCases (fun e => ?_) (fun e => ?_) l <;> simp only [ℓ, Fin.append_left, Fin.append_right, Function.comp_apply]
            · simp only [ℓ, Fin.append_right, Function.comp_apply]
          have hline (e : Fin q) :
              criticalComplexShells D z true j (w e) (T (t e)) =
                criticalComplexShells D₀ z true j (w e) (t e) := by
            have h := criticalComplexReferenceShell_eq_of_sameAdaptedCutoff D D₀ hs hχ z j (w e) (D₀.A (t e))
            rw [D₀.A.symm_apply_apply] at h
            exact h
          unfold B' B coefficientRgReferenceRoutedSymbol
          simp only [ht, hℓ]
          change ((∏ e, criticalComplexShells D z true j (w e) (T (t e))) *
              ∏ v, if mask v (b ∘ slot v) then
                (K v).symbol (d v + 1) (b ∘ slot v) (T ∘ ℓ ∘ slot v) else 0) =
            (Δ : ℂ) ^ (∑ v, d v / 2) * ((∏ e, criticalComplexShells D₀ z true j (w e) (t e)) *
              ∏ v, if mask v (b ∘ slot v) then
                (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0)
          simp only [hline]
          by_cases hactive : ∀ e, criticalComplexShells D₀ z true j (w e) (t e) ≠ 0
          · have hv (v : Fin r) :
                (if mask v (b ∘ slot v) then
                  (K v).symbol (d v + 1) (b ∘ slot v) (T ∘ ℓ ∘ slot v) else 0) =
                (Δ : ℂ) ^ (d v / 2) *
                  (if mask v (b ∘ slot v) then
                    (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0) := by
              split_ifs with h
              · exact hvertex hc hm k hactive v h
              · simp
            simp only [hv, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            ring
          · push Not at hactive
            obtain ⟨e, he⟩ := hactive
            rw [Finset.prod_eq_zero (Finset.mem_univ e) he, zero_mul, zero_mul, mul_zero]
        have hI : (∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
              B' (G.routeMomenta (R ∘ a) k)) =
            ((|LinearMap.det R.toLinearEquiv.toLinearMap| ^ (q + 1 - r) : ℝ) : ℂ) *
              (Δ : ℂ) ^ (∑ v, d v / 2) *
              ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
                B (G.routeMomenta a k) := by
          simpa only [Fintype.card_fin] using
            G.integral_routeMomenta_scaling_of_product R a B B' _ hpoint
        have hΔ : Δ ≠ 0 := div_ne_zero
          (abs_ne_zero.mpr (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero)
          (abs_ne_zero.mpr (LinearEquiv.isUnit_det' D₀.A.toLinearEquiv).ne_zero)
        have hdet : |LinearMap.det R.toLinearEquiv.toLinearMap| = Δ⁻¹ := by
          exact (coefficientRgReferenceChartMap_det D D₀).trans (by simp [Δ, inv_div])
        rw [ha, hI, hdet, A.sum_referenceDegreeWeights d hd heven hsize,
          Complex.ofReal_pow, Complex.ofReal_inv, inv_pow, pow_add,
          inv_mul_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hΔ))]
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

end TiltedIsing.Impl.RG
