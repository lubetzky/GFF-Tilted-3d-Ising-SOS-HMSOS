-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectedIntegral
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRoutedTransport
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOrderedIntegral
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteCarrier
import Mathlib.Tactic

/-! # Physical-to-folded transport on the original signed Wick matching -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Compare the two exact signed matching integrals on an eligible
resize, with the same datum, permutation, retained legs, and child
masks. Charge neutrality supplies the common ordinary routing.
The child identity is used only on the active shell words. -/
theorem foldedTaylorWickRoutedIntegral_transport_of_childSymbols
    (D : AdaptedInfraredCutoffData) (s : {x : ℝ // 0 < x})
    (hs : s.val ≤ (physicalNativeShellChart D).shell.dStar.val)
    (E : InfraredShellData) (z : ℕ → ℝ) (hz : z 0 = 0)
    {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, 1 + z k ≠ 0)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → Momentum)
    (degree : Fin r → ℕ) (hd : ∀ v, (A.words v).length = degree v + 2)
    (K : Fin r → JetKernel chartCellFermi)
    (mask : (v : Fin r) → (Fin (degree v + 2) → Fin 4) → Prop)
    (hu : ∀ i, momentumNorm (u i) ≤ chartCellSamplingRadius E j) :
    let D' := criticalResizeCutoff (physicalNativeShellChart D) s hs
    let T := foldedCellToPhysicalMomentum D'
    let J := |(foldedCellToPhysicalFrequency D').toLinearEquiv.toLinearMap.det|⁻¹
    let F (a : Fin 4) (p : Momentum) :=
      foldedTaylorWickLegFactor J (foldedTaylorPhysicalLineFactor D') a p
    ∀ P : Fin r → JetKernel D'.shell.p,
      (∀ v, (K v).ReferenceFlavorNeutral) → (∀ v, (P v).ReferenceFlavorNeutral) →
      (∀ v m (b : Fin (m + 1) → Fin 4) (p : Fin (m + 1) → Momentum),
        JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) b p →
        (∑ i, infraredPhysicalMomenta chartCellFermi b p i) = 0 →
        (∑ i, referenceFlavorCharge (b i)) = 0 →
        (K v).symbol m b p = ((J : ℂ) * ∏ i, F (b i) (p i)) *
          (P v).symbol m b (T ∘ p)) →
      foldedTaylorWickRoutedIntegral D' z j A σ w α u degree hd K mask =
        ((J : ℂ) * ∏ i, F (α i) (u i)) *
          coefficientRgReferenceWickRoutedIntegral D' (fun k => (z k : ℂ)) j
            A σ w α (T ∘ u) degree hd P mask := by
  intro D' T J F P hKN hPN hChild
  unfold foldedTaylorWickRoutedIntegral coefficientRgReferenceWickRoutedIntegral
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  swap
  · simp [hc]
  rw [dite_eq_left hc, dite_eq_left hc]
  let root := A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1)))
  let R := foldedCellToPhysicalFrequency D'
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
  let C := A.wickCenterCharges σ chartCellFermi w α u
  let C' := A.wickCenterCharges σ D'.shell.p w α (T ∘ u)
  let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
  let slot (v : Fin r) (i : Fin (degree v + 2)) := A.routedSlotsEquiv degree hd ⟨v, i⟩
  let vlabel (v : Fin r) := b ∘ slot v
  have hslot (v : Fin r) :
      ∑ i, referenceFlavorCharge (vlabel v i) =
        ∑ i : Fin (A.words v).length, referenceFlavorCharge (b ((A.words v).get i)) := by
    exact Equiv.sum_comp (finCongr (hd v).symm)
      (fun i => referenceFlavorCharge (b ((A.words v).get i)))
  by_cases hneutral : ∀ v, ∑ i, referenceFlavorCharge (vlabel v i) = 0
  swap
  · push Not at hneutral
    obtain ⟨v, hv⟩ := hneutral
    have hK₀ (p : Fin (degree v + 2) → Momentum) : (K v).symbol (degree v + 1) (vlabel v) p = 0 :=
      (hKN v).symbol_eq_zero _ _ hv
    have hP₀ (p : Fin (degree v + 2) → Momentum) : (P v).symbol (degree v + 1) (vlabel v) p = 0 :=
      (hPN v).symbol_eq_zero _ _ hv
    have hmaskedK (p : Fin (degree v + 2) → Momentum) :
        (if mask v (vlabel v) then (K v).symbol (degree v + 1) (vlabel v) p else 0) = 0 := by
      rw [hK₀]
      simp
    have hmaskedP (p : Fin (degree v + 2) → Momentum) :
        (if mask v (vlabel v) then (P v).symbol (degree v + 1) (vlabel v) p else 0) = 0 := by
      rw [hP₀]
      simp
    have hhK (p : Fin (q + q + (n + 1)) → Momentum) :
        (∏ v, if mask v (vlabel v) then (K v).symbol (degree v + 1) (vlabel v) (p ∘ slot v) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (hmaskedK (p ∘ slot v))
    have hhP (p : Fin (q + q + (n + 1)) → Momentum) :
        (∏ v, if mask v (vlabel v) then (P v).symbol (degree v + 1) (vlabel v) (p ∘ slot v) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (hmaskedP (p ∘ slot v))
    simp only [vlabel, slot, b, Function.comp_def] at hhK hhP
    simp only [coefficientRgReferenceRoutedSymbol, Function.comp_def]
    simp only [hhK, hhP, mul_zero, ite_self, integral_zero]
  have hword (p : Fin 2 → Momentum) (v : Fin r) :
      jetWordMomentum p (fun i => (b ((A.words v).get i), JetMultiIndex.zero)) = 0 := by
    apply referenceWordMomentum_eq_zero_of_flavorNeutral
    exact (hslot v).symm.trans (hneutral v)
  have hC : C' = R ∘ C := foldedTaylorWickCenterCharges_eq_of_fermiNeutral D' A σ w α u
    (hword chartCellFermi) (hword D'.shell.p)
  have htot :
      (∑ i, infraredPhysicalMomenta D'.shell.p α (T ∘ u) i) =
        T (∑ i, infraredPhysicalMomenta chartCellFermi α u i) := by
    rw [← A.wickCenterCharges_total root σ hc D'.shell.p w α (T ∘ u),
      ← A.wickCenterCharges_total root σ hc chartCellFermi w α u]
    change referenceWickAngularMomentum (∑ v, C' v) = T (referenceWickAngularMomentum (∑ v, C v))
    rw [hC, show (∑ v, (R ∘ C) v) = R (∑ v, C v) from (map_sum R.toLinearEquiv C _).symm]
    exact foldedCellToPhysicalFrequency_angular D' _
  have hzero :
      (∑ i, infraredPhysicalMomenta D'.shell.p α (T ∘ u) i) = 0 ↔
        (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0 := by
    rw [htot]
    have h0 : (T 0 : Momentum) = 0 := map_zero T
    exact ⟨fun h => T.injective (h.trans h0.symm), fun h => h ▸ h0⟩
  by_cases he : (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0
  swap
  · simp only [ite_eq_right he, ite_eq_right (mt hzero.mp he), integral_zero, mul_zero]
  simp only [ite_eq_left he, ite_eq_left (hzero.mpr he)]
  let d := criticalHalfCutoff D'
  let g := criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff D' 0) true)
    z (criticalCumulativeNormalization z) true j
  have hg : g = criticalComplexShells D' (fun k => (z k : ℂ)) true j := by
    have hZ (k : ℕ) : (criticalCumulativeNormalization z k : ℂ) =
        criticalComplexCumulativeNormalization (fun i => (z i : ℂ)) k := by
      induction k with
      | zero => simp [criticalCumulativeNormalization, criticalComplexCumulativeNormalization]
      | succ k ih =>
        simp only [criticalCumulativeNormalization, criticalComplexCumulativeNormalization,
          Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, ih]
    dsimp only [g, d]
    rw [criticalCausalShells_eq_outer D' z (criticalCumulativeNormalization z) hz rfl true j]
    simp only [hZ]
    rfl
  let kMom (p : Fin q → ReferenceSamplingPlane) :=
    Fin.append (Fin.append (referenceWickAngularMomentum ∘ p ∘ σ.symm)
      (referenceWickAngularMomentum ∘ p)) u
  let L (v : Fin r) (p : Fin q → ReferenceSamplingPlane) :=
    if mask v (vlabel v) then (K v).symbol (degree v + 1) (vlabel v) (kMom p ∘ slot v) else 0
  let Q (v : Fin r) (p : Fin q → ReferenceSamplingPlane) :=
    if mask v (vlabel v) then
      (P v).symbol (degree v + 1) (vlabel v)
        (Fin.append (Fin.append (referenceWickAngularMomentum ∘ p ∘ σ.symm)
          (referenceWickAngularMomentum ∘ p)) (T ∘ u) ∘ slot v) else 0
  have hrouted := foldedTaylorRoutedIntegral_eq_of_childTransport D s hs z j A root σ hc w α u C L Q
  have h := hrouted (by
    intro k v p hfast
    have hline (e : Fin q) : momentumNorm (referenceWickAngularMomentum (p e)) ≤
        chartCellSamplingRadius E j := by
      have he' := Finset.prod_ne_zero_iff.mp hfast e (Finset.mem_univ e)
      change g (w e) (referenceWickAngularMomentum ((R ∘ p) e)) ≠ 0 at he'
      apply printedFixedRatioFoldedCausalTaylorMultiplier_support D' E z hz hj hguard (w e)
      rw [foldedTaylorMultiplier_eq_physicalResize D s hs z j (w e)]
      have hEq : referenceWickAngularMomentum ((R ∘ p) e) =
          T (referenceWickAngularMomentum (p e)) := foldedCellToPhysicalFrequency_angular D' (p e)
      rw [hEq] at he'
      exact mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (by norm_num))
        (mul_ne_zero (mul_ne_zero (by split_ifs <;> simp [Complex.I_ne_zero])
          (Complex.ofReal_ne_zero.mpr (div_pos (mul_pos (by norm_num) D'.shell.dStar.property) Real.pi_pos).ne')) he')
    have hCarr := (A.wickWord_carrier_of_routeMomenta root σ hc chartCellFermi w α u degree hd he hu
      k hline v)
    have hmap :
        Fin.append (Fin.append (referenceWickAngularMomentum ∘ (R ∘ p) ∘ σ.symm)
          (referenceWickAngularMomentum ∘ (R ∘ p))) (T ∘ u) = T ∘ kMom p := by
      funext a
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · refine Fin.addCases (fun e => ?_) (fun e => ?_) a
        · simpa only [Fin.append_left, Function.comp_apply, kMom] using
            foldedCellToPhysicalFrequency_angular D' (p (σ.symm e))
        · simpa only [Fin.append_left, Fin.append_right, Function.comp_apply, kMom] using
            foldedCellToPhysicalFrequency_angular D' (p e)
      · simp only [Fin.append_right, kMom, Function.comp_apply]
    have hQ : Q v (R ∘ p) = if mask v (vlabel v) then
        (P v).symbol (degree v + 1) (vlabel v) (T ∘ (kMom p ∘ slot v)) else 0 := by
      dsimp only [Q]
      rw [hmap, Function.comp_assoc]
    rw [hQ]
    dsimp only [L]
    split_ifs with hm
    · have h' := hChild v (degree v + 1) (vlabel v) (kMom p ∘ slot v) hCarr.1 hCarr.2 (hneutral v)
      change _ = ((J : ℂ) * ∏ i, F (vlabel v i) (kMom p (slot v i))) * _ at h'
      have hprod : (∏ i : Fin (degree v + 2), F (vlabel v i) (kMom p (slot v i))) =
          ∏ i : Fin (A.words v).length, F (b ((A.words v).get i)) (kMom p ((A.words v).get i)) :=
        Equiv.prod_comp (finCongr (hd v).symm)
          (fun i => F (b ((A.words v).get i)) (kMom p ((A.words v).get i)))
      rw [hprod] at h'
      exact h'
    · exact (mul_zero _).symm)
  let Ret := (J : ℂ) * ∏ i, F (α i) (u i)
  let H (c : ℂ) := jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) * c)
  let loops := {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
  let cell (k : loops) :=
    let p := G.routeMomenta C k
    (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D' z j (w e) (referenceWickAngularMomentum (p e))) *
      ∏ v, L v p
  let phys (a : Fin r → ReferenceSamplingPlane) (k : loops) :=
    let p := G.routeMomenta a k
    (∏ e, g (w e) (referenceWickAngularMomentum (p e))) * ∏ v, Q v p
  have heq : (∫ k : loops, cell k) = Ret * ∫ k : loops, phys (R ∘ C) k := h
  unfold coefficientRgReferenceRoutedSymbol
  rw [← hg]
  change H (∫ k : loops, cell k) = Ret * H (∫ k : loops, phys C' k)
  rw [heq, hC]
  unfold H
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
