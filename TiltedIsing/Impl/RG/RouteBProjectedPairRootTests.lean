-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairRootSmearing

/-! # Summing the tested roots of the two-anchor field -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 MeasureTheory

/-- Equality of the tested signed root contributions gives equality of
the entire smeared pair field. Absolute relative mass justifies moving
both anchor sums and the test through the root sum. -/
theorem packet8RouteB_orderedPair_tested_eq_of_relativeRootTests
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U V : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (hV : PhysicalT2SourceCovariant p V)
    (A B : Pt → ℂ) (hA : Summable fun u => ‖A u‖) (hB : Summable fun v => ‖B v‖)
    (c : Fin 2 → Fin 3) (n : ℕ) (R : ℝ) (S : Set ℂ)
    (hMassU : ∀ a : Fin n → JetLeg, Summable (fun q : Pt × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖orderedFieldRoot g U [(0,c 0),(q.1,c 1)] q.2.1 n a q.2.2‖))
    (hMassV : ∀ a : Fin n → JetLeg, Summable (fun q : Pt × (OrderedFieldRoot × (Fin n → Pt)) =>
      ‖orderedFieldRoot g V [(0,c 0),(q.1,c 1)] q.2.1 n a q.2.2‖))
    (hRoot : ∀ i : OrderedFieldRoot,
      RouteBTestedEq R S n (routeBSmear₂ A B c (fun w => orderedFieldRoot g U w i))
        (routeBSmear₂ A B c (fun w => orderedFieldRoot g V w i))) :
    RouteBTestedEq R S n (routeBSmear₂ A B c (orderedField g U))
      (routeBSmear₂ A B c (orderedField g V)) := by
  intro φ hφ
  let J := OrderedFieldRoot
  let Y := Fin n → Pt
  let tested (W : SourceWord → Raw) (a : Fin n → JetLeg) (i : J) (x : Y) :=
    routeBSmear₂ A B c (fun w => orderedFieldRoot g W w i) n a x *
      ∏ l, φ.jetValue l (a l) (x l)
  let coeff (W : SourceWord → Raw) (a : Fin n → JetLeg) (x : Y) :=
    routeBSmear₂ A B c (orderedField g W) n a x * ∏ l, φ.jetValue l (a l) (x l)
  have assemble (W : SourceWord → Raw) (hW : PhysicalT2SourceCovariant p W)
      (hWmass : ∀ a : Fin n → JetLeg, Summable (fun q : Pt × (J × Y) =>
        ‖orderedFieldRoot g W [(0,c 0),(q.1,c 1)] q.2.1 n a q.2.2‖))
      (a : Fin n → JetLeg) :
      Summable (coeff W a) ∧
      Summable (fun i => ∑' x, tested W a i x) ∧
      (∑' x, coeff W a x) = ∑' i, ∑' x, tested W a i x := by
    obtain ⟨hAbs, hSplit⟩ := packet8RouteB_orderedPair_smear_roots_of_relativeRootMass hW
      g A B hA hB c a (hWmass a)
    let F (q : (J × Y) × (Pt × Pt)) :=
      (A q.2.1 * B q.2.2) * orderedFieldRoot g W [(q.2.1,c 0),(q.2.2,c 1)] q.1.1 n a q.1.2
    let P (x : Y) := ∏ l, φ.jetValue l (a l) (x l)
    let M := ∏ l, ∫ k, ‖((φ l (a l).1).jet (a l).2).density k‖
      ∂((φ l (a l).1).jet (a l).2).spectralMeasure
    have hTest (x : Y) : ‖P x‖ ≤ M := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun l _ => ((φ l (a l).1).jet (a l).2).norm_value_le _)
    have hF : Summable (fun q => F q * P q.1.2) := by
      have hF' : Summable (fun q => ‖F q‖) := hAbs.prod_symm
      apply Summable.of_norm
      refine (hF'.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro q
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hTest q.1.2) (norm_nonneg _)
    have hTested : Summable (fun q : J × Y => tested W a q.1 q.2) := by
      refine hF.prod.congr (fun q => ?_)
      simp only [tested, routeBSmear₂, F, P, tsum_mul_right]
    have hCoeff (x : Y) : coeff W a x = ∑' i, tested W a i x := by
      unfold coeff
      rw [hSplit x, ← tsum_mul_right]
      apply tsum_congr
      intro i
      simp only [tested, routeBSmear₂, tsum_mul_right]
    refine ⟨hTested.prod_symm.prod.congr (fun x => (hCoeff x).symm), hTested.prod, ?_⟩
    simp_rw [hCoeff]
    exact hTested.prod_symm.tsum_prod.symm.trans
      (((Equiv.prodComm Y J).tsum_eq (fun q : J × Y => tested W a q.1 q.2)).trans
        hTested.tsum_prod)
  have hLeft (a : Fin n → JetLeg) := assemble U hU hMassU a
  have hRight (a : Fin n → JetLeg) := assemble V hV hMassV a
  refine ⟨fun a => (hLeft a).1, fun a => (hRight a).1, ?_⟩
  change (∑ a, ∑' x, coeff U a x) = ∑ a, ∑' x, coeff V a x
  simp_rw [(hLeft _).2.2, (hRight _).2.2]
  rw [← Summable.tsum_finsetSum (fun a _ => (hLeft a).2.1),
    ← Summable.tsum_finsetSum (fun a _ => (hRight a).2.1)]
  exact tsum_congr fun i => (hRoot i φ hφ).2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
