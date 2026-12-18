-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedRootSmearing

/-! # Summing the tested singleton roots -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 MeasureTheory

/-- Combine the tested singleton roots. The translated origin mass pays
the source-profile sum and the outgoing field positions together. -/
theorem packet8RouteB_orderedSingleton_tested_eq_of_rootTests
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {U V : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (hV : PhysicalT2SourceCovariant p V)
    (A : Pt → ℂ) (hA : Summable fun u => ‖A u‖)
    (c : Fin 3) (n : ℕ) (R : ℝ) (S : Set ℂ)
    (hMassU : ∀ a : Fin n → JetLeg, Summable (fun q : OrderedFieldRoot × (Fin n → Pt) =>
      ‖orderedFieldRoot g U [(0,c)] q.1 n a q.2‖))
    (hMassV : ∀ a : Fin n → JetLeg, Summable (fun q : OrderedFieldRoot × (Fin n → Pt) =>
      ‖orderedFieldRoot g V [(0,c)] q.1 n a q.2‖))
    (hRoot : ∀ i : OrderedFieldRoot,
      RouteBTestedEq R S n (routeBSmear₁ A c (fun w => orderedFieldRoot g U w i))
        (routeBSmear₁ A c (fun w => orderedFieldRoot g V w i))) :
    RouteBTestedEq R S n (routeBSmear₁ A c (orderedField g U))
      (routeBSmear₁ A c (orderedField g V)) := by
  intro φ hφ
  let J := OrderedFieldRoot
  let Y := Fin n → Pt
  let tested (W : SourceWord → Raw) (a : Fin n → JetLeg) (i : J) (x : Y) :=
    routeBSmear₁ A c (fun w => orderedFieldRoot g W w i) n a x *
      ∏ l, φ.jetValue l (a l) (x l)
  let coeff (W : SourceWord → Raw) (a : Fin n → JetLeg) (x : Y) :=
    routeBSmear₁ A c (orderedField g W) n a x * ∏ l, φ.jetValue l (a l) (x l)
  have assemble (W : SourceWord → Raw) (hW : PhysicalT2SourceCovariant p W)
      (hWmass : ∀ a : Fin n → JetLeg, Summable (fun q : J × Y =>
        ‖orderedFieldRoot g W [(0,c)] q.1 n a q.2‖))
      (a : Fin n → JetLeg) :
      Summable (coeff W a) ∧
      Summable (fun i => ∑' x, tested W a i x) ∧
      (∑' x, coeff W a x) = ∑' i, ∑' x, tested W a i x := by
    let e : Pt ≃ Pt :=
      ⟨selectedPatchFourierCoord, selectedPatchFourierCoord,
        fun z => by ext <;> simp [selectedPatchFourierCoord],
        fun z => by ext <;> simp [selectedPatchFourierCoord]⟩
    have hA' : Summable (fun t => ‖A (e t)‖) := hA.comp_injective e.injective
    obtain ⟨hAbs, hSplit⟩ := packet8RouteB_orderedField_smear_roots hW g [(0,c)]
      (fun t => A (e t)) hA' a (hWmass a)
    have hTranslate (t : Pt) : [(0,c)].map (physicalT2ShiftEdge t) = [(e t,c)] := by
      simp [physicalT2ShiftEdge, e]
    let F (q : (J × Y) × Pt) := A q.2 * orderedFieldRoot g W [(q.2,c)] q.1.1 n a q.1.2
    have hJoint : Summable (fun q => ‖F q‖) := by
      have h' := hAbs.comp_injective (Equiv.prodCongr e.symm (Equiv.refl (J × Y))).injective
      refine h'.prod_symm.congr (fun q => ?_)
      change ‖A (e (e.symm q.2)) * orderedFieldRoot g W
        ([(0,c)].map (physicalT2ShiftEdge (e.symm q.2))) q.1.1 n a q.1.2‖ = ‖F q‖
      simp only [hTranslate, Equiv.apply_symm_apply, F]
    have hSwap (x : Y) :
        routeBSmear₁ A c (orderedField g W) n a x =
          ∑' i, routeBSmear₁ A c (fun w => orderedFieldRoot g W w i) n a x := by
      simp only [hTranslate] at hSplit
      unfold routeBSmear₁
      rw [← e.tsum_eq (fun z => A z * orderedField g W [(z,c)] n a x), hSplit]
      exact tsum_congr (fun i => e.tsum_eq
        (fun z => A z * orderedFieldRoot g W [(z,c)] i n a x))
    let P (x : Y) := ∏ l, φ.jetValue l (a l) (x l)
    let M := ∏ l, ∫ k, ‖((φ l (a l).1).jet (a l).2).density k‖
      ∂((φ l (a l).1).jet (a l).2).spectralMeasure
    have hTest (x : Y) : ‖P x‖ ≤ M := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun l _ => ((φ l (a l).1).jet (a l).2).norm_value_le _)
    have hF : Summable (fun q => F q * P q.1.2) := by
      apply Summable.of_norm
      refine (hJoint.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro q
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hTest q.1.2) (norm_nonneg _)
    have hTested : Summable (fun q : J × Y => tested W a q.1 q.2) := by
      refine hF.prod.congr (fun q => ?_)
      simp only [tested, routeBSmear₁, F, P, tsum_mul_right]
    have hCoeff (x : Y) : coeff W a x = ∑' i, tested W a i x := by
      unfold coeff
      rw [hSwap x, ← tsum_mul_right]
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
