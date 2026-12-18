-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.JetKernelFormNull
import TiltedIsing.Impl.RG.RouteBProjectedJointMajorant
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

/-! # Reading the singleton symbol after summing its translated anchors -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Lozenge

/-- On every fixed bilinear colour sector smearing multiplies the pinned
symbol by the profile transform at the total momentum, including the
retained leg momenta and the Fermi transfer. -/
theorem packet8RouteB_smearedSingletonSymbol_of_originMass
    {p : Fin 2 → ℝ × ℝ} {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (A : Pt → ℂ) (hA : Summable fun z => ‖A z‖) (c : Fin 3) (i t : Fin 2)
    (q : Fin 2 → ℝ × ℝ)
    (hMass : ∀ m : Fin 2 → JetMultiIndex, Summable (fun x : Fin 2 → Pt =>
      ‖U [(0,c)] 2 (fun l => (![jetBlackLabel i, jetWhiteLabel t] l,m l)) x‖)) :
    let a := ![jetBlackLabel i, jetWhiteLabel t]
    sourceBilinearSymbol a (bilinear (0,c) (routeBSmear₁ A c U) a) q =
      (∑' z, A z * renormalizedLatticeCharacter ((p i - p t) + (q 0 - q 1))
        (selectedPatchFourierCoord z)) *
      sourceBilinearSymbol a (bilinear (0,c) (U [(0,c)]) a) q := by
  intro a
  let M := (p i - p t) + (q 0 - q 1)
  let χ (z : Pt) := renormalizedLatticeCharacter M (selectedPatchFourierCoord z)
  let Y := Fin 2 → Pt
  have hMom : jetQuasiMomentum a q = q 0 - q 1 := by
    simp [jetQuasiMomentum, a, Fin.sum_univ_two, jetLabelSign, jetBlackLabel, jetWhiteLabel, sub_eq_add_neg]
  have hAnchor : anchor (0,c) = 0 := by
    ext <;> simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]
  have hNormPhase (x : Y) : ‖jetSymbolPhase a q x‖ = 1 := by
    simpa only [jetSymbolPhase, Complex.ofReal_sum, Complex.ofReal_mul] using
      Complex.norm_exp_I_mul_ofReal
        (∑ l, jetLabelSign (a l) * momentumPairing (q l) (rgIntegerDisplacement (x l)))
  have hTerm (m : Fin 2 → JetMultiIndex) :
      (∑' x : Y, routeBSmear₁ A c U 2 (fun l => (a l,m l)) x * jetSymbolPhase a q x) =
        (∑' z, A z * χ z) *
          (∑' x : Y, U [(0,c)] 2 (fun l => (a l,m l)) x * jetSymbolPhase a q x) := by
    let b (l : Fin 2) := (a l,m l)
    have hm : jetWordMomentum p b = p i - p t := by
      have hb : b = ![(jetBlackLabel i,m 0),(jetWhiteLabel t,m 1)] := by
        funext l
        fin_cases l <;> rfl
      rw [hb, jetWordMomentum_quadratic]
    let row (z : Pt × Y) := A z.1 * U [(z.1,c)] 2 b z.2 * jetSymbolPhase a q z.2
    let E : Pt × Y ≃ Pt × Y :=
      { toFun := fun z => (z.1,fun l => z.2 l - selectedPatchFourierCoord z.1)
        invFun := fun z => (z.1,fun l => z.2 l + selectedPatchFourierCoord z.1)
        left_inv := by rintro ⟨v,x⟩; simp
        right_inv := by rintro ⟨v,x⟩; simp }
    let f (x : Y) := U [(0,c)] 2 b x * jetSymbolPhase a q x
    let h (z : Pt × Y) := (A z.1 * χ z.1) * f z.2
    have hRow (z : Pt × Y) : row z = h (E z) := by
      let v := selectedPatchFourierCoord z.1
      let x (l : Fin 2) := z.2 l - v
      have hBack : (fun l => x l + v) = z.2 := funext fun l => sub_add_cancel _ _
      have hv : selectedPatchFourierCoord v = z.1 := by
        ext <;> simp [v, selectedPatchFourierCoord]
      have hu := hU v [(0,c)] 2 b x
      simp only [List.map_cons, List.map_nil, physicalT2ShiftEdge, hv, hBack, zero_add, hm] at hu
      have hq := jetSymbolPhase_translate a q x v
      rw [hBack, hMom] at hq
      change _ = (A z.1 * χ z.1) * f x
      unfold row f χ M
      rw [hu, hq, renormalizedLatticeCharacter_add_momentum]
      ring
    have hA' : Summable (fun z : Pt => ‖A z * χ z‖) := by
      simpa only [χ, norm_mul, renormalizedLatticeCharacter_norm, mul_one] using hA
    have hf : Summable (fun x : Y => ‖f x‖) := by
      simpa only [f, norm_mul, hNormPhase, mul_one] using hMass m
    have hSum : Summable h := by
      have hN : Summable (fun z : Pt × Y => ‖A z.1 * χ z.1‖ * ‖f z.2‖) := by
        apply (summable_prod_of_nonneg (f := fun z : Pt × Y => ‖A z.1 * χ z.1‖ * ‖f z.2‖)
          (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        refine ⟨fun z => hf.mul_left ‖A z * χ z‖, ?_⟩
        simpa only [tsum_mul_left] using hA'.mul_right (∑' x : Y, ‖f x‖)
      exact (hN.congr (fun z => (norm_mul (A z.1 * χ z.1) (f z.2)).symm)).of_norm
    have hr : Summable row := (hSum.comp_injective E.injective).congr (fun z => (hRow z).symm)
    calc
      _ = ∑' x : Y, ∑' z : Pt, row (z,x) := by simp only [routeBSmear₁, row, b, tsum_mul_right]
      _ = ∑' u, row u := hr.prod_symm.tsum_prod.symm.trans
        ((Equiv.prodComm Y Pt).tsum_eq row)
      _ = ∑' u, h u := (tsum_congr hRow).trans (E.tsum_eq h)
      _ = _ := by rw [hSum.tsum_prod]; simp only [h, f, b, tsum_mul_left, tsum_mul_right]
  simp only [sourceBilinearSymbol, bilinear, hAnchor, add_zero]
  change (∑ m : Fin 2 → JetMultiIndex,
    (∑' x : Y, routeBSmear₁ A c U 2 (fun l => (a l,m l)) x * jetSymbolPhase a q x) *
      jetWordMultiplier a m q) =
    (∑' z, A z * χ z) * ∑ m : Fin 2 → JetMultiIndex,
      (∑' x : Y, U [(0,c)] 2 (fun l => (a l,m l)) x * jetSymbolPhase a q x) *
        jetWordMultiplier a m q
  simp only [hTerm, mul_assoc, Finset.mul_sum]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
