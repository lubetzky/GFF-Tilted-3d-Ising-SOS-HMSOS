-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBilinearTestFromSymbol
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import all TiltedIsing.Impl.RG.GeneralFamilyNativeCorrectionGram

/-! # Recovering the full bilinear test from its black–white symbols -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

/-- Multiplying by a profile and summing the source anchor retains the
exterior sign and charge support of the field coefficients. -/
theorem SourceRGRawExteriorField.routeBSmear₁ {U : SourceWord → Raw}
    (A : Pt → ℂ) (c : Fin 3) (hU : ∀ z : Pt, SourceRGRawExteriorField (U [(z,c)])) :
    SourceRGRawExteriorField (routeBSmear₁ A c U) := by
  constructor
  · intro n a x π
    change (∑' z, A z * U [(z,c)] n (a ∘ π) (x ∘ π)) =
      (π.sign : ℂ) * ∑' z, A z * U [(z,c)] n a x
    simp_rw [fun z => (hU z).1 n a x π, mul_left_comm (A _) (π.sign : ℂ), tsum_mul_left]
  · intro n a x h
    change (∑' z, A z * U [(z,c)] n a x) = 0
    simp only [fun z => (hU z).2 n a x h, mul_zero, tsum_zero]

/-- Balance removes same-colour bilinears, and the exterior sign recovers
white–black evaluations from the canonical black–white symbol. -/
theorem RouteBTestedEq.of_exterior_bilinearSymbol_eq
    {R : ℝ} {S : Set ℂ} {U V : Raw}
    (hU : SourceRGRawExteriorField U) (hV : SourceRGRawExteriorField V)
    (hMassU : ∀ a : Fin 2 → JetLeg, Summable (fun x => ‖U 2 a x‖))
    (hMassV : ∀ a : Fin 2 → JetLeg, Summable (fun x => ‖V 2 a x‖))
    (hEq : ∀ (i t : Fin 2) (q : Fin 2 → ℂ), (∀ l, q l ∈ S) →
      let b := ![jetBlackLabel i, jetWhiteLabel t]
      sourceBilinearSymbol b (fun m => U 2 (fun l => (b l,m l))) (fun l => ((q l).re,(q l).im)) =
        sourceBilinearSymbol b (fun m => V 2 (fun l => (b l,m l))) (fun l => ((q l).re,(q l).im))) :
    RouteBTestedEq R S 2 U V := by
  apply RouteBTestedEq.of_bilinearSymbol_eq hMassU hMassV
  let K (W : Raw) : SourceBilinearKernel := fun b m => W 2 (fun i => (b i,m i))
  let P (q : Fin 2 → ℂ) (i : Fin 2) := ((q i).re,(q i).im)
  have hBW (b : Fin 2 → Fin 4) (h0 : (b 0).val % 2 = 0) (h1 : (b 1).val % 2 ≠ 0)
      (q : Fin 2 → ℂ) (hq : ∀ i, q i ∈ S) :
      sourceBilinearSymbol b (K U b) (P q) = sourceBilinearSymbol b (K V b) (P q) := by
    have hb : b = ![jetBlackLabel (infraredLabelFlavor (b 0)), jetWhiteLabel (infraredLabelFlavor (b 1))] := by
      funext i
      fin_cases i
      · exact Weak51.fixedJet_blackLabel (b 0) h0
      · exact Weak51.fixedJet_whiteLabel (b 1) (by omega)
    rw [hb]
    exact hEq _ _ q hq
  have hZero (W : Raw) (hW : SourceRGRawExteriorField W) (b : Fin 2 → Fin 4)
      (h : ((b 0).val % 2 = 0) ↔ ((b 1).val % 2 = 0)) (q : Fin 2 → ℂ) :
      sourceBilinearSymbol b (K W b) (P q) = 0 := by
    have hz (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) : K W b m x = 0 := by
      apply hW.2
      simp only [Fin.sum_univ_two, jetKernelOneStepColorCharge]
      by_cases h0 : (b 0).val % 2 = 0
      · have h1 := h.mp h0
        simp [h0, h1]
      · have h1 : (b 1).val % 2 ≠ 0 := fun h1 => h0 (h.mpr h1)
        simp [h0, h1]
    simp only [sourceBilinearSymbol, hz, zero_mul, tsum_zero, Finset.sum_const_zero]
  intro b q hq
  change sourceBilinearSymbol b (K U b) (P q) = sourceBilinearSymbol b (K V b) (P q)
  by_cases h0 : (b 0).val % 2 = 0 <;> by_cases h1 : (b 1).val % 2 = 0
  · exact (hZero U hU b (iff_of_true h0 h1) q).trans (hZero V hV b (iff_of_true h0 h1) q).symm
  · exact hBW b h0 h1 q hq
  · let σ := Equiv.swap (0 : Fin 2) 1
    let b' := b ∘ σ
    let q' := q ∘ σ
    have h' := hBW b' (by simpa [b',σ] using h1) (by simpa [b',σ] using h0)
      q' (fun i => hq (σ i))
    have hb : b' ∘ σ = b := by funext i; simp [b',σ,Function.comp_apply]
    have hp : P q' ∘ σ = P q := by funext i; simp [P,q',σ,Function.comp_apply]
    have hPerm (W : Raw) (hW : SourceRGRawExteriorField W) :
        sourceBilinearSymbol b (K W b) (P q) =
          (σ.sign : ℂ) * sourceBilinearSymbol b' (K W b') (P q') := by
      have hAlt (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt)
          (π : Equiv.Perm (Fin 2)) :
          K W (a ∘ π) (m ∘ π) (x ∘ π) = (π.sign : ℂ) * K W a m x :=
        hW.1 2 (fun i => (a i,m i)) x π
      simpa only [hb,hp] using sourceBilinearSymbol_permute_of_alternating (K W) hAlt b' (P q') σ
    rw [hPerm U hU, hPerm V hV, h']
  · exact (hZero U hU b (iff_of_false h0 h1) q).trans (hZero V hV b (iff_of_false h0 h1) q).symm

end TiltedIsing.Impl.RG
