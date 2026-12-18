-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityOrdinarySlot
public import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickTests
import all TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickTests

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The Wick test in the ordinary slot depends only on its adapted action,
with the connected matching, color mask and outside sites fixed. -/
theorem jetWickRegionDatumSlice_fullPairing_eq_of_ordinaryAction
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (hAct : (sourceRGActionSetoid D j).r K L) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    {s : ℕ} {R : ℝ} {f : Fin 2 → ℂ → ℂ}
    (hS : IsCompact (jetAdaptedLowRegion D j)) (hSR : ∀ q ∈ jetAdaptedLowRegion D j, ‖q‖ ≤ R)
    (B : JetShellRegionSlices R (jetAdaptedLowRegion D j) f)
    (d : JetKernelOneStepColorDatum s) (i : Fin s) (φ : JetLowFamily R d.external)
    (root : Fin s) (hroot : root ≠ i)
    (hSupport : ∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j)
    (π : Equiv.Perm (Fin d.external)) (σ : Equiv.Perm (Fin d.pairs))
    (hconn : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤)
    (u : JetWickOutsideSites d.family i σ) :
    let ψ := jetWickRegionDatumSlice hS hSR B d i φ π σ u
    (∑ α, ∑' x, K.value (d.degree i + 2) α x * ∏ l, ψ.jetValue l (α l) (x l)) =
      ∑ α, ∑' x, L.value (d.degree i + 2) α x * ∏ l, ψ.jetValue l (α l) (x l) := by
  intro ψ
  let a : GaussianOccurrenceFamily (Fin s) (d.pairs + d.pairs + d.external) := d.family
  let v := jetWickOutsideConfiguration a i u.1
  let z (k : Fin d.pairs) := jetWickSite a i σ k (u.2 k)
  let row (t : Fin (a.words i).length) :=
    jetWickRouteMarkedLeg a i π σ v z ((a.words i).get t)
  have hslot (t : Fin (d.pairs + d.pairs + d.external)) (ht : a.owner t = i) :
      ∃ l : Fin (a.words i).length, (a.words i).get l = t := by
    subst i
    exact a.exists_word_slot t
  obtain ⟨t, ht⟩ : ∃ t, ∃ black b, row t = JetWickMarkedLeg.crossing black b := by
    obtain ⟨k, hk | hk⟩ := jetWick_exists_crossing_of_connected a σ i root hroot hconn
    · obtain ⟨t, ht⟩ := hslot (jetWickMatchedBlack σ k) hk.1
      refine ⟨t, true, v (jetWickMatchedWhite k), ?_⟩
      simp only [row, ht, jetWickMatchedBlack, jetWickRouteMarkedLeg, Fin.addCases_left,
        Equiv.symm_apply_apply, ite_eq_right hk.2]
    · obtain ⟨t, ht⟩ := hslot (jetWickMatchedWhite k) hk.1
      refine ⟨t, false, v (jetWickMatchedBlack σ k), ?_⟩
      simp only [row, ht, jetWickMatchedWhite, jetWickRouteMarkedLeg, Fin.addCases_left,
        Fin.addCases_right, ite_eq_right hk.2]
  let l := Fin.cast (d.length i) t
  have hl : Fin.cast (d.length i).symm l = t := by simp [l]
  have hψ (b : JetLeg) : Summable (fun x => ‖ψ.jetValue l b x‖) := by
    by_cases hColor : b.1.val % 2 = 0 ↔ d.color i l = true
    · obtain ⟨black, q, hq⟩ := ht
      simp only [ψ, JetLowFamily.jetValue, jetWickRegionDatumSlice, ite_eq_left hColor, hl]
      change Summable (fun x => ‖(((row t).lowOn hS hSR B φ b.1).jet b.2).value
        (jetShellSite x)‖)
      exact (row t).lowOn_summable hS hSR B φ (by rw [hq]; trivial) b
    · simp only [ψ, JetLowFamily.jetValue, jetWickRegionDatumSlice, ite_eq_right hColor,
        jetRegionZero_jet, norm_zero, summable_zero]
  have hψS (k : Fin (d.degree i + 2)) (b : Fin 4) :
      ∀ᵐ q ∂(ψ k b).spectralMeasure, q ∈ jetAdaptedLowRegion D j := by
    dsimp only [ψ, jetWickRegionDatumSlice]
    split_ifs
    · exact (row _).lowOn_support hS hSR B φ hSupport b
    · simp [JetLowFunction.zeroSpectral]
  exact sourceRGAction_fullLowPairing_of_summable_occurrence D j hAct hκ hρ hK hL ψ hψS l hψ

end TiltedIsing.Impl.RG
