-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstPlanarEnvelopes
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRealization
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarActiveSplit

/-! # Uniform rates of the intrinsic planar envelopes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal Topology
noncomputable section

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The exact planar thin and fat sums have the interface rates uniformly
-- over all finite connected planar patterns. The rates depend on the
-- perturbation, and the temperature threshold precedes the pattern.
theorem interfaceRgPlanarEnvelopeLiftFirst_rates {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) (_ : 2 ≤ L) (R : ℝ) (_ : 2 ≤ R) (P : RGPlanarPattern),
        interfaceRgPlanarEnvelopeLiftFirst U true β β L R P ≤
          ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgPlanarPatternSize P : ℝ))) ∧
        interfaceRgPlanarEnvelopeLiftFirst U false β β L R P ≤
          ENNReal.ofReal (Real.exp (η β * (rgPlanarPatternSize P : ℝ))) := by
  obtain ⟨η, hη, hb⟩ := auxiliaryLiftFirstEnlargedSplitEnvelope_rates U
  refine ⟨η, hη, ?_⟩
  filter_upwards [hb] with β hb
  intro L hL R hR P
  let T := hmsosRgPlanarEdges P
  by_cases h : ∃ φ : PlanarFootprintReference, (T : Set _) ⊆ φ.tiling
  · obtain ⟨φ, hφ⟩ := h
    have hconn := hmsosRgPlanarEdges_connected P
    obtain ⟨N, hN⟩ := auxiliaryLiftFirst_planarPatch_activeRealization φ T hφ hconn
    let n : ℕ+ := ⟨N + 1, by omega⟩
    obtain ⟨hn, M, Q, root, ψ, hQ, hcontained, ht, hT, hψ, hmatch, hinj, hspin, hsupport, hactive⟩ :=
      hN n (show N ≤ (n : ℕ) by dsimp [n]; omega)
    let S₀ := interfaceMatchingSectorOf n n n hn M
    let s := U.sectorEquiv.symm S₀
    let hS := U.sectorEquiv.apply_symm_apply S₀
    let W := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂)) hS.symm)
      (T.image (projectPeriodicTile n n n))
    obtain ⟨hW, hcard⟩ := auxiliaryLiftFirst_rebase_pattern_card hS _ hmatch
    have hactive' : AuxiliarySectorVerticalActive (U.sectorEquiv s) := hS.symm ▸ hactive
    let E := auxiliaryReferencePatternTileEquiv U s
    let A := E.symm ⟨W, hW⟩
    have hsize : A.val.card = rgPlanarPatternSize P := by
      have h := congrArg (fun q => q.val.card) (E.apply_symm_apply ⟨W, hW⟩)
      change (E A).val.card = W.card at h
      rw [auxiliaryReferencePatternTileEquiv_val, Finset.card_map, Finset.card_subtype,
        Finset.filter_true_of_mem A.property] at h
      have hsize : W.card = T.card := hcard.trans (Finset.card_image_of_injOn hinj)
      exact h.trans (hsize.trans (hmsosRgPlanarEdges_card P))
    have read (thin : Bool) :
        interfaceRgPlanarEnvelopeLiftFirst U thin β β L R P =
          auxiliaryLiftFirstEnlargedSplitEnvelope U s thin β β L hL R hR A.val := by
      rw [interfaceRgPlanarEnvelopeLiftFirst_eq_on_continuation U P ψ hψ]
      exact auxiliaryLiftFirst_planarSplitEnvelope_eq_activeTile U hn M Q root ψ T
        hQ hcontained ht hT hψ hmatch hinj hspin hsupport hactive thin β β L hL R hR
    rw [read true, read false, ← hsize]
    exact hb s hactive' L hL R hR A.val A.property
  · have hz (thin : Bool) : interfaceRgPlanarEnvelopeLiftFirst U thin β β L R P = 0 :=
      dite_eq_right h
    rw [hz true, hz false]
    exact ⟨bot_le, bot_le⟩

-- Statement (Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The real-valued planar fields use the two exact finite envelopes,
-- dominate the modulus of the signed coefficient and have the same rates.
theorem interfaceRgPlanarEnvelopeLiftFirst_real_bounds {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (L : ℕ) (_ : 2 ≤ L) (R : ℝ) (_ : 2 ≤ R) (P : RGPlanarPattern),
        let q₁ := (interfaceRgPlanarEnvelopeLiftFirst U true β β L R P).toReal
        let q₂ := (interfaceRgPlanarEnvelopeLiftFirst U false β β L R P).toReal
        0 ≤ q₁ ∧ 0 ≤ q₂ ∧ |interfaceRgPlanarCoefficientLiftFirst U β β L R P| ≤ q₁ + q₂ ∧
          q₁ ≤ Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgPlanarPatternSize P : ℝ)) ∧
          q₂ ≤ Real.exp (η β * (rgPlanarPatternSize P : ℝ)) := by
  obtain ⟨η, hη, hb⟩ := interfaceRgPlanarEnvelopeLiftFirst_rates U
  refine ⟨η, hη, ?_⟩
  filter_upwards [hb] with β hb
  intro L hL R hR P q₁ q₂
  let q (thin : Bool) := interfaceRgPlanarEnvelopeLiftFirst U thin β β L R P
  obtain ⟨h₁, h₂⟩ := hb L hL R hR P
  have hf₁ : q true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁
  have hf₂ : q false ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
  refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩)
      (interfaceRgPlanarCoefficientLiftFirst_le_envelopes U P β β L R)
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_add hf₁ hf₂] using h
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂

end
end TiltedIsing.Impl.RG
