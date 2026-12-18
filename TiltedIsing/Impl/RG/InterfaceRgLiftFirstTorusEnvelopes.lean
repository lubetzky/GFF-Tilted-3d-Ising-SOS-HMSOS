-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientAgreement
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryMarkedRates
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarActiveSplit
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientCoordinates
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFrozenThin

/-! # Exact marked envelopes on a containing torus matching -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal Topology
noncomputable section

@[expose] abbrev AuxiliaryLiftFirstSectorTile (D : InterfaceMatchingSector) := PeriodicTile D.n D.Θ₁ D.Θ₂

private theorem cast_tile_map {A B : InterfaceMatchingSector} (e : A = B)
    (P : Finset (AuxiliaryLiftFirstSectorTile A)) :
    P.map (Equiv.cast (congrArg AuxiliaryLiftFirstSectorTile e)).toEmbedding =
      cast (congrArg (fun D => Finset (AuxiliaryLiftFirstSectorTile D)) e) P := by
  subst B
  exact Finset.map_refl

@[expose] def auxiliaryLiftFirstReferenceTileAbsolute {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t : ℝ) (W : Finset (AuxiliaryLiftFirstSectorTile (U.sectorEquiv s))) : ℝ≥0∞ :=
  ∑' g : {g : {g : AuxiliaryReferenceMark U s →₀ ℕ //
      IsGroup (AuxiliaryReferenceMarkOverlap U s) g} //
      auxiliaryReferenceGasTiles U s g.val = W},
    ENNReal.ofReal |auxiliaryReferenceConfigWeight U s t g.val.val|

private theorem abs_tsum_le_absTerms {X : Type*} (w : X → ℝ) :
    ENNReal.ofReal |∑' x, w x| ≤ ∑' x, ENNReal.ofReal |w x| := by
  by_cases h : (∑' x, ENNReal.ofReal |w x|) = ⊤
  · rw [h]
    exact le_top
  have hs : Summable (fun x => |w x|) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h
  have hn : Summable (fun x => ‖w x‖) := by simpa only [Real.norm_eq_abs] using hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => abs_nonneg (w x)) hs]
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn)

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s" => U.sectorEquiv.symm S₀
local notation "S" => U.sectorEquiv s

/-- The exact absolute envelope of the actual one-group coefficient on
a matching. At the source scales frozen sectors contribute only to the
thin part, since the reference-only marks are high-cost. -/
def auxiliaryLiftFirstMatchingEnvelope (thin : Bool) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n a b))
    (hP : P ⊆ canonicalMatchingTiles M) : ℝ≥0∞ :=
  let h := U.sectorEquiv.apply_symm_apply S₀
  let Q := cast (congrArg (fun D : InterfaceMatchingSector => Finset (PeriodicTile D.n D.Θ₁ D.Θ₂))
    h.symm) P
  let hQ : Q ⊆ canonicalMatchingTiles (S).matching :=
    (auxiliaryLiftFirst_rebase_pattern_card h P hP).1
  if AuxiliarySectorVerticalActive S then
    auxiliaryLiftFirstEnlargedSplitEnvelope U s thin t β L hL R hR
      ((auxiliaryReferencePatternTileEquiv U s).symm ⟨Q, hQ⟩).val
  else if thin then auxiliaryLiftFirstReferenceTileAbsolute U s t Q else 0

/-- Exact numerical bounds for the two split marked envelopes on any
containing matching of any auxiliary sector. -/
theorem auxiliaryLiftFirstMatchingEnvelope_rates (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
        (M : HoneycombTorusMatching (diagonalLattice n a b))
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
        (P : Finset (PeriodicTile n a b)) (hP : P ⊆ canonicalMatchingTiles M),
        auxiliaryLiftFirstMatchingEnvelope U hn M true β β L hL R hR P hP ≤
          ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ))) ∧
        auxiliaryLiftFirstMatchingEnvelope U hn M false β β L hL R hR P hP ≤
          ENNReal.ofReal (Real.exp (η β * (P.card : ℝ))) := by
  obtain ⟨η, hη, ha⟩ := auxiliaryLiftFirstEnlargedSplitEnvelope_rates U
  refine ⟨η, hη, ?_⟩
  filter_upwards [ha, auxiliaryReference_tileAbsolute_thinRate U] with β ha hf
  intro n a b hn M L hL R hR P hP
  let h := U.sectorEquiv.apply_symm_apply (interfaceMatchingSectorOf n a b hn M)
  let Q := cast (congrArg (fun D => Finset (AuxiliaryLiftFirstSectorTile D)) h.symm) P
  obtain ⟨hQ, hc⟩ := auxiliaryLiftFirst_rebase_pattern_card h P hP
  let s₁ := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
  let E := auxiliaryReferencePatternTileEquiv U s₁
  let A := E.symm ⟨Q, hQ⟩
  have size : A.val.card = P.card := by
    have he := congrArg (fun x => x.val.card) (E.apply_symm_apply ⟨Q, hQ⟩)
    change (E A).val.card = Q.card at he
    rw [auxiliaryReferencePatternTileEquiv_val, Finset.card_map, Finset.card_subtype,
      Finset.filter_true_of_mem A.property] at he
    exact he.trans hc
  unfold auxiliaryLiftFirstMatchingEnvelope
  dsimp only
  by_cases act : AuxiliarySectorVerticalActive (U.sectorEquiv s₁)
  · rw [ite_eq_left act, ite_eq_left act, ← size]
    exact ha s₁ act L hL R hR A.val A.property
  · rw [ite_eq_right act, ite_eq_right act, if_pos rfl, if_neg (by decide)]
    refine ⟨?_, bot_le⟩
    have hb := hf s₁ Q hQ
    change auxiliaryLiftFirstReferenceTileAbsolute U s₁ β Q ≤ _ at hb
    have hc' : Q.card = P.card := hc
    rw [hc'] at hb
    exact hb

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- On a containing matching the two absolute envelopes dominate the
-- signed coefficient of the same exact enlarged tile pattern.
theorem auxiliaryLiftFirstMatchingEnvelope_dominates
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n a b)) (hP : P ⊆ canonicalMatchingTiles M) :
    ENNReal.ofReal |auxiliaryLiftFirstCoefficientOnTorus U hn M t β L hL R hR P| ≤
      auxiliaryLiftFirstMatchingEnvelope U hn M true t β L hL R hR P hP +
        auxiliaryLiftFirstMatchingEnvelope U hn M false t β L hL R hR P hP := by
  let h := U.sectorEquiv.apply_symm_apply S₀
  let Q := cast (congrArg (fun D => Finset (AuxiliaryLiftFirstSectorTile D)) h.symm) P
  have hQ := (auxiliaryLiftFirst_rebase_pattern_card h P hP).1
  let A := (auxiliaryReferencePatternTileEquiv U s).symm ⟨Q, hQ⟩
  unfold auxiliaryLiftFirstMatchingEnvelope auxiliaryLiftFirstCoefficientOnTorus
  dsimp only
  by_cases hactive : AuxiliarySectorVerticalActive S
  · rw [ite_eq_left hactive, ite_eq_left hactive, ite_eq_left hactive]
    have hc := auxiliaryLiftFirstEnlargedContactCoefficient_eq_tileSummandSum U s t β L hL R hR Q hQ
    have hcode := cast_tile_map h.symm P
    change ENNReal.ofReal |∑' B, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR
      (P.map (Equiv.cast (congrArg AuxiliaryLiftFirstSectorTile h.symm)).toEmbedding) B| ≤
        auxiliaryLiftFirstEnlargedSplitEnvelope U s true t β L hL R hR A.val +
          auxiliaryLiftFirstEnlargedSplitEnvelope U s false t β L hL R hR A.val
    rw [hcode, ← hc, auxiliaryLiftFirstEnlargedSplitEnvelope_add]
    exact abs_tsum_le_absTerms _
  · rw [ite_eq_right hactive, ite_eq_right hactive, ite_eq_right hactive]
    change ENNReal.ofReal |auxiliaryReferenceTileCoefficient U s t Q| ≤
      auxiliaryLiftFirstReferenceTileAbsolute U s t Q + 0
    rw [add_zero, auxiliaryReferenceTileCoefficient_eq_groupSum]
    exact abs_tsum_le_absTerms _

end
end TiltedIsing.Impl.RG
