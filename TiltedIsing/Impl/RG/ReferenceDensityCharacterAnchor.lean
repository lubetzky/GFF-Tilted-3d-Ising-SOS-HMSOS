-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityRestoreAnchor
public import TiltedIsing.Impl.RG.ReferenceDensityTorusFourierIntegration
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-! # Restoring the common anchor in a product of Fourier source tests -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Full-cell integration of a translation invariant kernel, with an
independent Fourier character at each surviving source. Averaging the
anchor gives the total-transfer indicator and a single torus area. -/
theorem referenceDensityFullPairing_eq_pinnedCharacterPairing
    {n m : ℕ} (L : ℝ) [Fact (0 < L)]
    (a : Fin n) (site : Fin m → Fin n) (p : Fin m → ℤ × ℤ)
    (K : (Fin n → ReferenceUVSquareTorus L) → ℂ) (hK : Continuous K)
    (htrans : ∀ z (t : ReferenceUVSquareTorus L), K (fun i => z i + t) = K z) :
    let G := ReferenceUVSquareTorus L
    let μ : Measure G := volume
    let T := fun z : Fin n → G => ∏ j : Fin m, referenceDensityTorusCharacter L (p j) (z (site j))
    (∫ z, T z * K z ∂Measure.pi (fun _ : Fin n => μ)) =
      (if ∑ j, p j = 0 then (L : ℂ)^2 else 0) *
        ∫ z, T z * K z ∂referenceUV_pinnedHaar μ a := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    intro G μ T
    let ν := referenceUV_pinnedHaar μ a
    have : SecondCountableTopology (AddCircle L) :=
      TopologicalSpace.Quotient.secondCountableTopology
        (QuotientAddGroup.isOpenMap_coe (G := ℝ) (N := AddSubgroup.zmultiples L))
    have : μ.IsAddRightInvariant := by
      change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
      infer_instance
    have : OpensMeasurableSpace (G × (Fin (n+1) → G)) :=
      inferInstanceAs (OpensMeasurableSpace
        (ReferenceUVSquareTorus L × (Fin (n+1) → ReferenceUVSquareTorus L)))
    have : IsFiniteMeasure ν := by
      let μ' (i : Fin (n+1)) : Measure G := if i = a then Measure.dirac 0 else μ
      have (i : Fin (n+1)) : IsFiniteMeasure (μ' i) := by
        by_cases hi : i = a <;> simp [μ', hi] <;> infer_instance
      change IsFiniteMeasure (Measure.pi μ')
      infer_instance
    have hTc : Continuous T :=
      continuous_finsetProd _ fun j _ =>
        (referenceDensityTorusCharacter_continuous L (p j)).comp (continuous_apply _)
    have hi : Integrable (fun xy : G × (Fin (n+1) → G) =>
        T (fun i => xy.2 i + xy.1) * K xy.2) (μ.prod ν) := by
      have hc : Continuous (fun xy : G × (Fin (n+1) → G) =>
          T (fun i => xy.2 i + xy.1) * K xy.2) :=
        (hTc.comp (continuous_pi fun i => ((continuous_apply i).comp continuous_snd).add
          continuous_fst)).mul (hK.comp continuous_snd)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpin (z : Fin (n+1) → G) : K (referenceUV_reanchor a z) = K z := by
      have he : referenceUV_reanchor a z = (fun i => z i + -z a) :=
        funext fun i => sub_eq_add_neg (z i) (z a)
      exact (congrArg K he).trans (htrans z (-z a))
    have hprod (y : G) :
        (∏ j : Fin m, referenceDensityTorusCharacter L (p j) y) =
        referenceDensityTorusCharacter L (∑ j, p j) y := by
      let s := (Finset.univ : Finset (Fin m))
      change (∏ j ∈ s, _) = referenceDensityTorusCharacter L (∑ j ∈ s, p j) y
      induction s using Finset.induction_on with
      | empty => simp [referenceDensityTorusCharacter]
      | insert j s hs ih =>
        rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, referenceDensityTorusCharacter_mul]
    have ht (z : Fin (n+1) → G) (y : G) :
        T (fun i => z i + y) = T z * referenceDensityTorusCharacter L (∑ j, p j) y := by
      unfold T
      calc
        _ = ∏ j : Fin m, referenceDensityTorusCharacter L (p j) (z (site j)) *
            referenceDensityTorusCharacter L (p j) y :=
          Finset.prod_congr rfl fun j _ => referenceDensityTorusCharacter_add L (p j) _ _
        _ = _ := by rw [Finset.prod_mul_distrib, hprod]
    calc
      _ = ∫ z, T z * K (referenceUV_reanchor a z) ∂Measure.pi (fun _ : Fin (n+1) => μ) := by
        simp_rw [hpin]
      _ = ∫ z, (∫ t, T (fun i => z i + t) ∂μ) * K z ∂ν :=
        referenceDensity_integral_eq_restoredAnchor μ a K T hi
      _ = _ := by
        simp_rw [ht, integral_const_mul]
        change (∫ z, (T z * (∫ t, referenceDensityTorusCharacter L (∑ j, p j) t)) * K z ∂ν) = _
        rw [referenceDensityTorusCharacter_integral]
        let c : ℂ := if ∑ j, p j = 0 then (L : ℂ)^2 else 0
        change (∫ z, (T z * c) * K z ∂ν) = c * ∫ z, T z * K z ∂ν
        calc
          _ = ∫ z, c * (T z * K z) ∂ν :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
          _ = _ := integral_const_mul _ _

end TiltedIsing.Impl.RG
