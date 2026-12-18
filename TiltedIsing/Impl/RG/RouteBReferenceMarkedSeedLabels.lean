-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedLabelSum
public import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence

/-! # The signed incoming label sum for the marked UV seed -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A conserving tested equality with the normalized native UV symbols gives
the marked leaf invariant on their actual position labels. The chirality
weights and incoming field divisor multiply the same measures used in the
marked seed evaluation. -/
theorem routeB_markedSeed_leafInvariant_of_weighted_symbol
    (D : AdaptedInfraredCutoffData) (g : ℂ) (J : JetKernel D.shell.p)
    (w : Bool → ℤˣ) (weight : Bool → ℂ)
    (hBare : ∀ b, (markedUVRead D (markedUVBare D (w b))).normAt 0 1
      (infraredScale D.shell 0) < ⊤)
    (hOrd : ∀ b, (∑' r : ℕ, (markedUVRead D (markedUVOrderMeasures D (w b)
      (g / (packet7C3Parameters D).discriminant) r)).normAt 0 1 (infraredScale D.shell 0)) < ⊤)
    (hMass : ∀ b (f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool),
      (∑' r : ℕ, (markedUVPositionSeed D g (w b) 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)).variation univ) ≠ ⊤)
    (hNeutral : J.ReferenceFlavorNeutral)
    (hSym : ∀ n (a : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ),
      (∀ i, momentumNorm (D.A (q i)) < 2 * infraredScale D.shell 0) →
      (∑ i, infraredPhysicalMomenta D.shell.p a q i) = 0 →
      Even (n+2) → (∑ i, referenceFlavorCharge (a i)) = 0 →
      J.symbol (n+1) a q = ∑ b, weight b *
        ((markedUVRaw D g (w b)).normalize (nativeDivisor D g 0)).symbol (n+1) a q) :
    let I := Bool × MarkedUVPositionIndex 1
    let deg (l : I) := (markedUVPositionLabels D (w l.1)).degree 1 l.2
    let col (l : I) := (markedUVPositionLabels D (w l.1)).colors 1 l.2
    let dirs (l : I) := (markedUVPositionLabels D (w l.1)).directions 1 l.2
    let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
      (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
    PlaneLeafSymbolInv D deg col dirs U 0 (fun d => (packet7C3SeedPhysicalFactor D d : ℂ)) J := by
  classical
  intro I deg col dirs U n a q hq hCons
  let ν (l : I) := (markedUVPositionSeed D g (w l.1) 1 l.2).map (fermionRestrict (deg l) 1)
  let ζ := nativeDivisor D g 0
  let c (d : ℕ) := (packet7C3SeedPhysicalFactor D d : ℂ)
  let S (l : I) := c (n+2) * planeLabelTerm D deg col dirs U (n+2) l a q
  let t (b : Bool) := weight b * ((markedUVRaw D g (w b)).normalize ζ).symbol (n+1) a q
  have hFinite (l : I) : IsFiniteMeasure (ν l).variation := by
    have hInput : IsFiniteMeasure (markedUVPositionSeed D g (w l.1) 1 l.2).variation := by
      obtain ⟨b, ℓ⟩ := l
      rcases ℓ with k | ⟨⟨f,hf⟩,r,β⟩
      · cases k
        rw [markedUVPositionSeed_contact, VectorMeasure.variation_dirac]
        exact Measure.smul_finite _ enorm_ne_top
      · rw [markedUVPositionSeed_inr_eq]
        exact (markedUVOrderMeasures_pinned D (w b) _ r f β).1
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hFibre (b : Bool) : HasSum (fun l => S (b,l)) (t b) := by
    have h := markedUVRaw_hasSum_planeLabels D g (w b) (hBare b) (hOrd b) (hMass b) n a q hq hCons
    unfold t
    rw [JetKernel.symbol_normalize, ← mul_assoc]
    refine (h.mul_left (weight b * ζ⁻¹^((n+2)/2))).congr_fun fun l => ?_
    have := hFinite (b,l)
    change c (n+2) * planeLabelTerm D deg col dirs
        (fun x => (weight x.1 * ζ⁻¹^(deg x/2)) • ν x) (n+2) (b,l) a q =
      (weight b * ζ⁻¹^((n+2)/2)) *
        (c (n+2) * planeLabelTerm D deg col dirs ν (n+2) (b,l) a q)
    rw [planeLabelTerm_smul_label]
    by_cases hd : deg (b,l) = n+2
    · rw [hd]
      ring
    · rw [planeLabelTerm_of_deg_ne D deg col dirs ν (n+2) (b,l) a q hd]
      simp
  have hSum : Summable S := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun b => summable_norm_iff.mpr (hFibre b).summable, Summable.of_finite⟩
  have hTotal := (hSum.hasSum.prod_fiberwise hFibre).unique (hasSum_fintype t)
  have hValue : J.symbol (n+1) a q = ∑ b, t b := by
    by_cases hc : (∑ i, referenceFlavorCharge (a i)) = 0
    · by_cases he : Even (n+2)
      · exact hSym n a q hq hCons he hc
      · have hz (K : JetKernel D.shell.p) : K.symbol (n+1) a q = 0 :=
          JetKernel.symbol_eq_zero_of_not_supported _ _ _ _ (fun h => he h.2.1)
        simp [t, hz]
    · have hz (b : Bool) : (markedUVRaw D g (w b)).symbol (n+1) a q = 0 :=
        (markedUVRaw_referenceFlavorNeutral D g (w b)).symbol_eq_zero a q hc
      simp [t, JetKernel.symbol_normalize, hz, hNeutral.symbol_eq_zero a q hc]
  rw [hValue, ← hTotal]
  exact hSum.hasSum

end TiltedIsing.Impl.Reference.Packet7R1
