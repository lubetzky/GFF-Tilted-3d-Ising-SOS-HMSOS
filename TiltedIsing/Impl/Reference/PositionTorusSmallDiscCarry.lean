-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SmallDiscCarry
public import TiltedIsing.Impl.Reference.PositionTorusCarryBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusStretchSteiner

/-! # Small-disc carry in the outgoing torus weight -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem torusSteinerWeight_half_le {I : Type*} [Fintype I] [Nonempty I]
    (S B κ : ℝ) [Fact (0 < S)] [Fact (0 < B)] (hB : B = 2 ^ (1 : ℕ) * S)
    (hκ : 0 ≤ κ) (y : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight S κ y ≤ referenceUV_torusSteinerWeight B κ ((2 : ℝ) ^ (1 : ℕ) • y) := by
  subst B
  classical
  let hS : 0 < S := Fact.out
  let e := referenceUV_torusStretch S hS 1
  let X := Finset.univ.image fun i => referenceUV_toSquareTorus S (y i)
  have hX : X.Nonempty := Finset.univ_nonempty.image _
  have hmap : Finset.univ.image
      (fun i => referenceUV_toSquareTorus ((2 : ℝ) ^ (1 : ℕ) * S) (((2 : ℝ) ^ (1 : ℕ) • y) i)) =
      X.map e.toEmbedding := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => (referenceUV_torusStretch_toSquareTorus S hS 1 (y i)).symm
  have hdist (a b : ReferenceUVSquareTorus ((2 : ℝ) ^ (1 : ℕ) * S)) :
      dist (e.symm a) (e.symm b) ≤ dist a b := by
    have h := referenceUV_torusStretch_dist S hS 1 (e.symm a) (e.symm b)
    change dist (e (e.symm a)) (e (e.symm b)) = (2 : ℝ) ^ (1 : ℕ) * _ at h
    simp only [e.apply_symm_apply, pow_one] at h
    linarith [dist_nonneg (x := e.symm a) (y := e.symm b)]
  have hround : (X.map e.toEmbedding).map e.symm.toEmbedding = X := by
    simp [Finset.map_map]
  have h := referenceUV_steinerWeight_map_le e.symm 1 le_rfl
    (by simpa using hdist) κ hκ (X.map e.toEmbedding) hX.map
  simp only [hround, one_pow, Real.sqrt_one, one_mul] at h
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  rw [hmap]
  exact ENNReal.ofReal_le_ofReal h

/-- An irrelevant torus carry costs at most 51/100 in the outgoing
engineering and spatial weights under the small-disc ratio guard. -/
theorem nativePositionTorusIrrelevantCarry_mass_le_of_smallDisc
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (hf : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (hIrr : ∀ i, 3 ≤ f i/2 + (ordinaryJetOrder (dirs i) + m))
    (T κ ρ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ)
    (hDiv : ‖ζ⁻¹ * d‖ ≤ 201/200)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    let trim (i : I) : NativePositionTrim (f i) m (dirs i) := .keep (hIrr i)
    nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ
        (fun i => d^(f i/2) • U i)) ≤
      (51/100 : ℝ≥0∞) * nativeJetFamilyMass f T κ ρ R R dirs U := by
  intro trim
  unfold nativeJetFamilyMass
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  let V := ((ζ⁻¹ * d) ^ (f i / 2)) • U i
  change (∑' _ : Unit, nativeJetMass T κ ρ (R/2) (R/2) (dirs i)
    ((ζ⁻¹ ^ (f i/2)) • (d^(f i/2) • U i))) ≤ _
  rw [tsum_fintype, Fintype.sum_unique, smul_smul, ← mul_pow]
  change nativeJetMass T κ ρ (R/2) (R/2) (dirs i) V ≤ _
  refine le_trans ?_ (nativeLabelled_pretrimCarry_le_of_smallDisc (hEven i) (dirs i) (hIrr i)
    T κ ρ R hρ hR _ hDiv (U i))
  unfold nativeJetMass
  apply mul_le_mul' le_rfl
  refine lintegral_mono fun x => ?_
  let : Nonempty (Fin (f i) ⊕ Fin m) := ⟨.inl ⟨0, hf i⟩⟩
  have h := torusSteinerWeight_half_le ((R/2)*T) (R*T) κ (by ring) hκ ((R/2) • x)
  rw [smul_smul, show (2 : ℝ) ^ (1 : ℕ) * (R/2) = R by ring] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
