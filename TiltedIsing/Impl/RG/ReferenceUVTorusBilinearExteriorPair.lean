-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearRestored
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearLogAssembly
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
import all TiltedIsing.Impl.RG.ReferenceUVTorusSelectedWedge
import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPhase
import Mathlib.Tactic

/-! # Exterior pairings of restored mixed coefficient measures -/

public section

open MeasureTheory Filter
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem bilinearSelectedMarkedDensity_withProbes
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    let B := referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j
    B.markedDensity L hL M h n S H x = A.markedDensity L hL M h n S H x *
      (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) := by
  intro A B
  have hA : (monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes x)) = 1 :=
    coord_castBlackWedge (Finset.mem_filter.mp s.property).2.2
  simp only [ReferenceUVSelectedCoefficient.markedDensity, referenceUV_markedDensity, map_smul,
    smul_eq_mul, hA, mul_one]
  rfl

/-- The potential-weighted marked density is integrable on the full Haar cell. -/
private theorem bilinearMarkedDensity_fullCell_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := (referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H
    let full := Measure.pi fun _ : Fin (2*r+q) =>
      volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    Integrable (fun x => P x * D x) full := by
  intro P D full
  have hP : Continuous P := by
    unfold P referenceUV_barePotentialDensity
    apply continuous_finsetProd
    intro k _
    apply hv.comp
    apply (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
    exact (continuous_apply _).sub (continuous_apply _)
  unfold full
  rw [← Measure.restrict_pi_pi]
  have hD : Continuous D :=
    referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H
  exact (hP.mul hD).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- The signed Haar restoration of one marked coefficient has the
exterior readout used by the complete spatial logarithm. -/
theorem referenceUV_bilinearRestoreLift_marked_pair_exterior
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : ReferenceUVBilinearChiralities q) (M : ℕ) (h : ℤ) (n : ℕ)
    (u : Finset (Fin (2*d))) (s : {s // s ∈ referenceUV_bareSelections r q u.card})
    (j : Fin u.card ⊕ Fin q) (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length)
    (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d) (φ : Fin q → ℝ × ℝ → ℂ) :
    let K := referenceUV_bareOutputSites s
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    let E := fun (x : ReferenceUVBarePositions r q) (i : ReferenceUVBareSlot r q) =>
      let z := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm i
      Q (referenceUV_bilinearChirality χ z, decide (z.2.val % 2 = 0)) (x (referenceUV_bareSite z))
    let B := referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j
    let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
    let D := fun x => P x * A.markedDensity L hL M h n S H x
    let m := (volume : Measure (ReferenceUVSquareTorus L)).prod (referenceUV_bareHaarOnLift L (K j))
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let T := referenceUV_exteriorCoefficientTest u (referenceUV_bilinearRetainedWord χ s) Q φ
    let ν := (m.withDensityᵥ (fun p =>
      referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ K) * D p.2)).map
        (fun p => referenceUV_restoreLift L p ∘ K)
    Measurable T → ∀ C : ℝ, (∀ y, ‖T y‖ ≤ C) →
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) =
      ∫ x, (P x * ∏ i, φ i (x (referenceUV_bareSource i))) *
        B.markedDensity L hL M h n S H x ∂full := by
  intro K A E B P D m full T ν hT C hC
  have hD : Integrable D full :=
    bilinearMarkedDensity_fullCell_integrable L hL v hv χ s j M h n S hS H
  have hK : Measurable (fun x : ReferenceUVBarePositions r q => x ∘ K) :=
    Measurable.of_eval fun i => measurable_pi_apply (K i)
  have hν : ν = (full.withDensityᵥ D).map (fun x => x ∘ K) :=
    referenceUV_bilinearRestoreLift_marked_pushforward L hL v hv χ s j M h n S hS H
  rw [hν, referenceUV_pair_projectedDensity full D hD _ hK T hT C hC]
  apply integral_congr_ae
  filter_upwards with x
  rw [show B.markedDensity L hL M h n S H x = A.markedDensity L hL M h n S H x *
    (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ B.retainedSlots (B.retainedProbes x)) from
      bilinearSelectedMarkedDensity_withProbes L hL v χ M h n u E s j S H x]
  have hw : ExteriorAlgebra.ιMulti ℂ B.retainedSlots (M := GeneratorSpace d) (B.retainedProbes x) =
      ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
        Q (referenceUV_bilinearRetainedWord χ s i) (x (K (.inl i)))) := by
    let hs := (Finset.mem_filter.mp s.property).2.2
    apply (Eq.trans _ (wedge_cast hs _))
    congr 1
  rw [hw]
  change ((∏ i, φ i (x (referenceUV_bareSource i))) * _) * (P x * _) = _
  simp only [Function.comp_apply]
  ring

/-- The ordered coefficient can be paired as one measure, retaining
the exact coupling and source factorials. -/
theorem referenceUV_torusRestoredOrderedBilinearCoefficient_pair
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ y, ‖T y‖ ≤ K) :
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredOrderedBilinearCoefficient (r := r) L hL v χ α M h n j]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
        ∑ s ∈ Finset.univ.filter
          (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bilinearRetainedWord χ s = α),
          let a := referenceUV_bilinearSelectedCoefficient L v χ s j
          ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
            a.occurrences.blackVertex a.occurrences.whiteVertex,
            ∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
              referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H] := by
  unfold referenceUV_torusRestoredOrderedBilinearCoefficient
  rw [VectorMeasure.integral_smul_vectorMeasure]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  have hi (s : {s // s ∈ referenceUV_bareSelections r q f})
      (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
        S.toList.length) :
      (referenceUV_bilinearRestoredMarkedMeasure L hL v χ M h n s j S H).Integrable T := by
    have := referenceUV_bilinearRestoredMarkedMeasure_finiteVariation L hL v hv χ M h n s j S hS H
    exact Integrable.of_bound hT.aestronglyMeasurable K (Eventually.of_forall hK)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun s _ =>
    VectorMeasure.Integrable.finsetSum_vectorMeasure (fun S hS =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure (fun H _ => hi s S hS H)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun S hS =>
    VectorMeasure.Integrable.finsetSum_vectorMeasure (fun H _ => hi s S hS H))]
  exact Finset.sum_congr rfl fun S hS => VectorMeasure.integral_finsetSum_vectorMeasure
    (fun H _ => hi s S hS H)

/-- Pull a bounded measurable test through the mixed permutation average. -/
theorem referenceUV_symmetrizeBilinearCoefficient_pair_complex {f q : ℕ}
    (W : (ReferenceUVBilinearChiralities q) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ y, ‖T y‖ ≤ K) :
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_symmetrizeBilinearCoefficient W χ α j]) =
      ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          let e := p.sumCongr t
          (p.sign : ℂ) * ∫ᵛ y, T (y ∘ e) ∂[ContinuousLinearMap.mul ℝ ℂ;
            W (χ ∘ t.symm) (α ∘ p.symm) (e j)] := by
  classical
  let F (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
      (y : (Fin f ⊕ Fin q) → ℝ × ℝ) := y ∘ p.sumCongr t
  let V (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j)
  let A (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    (p.sign : ℂ) • (V p t).map (F p t)
  have hA (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : (A p t).Integrable T := by
    have : IsFiniteMeasure (V p t).variation := hW _ _ _
    have : IsFiniteMeasure (A p t).variation := by unfold A; infer_instance
    exact Integrable.of_bound hT.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  change (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
    ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ • ∑ p, ∑ t, A p t]) = _
  rw [show ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ =
    (((f.factorial : ℝ) * (q.factorial : ℝ))⁻¹ : ℝ) by
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast], referenceUV_pair_real_smul_vectorMeasure]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
  apply congrArg (fun z : ℂ => ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * z)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure
    (fun p _ => VectorMeasure.Integrable.finsetSum_vectorMeasure (fun t _ => hA p t))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun t _ => hA p t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : IsFiniteMeasure (V p t).variation := hW _ _ _
  have hF : Measurable (F p t) :=
    Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr t i)
  have hi : (V p t).Integrable (T ∘ F p t) :=
    Integrable.of_bound (hT.comp hF).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun y => hK (F p t y))
  change (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; (p.sign : ℂ) • (V p t).map (F p t)]) = _
  rw [show (p.sign : ℂ) = (((p.sign : ℤ) : ℝ) : ℂ) by norm_cast,
    referenceUV_pair_real_smul_vectorMeasure, VectorMeasure.integral_map hF hT.aestronglyMeasurable hi]

/-- Summing exterior pairings over words cancels the two fermion signs.
Only the average over the source relabelings remains. -/
theorem referenceUV_symmetrizeBilinearCoefficient_pair_exterior {f q d : ℕ}
    (W : (ReferenceUVBilinearChiralities q) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (hanchor : ∀ χ α i j, W χ α i = W χ α j)
    (χ : ReferenceUVBilinearChiralities q) (j : Fin f ⊕ Fin q)
    (u : Finset (Fin (2*d))) (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d)
    (φ : Fin q → ℝ × ℝ → ℂ)
    (hT : ∀ α : Fin f → Bool × Bool, Measurable (referenceUV_exteriorCoefficientTest u α Q φ))
    (hB : ∀ α : Fin f → Bool × Bool,
      ∃ K : ℝ, ∀ y, ‖referenceUV_exteriorCoefficientTest u α Q φ y‖ ≤ K) :
    (∑ α, ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q φ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_symmetrizeBilinearCoefficient W χ α j]) =
    (q.factorial : ℂ)⁻¹ * ∑ t : Equiv.Perm (Fin q), ∑ α,
      ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; W (χ ∘ t.symm) α ((Equiv.refl _).sumCongr t j)] := by
  classical
  have hpull (α : Fin f → Bool × Bool) :=
    referenceUV_symmetrizeBilinearCoefficient_pair_complex W hW χ α j
      (referenceUV_exteriorCoefficientTest u α Q φ) (hT α) (Classical.choose (hB α))
      (Classical.choose_spec (hB α))
  let A (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) (α : Fin f → Bool × Bool) :=
    ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y
      ∂[ContinuousLinearMap.mul ℝ ℂ; W (χ ∘ t.symm) α (p.sumCongr t j)]
  have hsign (p : Equiv.Perm (Fin f)) : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
  have hterm (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
      (α : Fin f → Bool × Bool) :
      (p.sign : ℂ) * (∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q φ
        (y ∘ p.sumCongr t) ∂[ContinuousLinearMap.mul ℝ ℂ;
          W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j)]) = A p t (α ∘ p.symm) := by
    simp_rw [referenceUV_exteriorCoefficientTest_permute]
    have hcast : (p.sign : ℂ) = (((p.sign : ℤ) : ℝ) : ℂ) := by norm_cast
    have hi := VectorMeasure.integral_fun_smul (W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j))
      (ContinuousLinearMap.mul ℝ ℂ) ((p.sign : ℤ) : ℝ)
      (referenceUV_exteriorCoefficientTest u (α ∘ p.symm) Q (φ ∘ t.symm))
    simp only [Complex.real_smul, ← hcast] at hi
    rw [hi, ← mul_assoc, hsign, one_mul]
  simp_rw [hpull, hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hperm (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      (∑ α, A p t (α ∘ p.symm)) = ∑ α, A p t α :=
    Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl (Bool × Bool))) _ _ (fun _ => rfl)
  simp_rw [show ∀ p : Equiv.Perm (Fin f), (∑ α, ∑ t : Equiv.Perm (Fin q),
    A p t (α ∘ p.symm)) = ∑ t : Equiv.Perm (Fin q), ∑ α, A p t α from fun p => by
      rw [Finset.sum_comm]; simp_rw [hperm]]
  have hpin (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) (α : Fin f → Bool × Bool) :
      A p t α = A 1 t α := by
    unfold A
    rw [hanchor (χ ∘ t.symm) α (p.sumCongr t j) ((1 : Equiv.Perm (Fin f)).sumCongr t j)]
  simp_rw [hpin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero f
  simp only [Equiv.Perm.one_def, A]
  field_simp

end TiltedIsing.Impl.RG
