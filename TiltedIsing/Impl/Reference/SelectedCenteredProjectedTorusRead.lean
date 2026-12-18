-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusIdentity
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedBudget
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries

/-! # Finite restored Haar pairing for retained native subsets -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem zeroDegree_read_phiWedge {m n : ℕ} (e : Fin n → GeneratorSpace m)
    (read : Alg m →ₗ[ℂ] ℂ) (hr : read 1 = 0) (hn : n = 0) :
    read (phiEmbed (ExteriorAlgebra.ιMulti ℂ n e)) = 0 := by
  subst n
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, hr]

/-- A balanced positive-degree subset of the actual native cumulant
has the finite relative-tested integral, with exactly one squared
period outside the normalized history sum. The readout must be
invariant under common translation on the retained probes. -/
theorem nativeCenteredTorusSubsetPair_eq_retainedRead_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (K : ∀ i, Finset (Fin (f i))) (hK : 0 < ∑ i, (K i).card)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let test := nativeCenteredRetainedRead c L T a read
    (∀ n γ (y : Fin n → ℝ × ℝ) z, test n γ (fun i => y i+z) = test n γ y) →
    (∀ n γ, Measurable (test n γ) ∧ ∃ B, ∀ y, ‖test n γ y‖ ≤ B) →
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let P (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then
        (0, phiGen (packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))))
        else (nativeCenteredFastProbe c L T a (β i l) (y i (.inl l)), 0))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        (T : ℂ)^2 * nativeCenteredProjectedTorusSubsetPair D g j L root β U K test := by
  classical
  intro c T a test hTest hMeas C P μ
  let k := Classical.choice (centeredProjected_placement_exists K)
  let role := referenceUV_torusPlacedRole β k.val
  have hT := (Fact.out : 0 < packet7InitialRadius D / 2 * L)
  have hTne : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    let pick := centeredProjectedWickSlot β k.val hb
    let χ (l : Fin q) : ℤˣ := if (β (pick (.inl l)).1 (pick (.inl l)).2).1 then 1 else -1
    let ψ (l : Fin q) : ℤˣ := if (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1 then 1 else -1
    let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
    have hn : n = ∑ i, (K i).card := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
    let anchor : Fin n := ⟨0, hn.symm ▸ hK⟩
    let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
    let F (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) := test n γ (y ∘ Sum.inl)
    let Hs := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let G (h : Hs) := nativeCenteredProjectedRestoredWordTest D g j L A e u
      h.1.val h.2.val pick χ ψ (.inl anchor) F
    have hColor (b : Bool) : decide ((if b then (1 : ℤˣ) else -1) = 1) = b := by
      cases b <;> decide
    have hpoint (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
        read (phiEmbed (gaussianCovarianceJointCumulant C (P y))) = ∑ h : Hs, G h y := by
      have hh := nativeCenteredRetainedSubset_eq_wickDensities D g j L hf β K k.val
        k.property.1 k.property.2 hb y
      dsimp only at hh
      rw [show gaussianCovarianceJointCumulant C (P y) = _ from hh,
        map_smul, map_smul, smul_eq_mul, Finset.sum_mul]
      let out (l : Fin n) := pick (.inr (.inr l))
      let z : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
        Sum.elim (fun l => y (out l).1 (.inl (out l).2)) Fin.elim0
      have hread := nativeCenteredRetainedRead_eq_wrap_of_translate c L T a read γ
        (hTest n γ) z (.inl anchor)
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
      let W (l : Fin n) := packet7C3RetainedPositionProbe c L T a (γ l) (z (.inl l))
      have hW : (phiEmbedGen ∘ fun l => phiGen (W l)) = W :=
        funext fun l => nativeCentered_phiEmbedGen_retainedProbe c L T a (γ l) (z (.inl l))
      change _ * read (ExteriorAlgebra.ιMulti ℂ n (phiEmbedGen ∘ fun l => phiGen (W l))) = _
      rw [hW]
      change _ * test n γ (z ∘ Sum.inl) = G h y
      change test n γ (z ∘ Sum.inl) = _ at hread
      rw [hread]
      simp only [G, nativeCenteredProjectedRestoredWordTest, χ, ψ, hColor]
      change _ * (_ * F (referenceUV_wrapReanchor T (.inl anchor) z)) = _
      ac_rfl
    have hF : Measurable F := (hMeas n γ).1.comp
      (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin n ⊕ Fin 0))
    obtain ⟨B,hB⟩ := (hMeas n γ).2
    have finiteRestored (i : Fin (r+1)) :
        IsFiniteMeasure (referenceUV_restoreCoefficient T (U i)).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
    have hInt (h : Hs) : μ.Integrable (G h) := by
      obtain ⟨hm,M,hM⟩ := projectedRestoredWordTest_measurable_bounded D g j L hL hz
        A e u h.1.val h.1.property h.2.val pick χ ψ (.inl anchor) F hF B
        (fun y => hB (y ∘ Sum.inl))
      have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
      exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
    have heq : (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        ∑ h : Hs, ∫ᵛ y, G h y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
      simp_rw [hpoint]
      exact VectorMeasure.integral_finsetSum _ (fun h _ => hInt h)
    rw [heq]
    unfold nativeCenteredProjectedTorusSubsetPair
    dsimp only [role,k] at hb
    simp only [dite_eq_left hK, dite_eq_left hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    change _ = (T : ℂ)^2 * (((T : ℂ)^2)⁻¹ * (∫ᵛ y, G h y
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]))
    rw [← mul_assoc, mul_inv_cancel₀ hTne, one_mul]
  · have hz₀ (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
        gaussianCovarianceJointCumulant C (P y) = 0 := by
      let X (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
        let z := referenceUV_placedSlotEquiv k.val k.property.1 l
        phiGen (packet7C3RetainedPositionProbe c L T a (β z.1 z.2.val) (y z.1 (.inl z.2.val)))
      have hh := funext fun i => retainedPlaced_word_eq_subset c L T a β K k.val k.property.1
        k.property.2 y i
      change (fun i => nativeCenteredPlacedWord c L T a β k.val X i (y i)) = P y at hh
      rw [← hh]
      exact nativeCenteredPlacedCumulant_eq_zero_of_unbalanced c L T a C β k.val X y hb
    dsimp only [role,k] at hb
    simp only [hz₀, map_zero, VectorMeasure.integral_zero, nativeCenteredProjectedTorusSubsetPair,
      dite_eq_left hK, dite_eq_right hb, mul_zero]

/-- A restored native cumulant with a translation-invariant readout
that kills the scalar equals the sum of all normalized relative
tests, times one Haar area. -/
theorem nativeCenteredRestoredCumulant_pair_eq_torusSubsetSum_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) (hr : read 1 = 0) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let test := nativeCenteredRetainedRead c L T a read
    (∀ n γ (y : Fin n → ℝ × ℝ) z, test n γ (fun i => y i+z) = test n γ y) →
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let W (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (W y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        (T : ℂ)^2 * ∑ K, nativeCenteredProjectedTorusSubsetPair D g j L root β U K test := by
  classical
  intro c T a test hTest C W μ
  rw [nativeCentered_restoredCumulant_integral_eq_retainedSubsets c L T a C β U read, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hK : 0 < ∑ i, (K i).card
  · exact nativeCenteredTorusSubsetPair_eq_retainedRead_of_translate D g j hL hz hf root
      β U K hK read hTest (nativeCenteredRetainedRead_measurable_bounded c L T a read)
  · let k := Classical.choice (centeredProjected_placement_exists K)
    let role := referenceUV_torusPlacedRole β k.val
    let P (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then
        (0, phiGen (packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))))
        else (nativeCenteredFastProbe c L T a (β i l) (y i (.inl l)), 0))
    have hpoint (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
        read (phiEmbed (gaussianCovarianceJointCumulant C (P y))) = 0 := by
      by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      · have hn : firstTreeRoleCount role .external = ∑ i, (K i).card := by
          simpa only [Fintype.card_fin] using
            Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
        have h := nativeCenteredRetainedSubset_eq_wickDensities D g j L hf β K k.val
          k.property.1 k.property.2 hb y
        change gaussianCovarianceJointCumulant C (P y) = _ at h
        have hzero : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external = 0 :=
          hn.trans (Nat.eq_zero_of_not_pos hK)
        rw [h, map_smul, map_smul, zeroDegree_read_phiWedge _ read hr hzero, smul_zero]
      · let X (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
          let z := referenceUV_placedSlotEquiv k.val k.property.1 l
          phiGen (packet7C3RetainedPositionProbe c L T a (β z.1 z.2.val) (y z.1 (.inl z.2.val)))
        have hh := funext fun i => retainedPlaced_word_eq_subset c L T a β K k.val k.property.1
          k.property.2 y i
        change (fun i => nativeCenteredPlacedWord c L T a β k.val X i (y i)) = P y at hh
        rw [← hh, nativeCenteredPlacedCumulant_eq_zero_of_unbalanced c L T a C β k.val X y hb,
          map_zero, map_zero]
    change (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
    simp only [hpoint, VectorMeasure.integral_zero, nativeCenteredProjectedTorusSubsetPair,
      dite_eq_right hK, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
