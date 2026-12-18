-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeMixedSubsets
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import Mathlib.Tactic

/-! # Exact relative tests on the restored mixed cumulant -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Reanchoring an ordered word preserves a translation-invariant
readout when the wrap character is included. The same character
multiplies every surviving exterior coordinate. -/
private theorem mixedRead_eq_wrap_of_translate
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    {n m : ℕ} (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ))
    (hshift : ∀ (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ),
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs (fun i => y i+z) =
        nativeOrdinaryLabelledRetainedRead c L T a read β dirs y)
    (y : (Fin n ⊕ Fin m) → ℝ × ℝ) (anchor : Fin n ⊕ Fin m) :
    nativeOrdinaryLabelledRetainedRead c L T a read β dirs (y ∘ Sum.inl) =
      referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs
        (referenceUV_wrapReanchor T anchor y ∘ Sum.inl) := by
  classical
  let img := referenceUV_wrapImages T anchor y
  let u (i : Fin n) := y (.inl i) - y anchor
  let sign (i : Fin n) := referenceDensityTorusImageSign (img (.inl i))
  have hprod : referenceUV_liftSign img = ∏ i, sign i := by
    simp [referenceUV_liftSign, sign]
  have himage (i : Fin n) :
      referenceUV_wrapReanchor T anchor y (.inl i) =
        u i + referenceUV_imageDisplacement T (img (.inl i)) :=
    referenceUV_wrapReanchor_apply_eq_add_image T anchor y (.inl i)
  have htranslate : nativeOrdinaryLabelledRetainedRead c L T a read β dirs u =
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs (y ∘ Sum.inl) :=
    by simpa only [u, sub_eq_add_neg, Function.comp_apply] using hshift (y ∘ Sum.inl) (-y anchor)
  have hwrap : nativeOrdinaryLabelledRetainedRead c L T a read β dirs
      (referenceUV_wrapReanchor T anchor y ∘ Sum.inl) =
      (∏ i, sign i) * nativeOrdinaryLabelledRetainedRead c L T a read β dirs u := by
    unfold nativeOrdinaryLabelledRetainedRead
    simp only [Function.comp_apply, himage, nativeOrdinaryOccurrenceJet_add_image c L T
      (Fact.out : 0 < T)]
    change read (ExteriorAlgebra.ιMulti ℂ n (fun l => sign l •
      nativeOrdinaryOccurrenceJet c L T a (β l) (dirs l) (u l))) = _
    rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
  rw [hprod, hwrap, ← mul_assoc, ← pow_two, ← Finset.prod_pow]
  rw [Finset.prod_eq_one (fun i _ => referenceUV_imageSign_sq _), one_mul, htranslate]

/-- The restored connected word paired against an outgoing test is a
sum over retained subsets. An individual retained subset is integrated
once, in its original slot order and with its original signed input
measure (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem mixedCumulantIntegral_eq_retainedSubsets
    {b : ℕ} {f src : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let V (y : Y) (i : Fin b) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dirs i l) (y i (.inl l))
    let X (y : Y) (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V y i)
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    let P (K : ∀ i, Finset (Fin (f i))) (y : Y) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then (0, phiGen (V y i l))
        else (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l)), 0))
    (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ K : (∀ i, Finset (Fin (f i))), ∫ᵛ y, read (phiEmbed
        (gaussianCovarianceJointCumulant C (P K y))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro Y V X μ P
  let m := irDim c L
  let R : Algebra m →ₗ[ℂ] ℂ := read.comp (phiEmbed (m := m)).toLinearMap
  let Lterm (K : ∀ i, Finset (Fin (f i))) (y : Y) := R (gaussianCovarianceJointCumulant C (P K y))
  have hpoint (y : Y) : read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun i => splitAlg (substitute (X y i))))) = ∑ K, Lterm K y := by
    change R (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i)))) = _
    have he : gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i))) =
        ∑ K, gaussianCovarianceJointCumulant C (P K y) :=
      nativeOrdinaryLabelled_cumulant_eq_retainedSubsetSum c L T a C β dirs
        (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0)
    rw [he, map_sum]
  let externalAddGroup : IsTopologicalAddGroup (Algebra m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra m m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let externalSMul : ContinuousSMul ℂ (Algebra m) := algebraContinuousSMul _
  let jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra m m) := algebraContinuousSMul _
  have hterm (K : ∀ i, Finset (Fin (f i))) : Continuous (Lterm K) := by
    apply R.continuous_of_finiteDimensional.comp
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    let Z (l : Fin (f i)) (y : Y) : GeneratorSpace m × GeneratorSpace m :=
      if l ∈ K i then (0, phiGen (V y i l))
      else (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l)), 0)
    have hZ (l : Fin (f i)) : Continuous (Z l) := by
      have hpos : Continuous (fun y : Y => y i (.inl l)) :=
        (continuous_apply _).comp (continuous_apply _)
      have hV : Continuous (fun y : Y => V y i l) :=
        (nativeOrdinaryOccurrenceJet_continuous c L T a (β i l) (dirs i l)).comp hpos
      unfold Z
      split_ifs
      · exact continuous_const.prodMk (phiGen.continuous_of_finiteDimensional.comp hV)
      · refine Continuous.prodMk ?_ continuous_const
        unfold nativeOrdinaryFastJet
        split_ifs
        · exact continuous_finsetSum _ fun p _ =>
            ((continuous_apply (phiIdx p false)).comp hV).smul continuous_const
        · exact continuous_finsetSum _ fun p _ =>
            ((continuous_apply (phiIdx p true)).comp hV).smul continuous_const
    let E := Module.Basis.ExteriorAlgebra
      (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*m)))).reindex finSumFinEquiv)
    have he : Continuous (fun y : Y => E.equivFun (P K y i)) :=
      continuous_pi fun u => wedgeCoord_continuous (E.coord u) Z hZ
    simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using
      E.equivFun.symm.toLinearMap.continuous_of_finiteDimensional.comp he
  have hInt (K : ∀ i, Finset (Fin (f i))) : μ.Integrable (Lterm K) :=
    referenceUV_torusRestoreProduct_integrable T U _ (hterm K)
  simp only [hpoint]
  exact VectorMeasure.integral_finsetSum _ (fun K _ => hInt K)

/-- A balanced positive-degree subset of the actual native cumulant
has the finite relative-tested integral, with exactly one squared
period outside the normalized history sum. The readout must be
invariant under common translation on the retained probes. -/
private theorem mixedTorusSubsetPair_eq_retainedRead_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (K : ∀ i, Finset (Fin (f i))) (hK : 0 < ∑ i, (K i).card)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let test (n : ℕ) (γ : Fin n → Bool × Bool) (d : Fin n → List (Fin 2)) :=
      nativeOrdinaryLabelledRetainedRead c L T a read γ (fun l => (d l).map E)
    (∀ n γ d (y : Fin n → ℝ × ℝ) z, test n γ d (fun i => y i+z) = test n γ d y) →
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let P (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then
        (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        (T : ℂ)^2 * nativeMixedLabelledTorusSubsetPair D g j L root β dirs keepSource U K (fun n γ d y => test n γ d (y ∘ Sum.inl)) := by
  classical
  intro c T a E dir test hTest C P μ
  have hMeas (n : ℕ) (γ : Fin n → Bool × Bool) (d : Fin n → List (Fin 2)) :
      Measurable (test n γ d) ∧ ∃ B, ∀ y, ‖test n γ d y‖ ≤ B :=
    nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read γ (fun l => (d l).map E)
  let k := Classical.choice (centeredProjected_placement_exists K)
  let role := referenceUV_torusPlacedRole β k.val
  have hT := (Fact.out : 0 < packet7InitialRadius D / 2 * L)
  have hTne : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum role hb)
    let pick := centeredProjectedWickSlot β k.val hb
    let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
    let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
    let γ (l : Fin n) := β (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
    let d (l : Fin n) := dirs (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2
    have hn : n = ∑ i, (K i).card := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
    let anchor : Fin n := ⟨0, hn.symm ▸ hK⟩
    let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
    let F (y : (Fin n ⊕ Fin m) → ℝ × ℝ) := test n γ d (y ∘ Sum.inl)
    let Hs := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let G (h : Hs) := nativeMixedLabelledRestoredWordTest D g j L A e u
      h.1.val h.2.val pick χ ψ dirs keepSource (.inl anchor) F
    have hpoint (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :
        read (phiEmbed (gaussianCovarianceJointCumulant C (P y))) = ∑ h : Hs, G h y := by
      have hh := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs K k.val
        k.property.1 k.property.2 hb (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0)
      dsimp only at hh
      rw [show gaussianCovarianceJointCumulant C (P y) = _ from hh,
        map_smul, map_smul, smul_eq_mul, Finset.sum_mul]
      let out (l : Fin n) := pick (.inr (.inr l))
      let z : (Fin n ⊕ Fin m) → ℝ × ℝ :=
        Sum.elim (fun l => y (out l).1 (.inl (out l).2))
          (fun l => y (keepSource l).1 (.inr (keepSource l).2))
      have hread := mixedRead_eq_wrap_of_translate c L T a read γ
        (fun l => (d l).map E) (hTest n γ d) z (.inl anchor)
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
      let W (l : Fin n) := nativeOrdinaryOccurrenceJet c L T a (γ l) ((d l).map E) (z (.inl l))
      have hW : (phiEmbedGen ∘ fun l => phiGen (W l)) = W :=
        funext fun l => labelled_phiEmbedGen_occurrenceJet c L T a (γ l) ((d l).map E) (z (.inl l))
      change _ * read (ExteriorAlgebra.ιMulti ℂ n (phiEmbedGen ∘ fun l => phiGen (W l))) = _
      rw [hW]
      change _ * test n γ d (z ∘ Sum.inl) = G h y
      change test n γ d (z ∘ Sum.inl) = _ at hread
      rw [hread]
      simp only [G, nativeMixedLabelledRestoredWordTest, χ, ψ]
      change _ * (_ * F (referenceUV_wrapReanchor T (.inl anchor) z)) = _
      ac_rfl
    have hF : Measurable F := (hMeas n γ d).1.comp
      (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin n ⊕ Fin m))
    obtain ⟨B,hB⟩ := (hMeas n γ d).2
    have finiteRestored (i : Fin (r+1)) :
        IsFiniteMeasure (referenceUV_restoreCoefficient T (U i)).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
    have hInt (h : Hs) : μ.Integrable (G h) := by
      obtain ⟨hm,M,hM⟩ := mixedRestoredWordTest_measurable_bounded D g j L hL
        A e u h.1.val h.1.property h.2.val pick χ ψ dirs keepSource (.inl anchor) F hF B
        (fun y => hB (y ∘ Sum.inl))
      have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
      exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
    have heq : (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        ∑ h : Hs, ∫ᵛ y, G h y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
      simp_rw [hpoint]
      exact VectorMeasure.integral_finsetSum _ (fun h _ => hInt h)
    rw [heq]
    unfold nativeMixedLabelledTorusSubsetPair
    dsimp only [role,k] at hb
    simp only [dite_eq_left hK, dite_eq_left hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    change _ = (T : ℂ)^2 * (((T : ℂ)^2)⁻¹ * (∫ᵛ y, G h y
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]))
    rw [← mul_assoc, mul_inv_cancel₀ hTne, one_mul]
  · have hz₀ (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :
        gaussianCovarianceJointCumulant C (P y) = 0 := by
      let X (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
        let z := referenceUV_placedSlotEquiv k.val k.property.1 l
        phiGen (nativeOrdinaryOccurrenceJet c L T a (β z.1 z.2.val) (dir z.1 z.2.val) (y z.1 (.inl z.2.val)))
      have hh := funext fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir K k.val k.property.1
        k.property.2 (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0) i
      change (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k.val X i (Sum.elim (fun l => y i (.inl l)) Fin.elim0)) = P y at hh
      rw [← hh]
      exact nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a C β k.val dir X (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0) hb
    dsimp only [role,k] at hb
    simp only [hz₀, map_zero, VectorMeasure.integral_zero, nativeMixedLabelledTorusSubsetPair,
      dite_eq_left hK, dite_eq_right hb, mul_zero]

/-- A restored native cumulant with a translation-invariant readout
that kills the scalar equals the sum of all normalized relative
tests, times one Haar area. -/
theorem nativeMixedLabelledRestoredCumulant_pair_eq_torusSubsetSum_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ) (hr : read 1 = 0) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let test (n : ℕ) (γ : Fin n → Bool × Bool) (d : Fin n → List (Fin 2)) :=
      nativeOrdinaryLabelledRetainedRead c L T a read γ (fun l => (d l).map E)
    (∀ n γ d (y : Fin n → ℝ × ℝ) z, test n γ d (fun i => y i+z) = test n γ d y) →
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let W (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (W y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        (T : ℂ)^2 * ∑ K, nativeMixedLabelledTorusSubsetPair D g j L root β dirs keepSource U K (fun n γ d y => test n γ d (y ∘ Sum.inl)) := by
  classical
  intro c T a E dir test hTest C W μ
  rw [mixedCumulantIntegral_eq_retainedSubsets c L T a C β dir U read, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hK : 0 < ∑ i, (K i).card
  · exact mixedTorusSubsetPair_eq_retainedRead_of_translate D g j hL hf root
      β dirs keepSource U K hK read hTest
  · let k := Classical.choice (centeredProjected_placement_exists K)
    let role := referenceUV_torusPlacedRole β k.val
    let P (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then
        (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    have hpoint (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :
        read (phiEmbed (gaussianCovarianceJointCumulant C (P y))) = 0 := by
      by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      · have hn : firstTreeRoleCount role .external = ∑ i, (K i).card := by
          simpa only [Fintype.card_fin] using
            Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
        have h := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs K k.val
          k.property.1 k.property.2 hb (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0)
        change gaussianCovarianceJointCumulant C (P y) = _ at h
        have hzero : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external = 0 :=
          hn.trans (Nat.eq_zero_of_not_pos hK)
        rw [h, map_smul, map_smul, zeroDegree_read_phiWedge _ read hr hzero, smul_zero]
      · let X (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
          let z := referenceUV_placedSlotEquiv k.val k.property.1 l
          phiGen (nativeOrdinaryOccurrenceJet c L T a (β z.1 z.2.val) (dir z.1 z.2.val) (y z.1 (.inl z.2.val)))
        have hh := funext fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir K k.val k.property.1
          k.property.2 (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0) i
        change (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k.val X i (Sum.elim (fun l => y i (.inl l)) Fin.elim0)) = P y at hh
        rw [← hh, nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a C β k.val dir X (fun i => Sum.elim (fun l => y i (.inl l)) Fin.elim0) hb,
          map_zero, map_zero]
    change (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
    simp only [hpoint, VectorMeasure.integral_zero, nativeMixedLabelledTorusSubsetPair,
      dite_eq_right hK, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
