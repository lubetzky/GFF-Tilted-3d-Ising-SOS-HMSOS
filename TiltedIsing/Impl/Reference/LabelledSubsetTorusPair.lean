-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledCountedSubsets
public import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
public import TiltedIsing.Impl.Reference.LabelledSubsetIntegral
import all TiltedIsing.Impl.Reference.LabelledSubsetIntegral
public import TiltedIsing.Impl.Reference.LabelledRetainedRead
import all TiltedIsing.Impl.Reference.LabelledRestoredHaar
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import Mathlib.Tactic

/-! # Restored Haar pairing for the labelled native cumulant -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem labelled_phiEmbedGen_occurrenceJet
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (y : ℝ × ℝ) :
    phiEmbedGen (phiGen (nativeOrdinaryOccurrenceJet c L T a β dirs y)) =
      nativeOrdinaryOccurrenceJet c L T a β dirs y := by
  classical
  simp only [nativeOrdinaryOccurrenceJet, map_sum, map_smul, SiteCluster.phiEmbedGen_phiGen_phiIdx]

private theorem nativeOrdinaryOccurrenceJet_norm_le (c L T : ℝ) (a : ℂ) (β : Bool × Bool)
    (dirs : List (ℝ × ℝ)) :
    ∃ K : ℝ, ∀ x, ‖nativeOrdinaryOccurrenceJet c L T a β dirs x‖ ≤ K := by
  let v (j : IRPair c L) : Gen (irDim c L) :=
    (if β.2 then -a⁻¹ else a⁻¹) • Pi.single (phiIdx (irEquiv c L j) (!β.2)) 1
  let m (j : IRPair c L) := (dirs.map (fun x =>
    referenceDensityTorusRawFourierPhase T j.1.val (if β.2 then x else -x))).prod
  let b (x : ℝ × ℝ) (j : IRPair c L) : ℂ :=
    if decide (j.2 = 1) = β.1 then
      ((T : ℂ)^2)⁻¹ * Complex.exp
        (referenceDensityTorusRawFourierPhase T j.1.val (if β.2 then x else -x)) * m j
    else 0
  have hnorm (x : ℝ × ℝ) (j : IRPair c L) : ‖b x j‖ ≤ (‖((T : ℂ)^2)⁻¹‖ * ‖m j‖) := by
    unfold b
    by_cases h : decide (j.2 = 1) = β.1
    · simp only [ite_eq_left h, norm_mul, Complex.norm_exp]
      have hphase (y : ℝ × ℝ) : (referenceDensityTorusRawFourierPhase T j.1.val y).re = 0 := by
        simp [referenceDensityTorusRawFourierPhase, Complex.mul_re]
      rw [hphase, Real.exp_zero, mul_one]
    · rw [ite_eq_right h, norm_zero]
      positivity
  refine ⟨∑ j, (‖((T : ℂ)^2)⁻¹‖ * ‖m j‖) * ‖v j‖, fun x => ?_⟩
  change ‖∑ j, b x j • v j‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hnorm x j) (norm_nonneg _)

/-- Each finite linear readout is a bounded measurable test at a
fixed degree and period. -/
theorem nativeOrdinaryLabelledRetainedRead_measurable_bounded
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    {n : ℕ} (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ)) :
    Measurable (nativeOrdinaryLabelledRetainedRead c L T a read β dirs) ∧
      ∃ B, ∀ y, ‖nativeOrdinaryLabelledRetainedRead c L T a read β dirs y‖ ≤ B := by
  let m := irDim c L
  let b := Pi.basisFun ℂ (Fin (4*m))
  let F : MultilinearMap ℂ (fun _ : Fin n => Gen m) ℂ :=
    read.compMultilinearMap (ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap
  let Z (y : Fin n → ℝ × ℝ) (i : Fin n) := nativeOrdinaryOccurrenceJet c L T a (β i) (dirs i) (y i)
  have hF (z : Fin n → Gen m) :
      F z = ∑ k : Fin n → Fin (4*m), (∏ i, z i (k i)) * F (fun i => b (k i)) := by
    conv_lhs => rw [← funext (fun i => b.sum_repr (z i))]
    simp only [F.map_sum, F.map_smul_univ, smul_eq_mul, b, Pi.basisFun_repr]
  have hcont : Continuous F := by
    refine (continuous_finsetSum _ fun k _ => ?_).congr (fun z => (hF z).symm)
    exact (continuous_finsetProd _ fun i _ =>
      (continuous_apply (k i)).comp (continuous_apply i)).mul continuous_const
  have hZ : Continuous Z := continuous_pi fun i =>
    (nativeOrdinaryOccurrenceJet_continuous c L T a (β i) (dirs i)).comp (continuous_apply i)
  choose B hB using (fun i : Fin n => nativeOrdinaryOccurrenceJet_norm_le c L T a (β i) (dirs i))
  let K := ∑ i : Fin n, max 0 (B i)
  have hK : ∀ y, Z y ∈ Metric.closedBall 0 K := by
    intro y
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => le_max_left _ _))).mpr ?_
    intro i
    exact (hB i (y i)).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_left 0 (B j)) (Finset.mem_univ i)))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → Gen m) K).exists_bound_of_continuousOn
    hcont.continuousOn
  exact ⟨(hcont.comp hZ).measurable, C, fun y => hC (Z y) (hK y)⟩

private theorem zeroDegree_read_phiWedge {m n : ℕ} (e : Fin n → GeneratorSpace m)
    (read : Alg m →ₗ[ℂ] ℂ) (hr : read 1 = 0) (hn : n = 0) :
    read (phiEmbed (ExteriorAlgebra.ιMulti ℂ n e)) = 0 := by
  subst n
  rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, hr]

/-- A balanced positive-degree subset of the actual native cumulant
has the finite relative-tested integral, with exactly one squared
period outside the normalized history sum. The readout must be
invariant under common translation on the retained probes. -/
theorem nativeOrdinaryLabelledTorusSubsetPair_eq_retainedRead_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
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
    let P (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then
        (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        (T : ℂ)^2 * nativeOrdinaryLabelledTorusSubsetPair D g j L root β dirs U K test := by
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
    let F (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) := test n γ d (y ∘ Sum.inl)
    let Hs := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let G (h : Hs) := nativeOrdinaryLabelledRestoredWordTest D g j L A e u
      h.1.val h.2.val pick χ ψ dirs (.inl anchor) F
    have hpoint (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
        read (phiEmbed (gaussianCovarianceJointCumulant C (P y))) = ∑ h : Hs, G h y := by
      have hh := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs K k.val
        k.property.1 k.property.2 hb y
      dsimp only at hh
      rw [show gaussianCovarianceJointCumulant C (P y) = _ from hh,
        map_smul, map_smul, smul_eq_mul, Finset.sum_mul]
      let out (l : Fin n) := pick (.inr (.inr l))
      let z : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
        Sum.elim (fun l => y (out l).1 (.inl (out l).2)) Fin.elim0
      have hread := nativeOrdinaryLabelledRetainedRead_eq_wrap_of_translate c L T a read γ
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
      simp only [G, nativeOrdinaryLabelledRestoredWordTest, χ, ψ]
      change _ * (_ * F (referenceUV_wrapReanchor T (.inl anchor) z)) = _
      ac_rfl
    have hF : Measurable F := (hMeas n γ d).1.comp
      (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin n ⊕ Fin 0))
    obtain ⟨B,hB⟩ := (hMeas n γ d).2
    have finiteRestored (i : Fin (r+1)) :
        IsFiniteMeasure (referenceUV_restoreCoefficient T (U i)).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
    have hInt (h : Hs) : μ.Integrable (G h) := by
      obtain ⟨hm,M,hM⟩ := labelledRestoredWordTest_measurable_bounded D g j L hL
        A e u h.1.val h.1.property h.2.val pick χ ψ dirs (.inl anchor) F hF B
        (fun y => hB (y ∘ Sum.inl))
      have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
      exact Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall hM)
    have heq : (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
        ∑ h : Hs, ∫ᵛ y, G h y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
      simp_rw [hpoint]
      exact VectorMeasure.integral_finsetSum _ (fun h _ => hInt h)
    rw [heq]
    unfold nativeOrdinaryLabelledTorusSubsetPair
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
        phiGen (nativeOrdinaryOccurrenceJet c L T a (β z.1 z.2.val) (dir z.1 z.2.val) (y z.1 (.inl z.2.val)))
      have hh := funext fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir K k.val k.property.1
        k.property.2 y i
      change (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k.val X i (y i)) = P y at hh
      rw [← hh]
      exact nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a C β k.val dir X y hb
    dsimp only [role,k] at hb
    simp only [hz₀, map_zero, VectorMeasure.integral_zero, nativeOrdinaryLabelledTorusSubsetPair,
      dite_eq_left hK, dite_eq_right hb, mul_zero]

/-- A restored native cumulant with a translation-invariant readout
that kills the scalar equals the sum of all normalized relative
tests, times one Haar area. -/
theorem nativeOrdinaryLabelledRestoredCumulant_pair_eq_torusSubsetSum_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (root : Fin (r+1))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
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
    let W (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (W y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        (T : ℂ)^2 * ∑ K, nativeOrdinaryLabelledTorusSubsetPair D g j L root β dirs U K test := by
  classical
  intro c T a E dir test hTest C W μ
  rw [nativeOrdinaryLabelled_restoredCumulant_integral_eq_retainedSubsets c L T a C β dir U read, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hK : 0 < ∑ i, (K i).card
  · exact nativeOrdinaryLabelledTorusSubsetPair_eq_retainedRead_of_translate D g j hL hf root
      β dirs U K hK read hTest
  · let k := Classical.choice (centeredProjected_placement_exists K)
    let role := referenceUV_torusPlacedRole β k.val
    let P (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ K i then
        (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))
    have hpoint (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
        read (phiEmbed (gaussianCovarianceJointCumulant C (P y))) = 0 := by
      by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      · have hn : firstTreeRoleCount role .external = ∑ i, (K i).card := by
          simpa only [Fintype.card_fin] using
            Fintype.card_congr (nativeCenteredExternalLabels β k.val k.property.1)
        have h := nativeOrdinaryLabelledRetainedSubset_eq_wickDensities D g j L hf β dirs K k.val
          k.property.1 k.property.2 hb y
        change gaussianCovarianceJointCumulant C (P y) = _ at h
        have hzero : firstTreeRoleCount (referenceUV_torusPlacedRole β k.val) .external = 0 :=
          hn.trans (Nat.eq_zero_of_not_pos hK)
        rw [h, map_smul, map_smul, zeroDegree_read_phiWedge _ read hr hzero, smul_zero]
      · let X (l : Fin (∑ i, (K i).card)) : GeneratorSpace (irDim c L) :=
          let z := referenceUV_placedSlotEquiv k.val k.property.1 l
          phiGen (nativeOrdinaryOccurrenceJet c L T a (β z.1 z.2.val) (dir z.1 z.2.val) (y z.1 (.inl z.2.val)))
        have hh := funext fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir K k.val k.property.1
          k.property.2 y i
        change (fun i => nativeOrdinaryPlacedJetWord c L T a β dir k.val X i (y i)) = P y at hh
        rw [← hh, nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced c L T a C β k.val dir X y hb,
          map_zero, map_zero]
    change (∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
    simp only [hpoint, VectorMeasure.integral_zero, nativeOrdinaryLabelledTorusSubsetPair,
      dite_eq_right hK, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
