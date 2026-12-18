-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredWordReadout
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegral
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Paired incoming words on the finite native exterior carrier -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Pair a Haar-restored ordered coefficient with the native position
probes on its original carrier. Every basis coordinate uses the same
ordered word, including degrees absent from the exterior carrier. -/
@[expose] noncomputable def nativeCenteredPairedWord
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : Alg (irDim c L) :=
  ∑ u, (∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
      (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l))))
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) • basis _ u

private theorem coord_wedge_eq_zero_of_card_ne
    {m f : ℕ} (v : Fin f → Fin m → ℂ) (u : Finset (Fin m)) (D : ℕ)
    (hm : 2*D = m) (h : u.card ≠ f) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin m))).coord u
      (ExteriorAlgebra.ιMulti ℂ f v) = 0 := by
  subst m
  exact coord_ιMulti_eq_zero_of_card_ne v h

/-- Tests at a different degree vanish. At the same degree the
coefficient is the native Ward restored test with no labeled sources. -/
theorem nativeCenteredPairedWord_coord
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim c L))) :
    (basis _).coord u (nativeCenteredPairedWord c L T a β U) =
      if h : f = u.card then
        ∫ᵛ y, packet7C3WardRetainedTest c L T a u (h ▸ β)
          (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_restoreCoefficient T
              (cast (congrArg (fun n => VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) h) U)]
      else 0 := by
  classical
  let F (z : Finset (Fin (4*irDim c L))) :=
    ∫ᵛ y, (basis _).coord z (ExteriorAlgebra.ιMulti ℂ f
      (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l))))
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]
  change (basis (irDim c L)).repr (∑ z, F z • basis (irDim c L) z) u = _
  rw [(basis (irDim c L)).repr_sum_self F]
  unfold F
  split_ifs with h
  · subst f
    simp only [eq_rec_constant, cast_eq, packet7C3WardRetainedTest, Fin.prod_univ_zero, one_mul]
  · have hz (y : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
        (basis (irDim c L)).coord u (ExteriorAlgebra.ιMulti ℂ f
          (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l)))) = 0 := by
      exact coord_wedge_eq_zero_of_card_ne _ u (2*irDim c L) (by omega) (Ne.symm h)
    simp only [hz, VectorMeasure.integral_zero]

private theorem nativeCentered_wordCoord_integrable
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim c L))) :
    (referenceUV_restoreCoefficient T U).Integrable (fun y =>
      (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
        (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l))))) := by
  haveI : IsFiniteMeasure (referenceUV_restoreCoefficient T U).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
  by_cases h : f = u.card
  · subst f
    obtain ⟨hm, B, hB⟩ :=
      packet7C3RetainedPositionProbe_test_measurable_bounded c L T a (q := 0) u β
    exact Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  · have hz (y : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
        (basis (irDim c L)).coord u (ExteriorAlgebra.ιMulti ℂ f
          (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l)))) = 0 :=
      coord_wedge_eq_zero_of_card_ne _ u (2*irDim c L) (by omega) (Ne.symm h)
    simp only [hz, VectorMeasure.Integrable]
    exact integrable_const 0

private noncomputable def centeredCumulantTest
    {m n : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (read : Alg m →ₗ[ℂ] ℂ) :
    MultilinearMap ℂ (fun _ : Fin n => Alg m) ℂ :=
  let S : Alg m →ₗ[ℂ] GaussianExternalAlgebra m m :=
    (splitAlg (m := m)).toLinearMap.comp substitute.toLinearMap
  let R : Algebra m →ₗ[ℂ] ℂ := read.comp (phiEmbed (m := m)).toLinearMap
  let G := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := m) C) (V := Fin n)
  R.compMultilinearMap (G.compLinearMap (fun _ => S))

private theorem centeredCumulantTest_apply {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (read : Alg m →ₗ[ℂ] ℂ) (Z : Fin n → Alg m) :
    centeredCumulantTest C read Z =
      read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (Z i))))) :=
  congrArg (read.comp (phiEmbed (m := m)).toLinearMap)
    (firstSourceCumulantMultilinear_gaussian C (fun i => splitAlg (substitute (Z i))))

/-- The independent restored coefficients can be paired before or
after taking their ordered shell cumulant. This is valid for the
centered pencil, with either the vacuum or the outgoing pair readout. -/
theorem nativeCenteredPairedWords_cumulant_eq_integral
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let X (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute (nativeCenteredPairedWord c L T a (β i) (U i)))))) =
      ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro X μ
  let m := irDim c L
  let v (i : Fin b) (y : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
    ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => packet7C3RetainedPositionProbe c L T a (β i l) (y (.inl l)))
  let ν (i : Fin b) := referenceUV_restoreCoefficient T (U i)
  haveI allFinite (i : Fin b) : IsFiniteMeasure (ν i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let F : MultilinearMap ℂ (fun _ : Fin b => Alg m) ℂ := centeredCumulantTest C read
  have hI (i : Fin b) (u : Finset (Fin (4*m))) :
      (ν i).Integrable (fun y => (basis m).coord u (v i y)) :=
    nativeCentered_wordCoord_integrable c L T a (β i) (U i) u
  have h := referenceUV_coefficientProduct_pair_multilinear ν (basis m) F v hI
  change (∫ᵛ y, F (X y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
    F (fun i => nativeCenteredPairedWord c L T a (β i) (U i)) at h
  simpa only [F, centeredCumulantTest_apply] using h.symm

private theorem hasSum_independent_orders {I : Type*} {n : ℕ}
    (c : Fin n → I → ℂ) (h : ∀ i, Summable (fun k => ‖c i k‖)) :
    HasSum (fun k : Fin n → I => ∏ i, c i (k i)) (∏ i, ∑' k, c i k) := by
  induction n with
  | zero =>
    let : Fintype (Fin 0 → I) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
    simp
  | succ n ih =>
    let f := c 0
    let g (k : Fin n → I) := ∏ i : Fin n, c i.succ (k i)
    have hg : HasSum g (∏ i : Fin n, ∑' k, c i.succ k) :=
      ih (fun i => c i.succ) (fun i => h i.succ)
    have hf : Summable (fun k => ‖f k‖) := h 0
    have hm := summable_mul_of_summable_norm (f := f) (g := g) hf hg.summable.norm
    have hfg := hf.of_norm.hasSum.mul hg hm
    let E := Fin.consEquiv (fun _ : Fin (n+1) => I)
    have he (p : I × (Fin n → I)) : f p.1 * g p.2 = ∏ i, c i (E p i) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hp : HasSum ((fun k : Fin (n+1) → I => ∏ i, c i (k i)) ∘ E)
        ((∑' k, f k) * ∏ i : Fin n, ∑' k, c i.succ k) :=
      hfg.congr_fun (fun p => (he p).symm)
    have H := E.hasSum_iff.mp hp
    rwa [show ((∑' k, f k) * (∏ i : Fin n, ∑' k, c i.succ k)) =
      ∏ i, ∑' k, c i k by rw [Fin.prod_univ_succ]] at H

private theorem hasSum_basis_multilinear
    {I E K : Type*} [Fintype K] [AddCommGroup E] [Module ℂ E] {n : ℕ}
    (b : Module.Basis K ℂ E) (F : MultilinearMap ℂ (fun _ : Fin n => E) ℂ)
    (Y : I → E) (J : E)
    (hs : ∀ u, Summable (fun i => ‖b.coord u (Y i)‖))
    (hJ : ∀ u, HasSum (fun i => b.coord u (Y i)) (b.coord u J)) :
    HasSum (fun p : Fin n → I => F (Y ∘ p)) (F (fun _ => J)) := by
  classical
  have hM (Z : Fin n → E) : F Z =
      ∑ u : Fin n → K, (∏ i, b.coord (u i) (Z i)) * F (fun i => b (u i)) := by
    conv_lhs => rw [← funext (fun i : Fin n => b.sum_repr (Z i))]
    simp only [F.map_sum, F.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  have hprod (u : Fin n → K) :
      HasSum (fun p : Fin n → I => ∏ i, b.coord (u i) (Y (p i))) (∏ i, b.coord (u i) J) := by
    have h := hasSum_independent_orders (fun i k => b.coord (u i) (Y k)) (fun i => hs (u i))
    have he : (∏ i, ∑' k, b.coord (u i) (Y k)) = ∏ i, b.coord (u i) J :=
      Finset.prod_congr rfl fun i _ => (hJ (u i)).tsum_eq
    exact he ▸ h
  rw [hM (fun _ => J)]
  have H := hasSum_sum (s := Finset.univ) fun u _ => (hprod u).mul_right (F (fun i => b (u i)))
  exact H.congr_fun fun p => hM (Y ∘ p)

/-- Absolute convergence on the finite native exterior coordinates
suffices to assemble the independent input orders in a connected
coefficient. This retains the original factorial even when the
incoming orders are indexed by an infinite family. -/
theorem nativeCenteredPairedWords_stepLogCoefficient_hasSum_of_coordinates
    {I : Type*} (f : I → ℕ) (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (C : Fin (irDim c L) → ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (J : Alg (irDim c L)) (n : ℕ) :
    let Y (i : I) := nativeCenteredPairedWord c L T a (β i) (U i)
    (∀ u, Summable (fun i => ‖(basis _).coord u (Y i)‖)) →
    (∀ u, HasSum (fun i => (basis _).coord u (Y i)) ((basis _).coord u J)) →
    let μ (k : Fin n → I) :=
      referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U (k i)))
    let X (k : Fin n → I) (y : ∀ i, (Fin (f (k i)) ⊕ Fin 0) → ℝ × ℝ) (i : Fin n) :=
      ExteriorAlgebra.ιMulti ℂ (f (k i)) (fun l =>
        packet7C3RetainedPositionProbe c L T a (β (k i) l) (y i (.inl l)))
    HasSum (fun k : Fin n → I => (n.factorial : ℂ)⁻¹ *
      ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (X k y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ k])
      (read (stepLogCoefficient C (substitute J) n)) := by
  classical
  intro Y hs hJ μ X
  let m := irDim c L
  let C' := Matrix.diagonal C
  let F : MultilinearMap ℂ (fun _ : Fin n => Alg m) ℂ := centeredCumulantTest C' read
  let b := basis m
  have hsum : HasSum (fun p : Fin n → I => F (Y ∘ p)) (F (fun _ => J)) :=
    hasSum_basis_multilinear b F Y J hs hJ
  simp only [stepLogCoefficient_eq_cumulant, map_smul, smul_eq_mul]
  have hJ' : F (fun _ => J) =
      read (phiEmbed (gaussianCovarianceJointCumulant C' (fun _ : Fin n => splitAlg (substitute J)))) :=
    centeredCumulantTest_apply C' read (fun _ : Fin n => J)
  change HasSum _ ((n.factorial : ℂ)⁻¹ *
    read (phiEmbed (gaussianCovarianceJointCumulant C' (fun _ : Fin n => splitAlg (substitute J)))))
  rw [← hJ']
  refine (hsum.mul_left ((n.factorial : ℂ)⁻¹)).congr_fun fun k => ?_
  have hk : F (Y ∘ k) = ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C'
      (fun i => splitAlg (substitute (X k y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ k] :=
    (centeredCumulantTest_apply C' read (Y ∘ k)).trans
      (nativeCenteredPairedWords_cumulant_eq_integral c L T a (fun i => β (k i))
        (fun i => U (k i)) C' read)
  exact congrArg ((n.factorial : ℂ)⁻¹ * ·) hk.symm

end TiltedIsing.Impl.Reference.Packet7R1
