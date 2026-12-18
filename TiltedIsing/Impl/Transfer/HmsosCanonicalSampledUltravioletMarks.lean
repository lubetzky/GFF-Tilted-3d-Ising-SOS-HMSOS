-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSpatial
public import TiltedIsing.Impl.RG.TorusFirstTreesSourceSaturation
import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Physical marked rows at the moving sampled ultraviolet seed -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- The original signed site atom in the physical pair order, with the
label distinguishing an interaction from a free-source edge. -/
@[expose] noncomputable def hmsosSampledUVAtom {T : RGTorusShape}
    {S : Finset (RGTorusEdgeOrbit T)} :
    TorusFirstTreesInput T S → Algebra (torusFirstStepSiteCount T)
  | .inl Q => rgBerezinExponentAtomValue (.inr Q)
  | .inr e => rgBerezinExponentAtomValue (.inl e.val)

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVInsertion_eq_sum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (S : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e ∉ S, A e = 0) :
    torusFirstStepRGInsertion F β ξ T hT w y A =
      ∑ p : TorusFirstTreesInput T S,
        (torusFirstTreesInputBaseScalar F β ξ hT w y p *
          torusFirstTreesInputSourceFactor A p) • hmsosSampledUVAtom p := by
  classical
  rw [torusFirstStepRGInsertion, rgBerezinExponent_eq_atom_sum, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have hfree (a : RGTorusEdgeOrbit T → ℂ) :
      rgBerezinFreeSource T w y a =
        ∑ e : RGTorusEdgeOrbit T,
          rgBerezinExponentAtomCoefficient F β ξ hT w y a (.inl e) •
            rgBerezinExponentAtomValue (.inl e) := rfl
  rw [hfree, add_sub_right_comm, ← Finset.sum_sub_distrib]
  conv_lhs => rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun Q _ => ?_) ?_
  · simp only [rgBerezinExponentAtomCoefficient, torusFirstTreesInputBaseScalar,
      torusFirstTreesInputSourceFactor, rgTorusLabelledCoefficient,
      rgTorusPatternSourceMultiplier, hmsosSampledUVAtom, Finset.prod_mul_distrib, mul_assoc]
  let f (e : RGTorusEdgeOrbit T) :=
    (rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)) •
      rgBerezinExponentAtomValue (.inl e)
  have hf (e : RGTorusEdgeOrbit T) :
      rgBerezinExponentAtomCoefficient F β ξ hT w y A (.inl e) •
          rgBerezinExponentAtomValue (.inl e) -
        rgBerezinExponentAtomCoefficient F β ξ hT w y (fun _ => 0) (.inl e) •
          rgBerezinExponentAtomValue (.inl e) = f e := by
    simp [f, rgBerezinExponentAtomCoefficient, mul_sub, sub_smul]
  simp_rw [hf]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he => by simp [f, hA e he])]
  rw [← Finset.sum_attach S]
  rfl

/-- A signed ultraviolet tuple on the original site generators and moving
fast covariance. This coefficient retains the labelled interaction and free
inputs, their physical edge signs, and the activity factorial. Source factors
are inserted separately (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVTupleCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) : ℂ :=
  let n := torusFirstStepSiteCount T
  let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  (monomialBasis n).coord U
    (((i.1 + 1).factorial : ℂ)⁻¹ •
      gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y P)
        (fun v => ExteriorAlgebra.map (idₙ.prod idₙ)
          (torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v) • hmsosSampledUVAtom (i.2 v))))

/-- Source product of a physical tuple, also at zero source. The free-source
factors are increments and vanish individually there. -/
@[expose] noncomputable def hmsosSampledUVTupleSource
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T S) (A : RGTorusEdgeOrbit T → ℂ) : ℂ :=
  ∏ v, torusFirstTreesInputSourceFactor A (p v)

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVOrder_coordinate_eq_tuples
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (S : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e ∉ S, A e = 0) (r : ℕ) (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    (monomialBasis _).coord U (hmsosSampledUVSiteOrder F β ξ T hT w y P A (r + 1)) =
      ∑ p : Fin (r + 1) → TorusFirstTreesInput T S,
        hmsosSampledUVTupleSource p A * hmsosSampledUVTupleCoefficient F β ξ T hT w y P ⟨r,p⟩ U := by
  classical
  let n := torusFirstStepSiteCount T
  let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  let M := ExteriorAlgebra.map (idₙ.prod idₙ)
  let C := hmsosSampledUVSiteCovariance T y P
  let X (p : TorusFirstTreesInput T S) :=
    M (torusFirstTreesInputBaseScalar F β ξ hT w y p • hmsosSampledUVAtom p)
  let a := torusFirstTreesInputSourceFactor (F := S) A
  have hX :
      M (torusFirstStepRGInsertion F β ξ T hT w y A) = ∑ p, a p • X p := by
    rw [sampledUVInsertion_eq_sum F β ξ T hT w y S A hA, map_sum]
    simp only [X, a, map_smul, smul_smul, mul_comm]
  unfold hmsosSampledUVSiteOrder
  dsimp only
  change (monomialBasis n).coord U
    (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C)
        (M (torusFirstStepRGInsertion F β ξ T hT w y A))) (r+1)) = _
  rw [hX, ← firstSourceGaussianTupleCumulant_log_coefficient, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [firstTreeCovarianceCumulant_smul_inputs]
  unfold hmsosSampledUVTupleCoefficient hmsosSampledUVTupleSource
  dsimp only
  simp only [map_smul, smul_eq_mul, smul_smul, X, a, M, mul_assoc, mul_left_comm]
  rfl

/-- Centering the ultraviolet logarithm at zero source removes the constant
source term of every individual signed tuple, including for the vacuum row.
Only the moving fast covariance is contracted, so no inverse of a retained
mode or of the twisted partition appears (eq. (5.40) [`eq:finite-source-shell-difference`]). -/
theorem hmsosCanonicalSampledUVIncrement_coordinate_eq_markedRows
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (S : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (hA : ∀ e ∉ S, A e = 0) (r : ℕ)
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    (monomialBasis _).coord U
        (hmsosSampledUVSiteOrder F β ξ T hT w y P A (r + 1) -
          hmsosSampledUVSiteOrder F β ξ T hT w y P 0 (r + 1)) =
      ∑ p : Fin (r + 1) → TorusFirstTreesInput T S,
        (hmsosSampledUVTupleSource p A - hmsosSampledUVTupleSource p 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y P ⟨r,p⟩ U := by
  rw [map_sub, sampledUVOrder_coordinate_eq_tuples F β ξ T hT w y P S A hA,
    sampledUVOrder_coordinate_eq_tuples F β ξ T hT w y P S 0 (fun _ _ => rfl),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => (sub_mul _ _ _).symm

private theorem sampledUV_exp_sub_one_le (z : ℂ) {R : ℝ} (h : ‖z‖ ≤ R) :
    ‖Complex.exp z - 1‖ ≤ Real.exp R - 1 := by
  calc
    ‖Complex.exp z - 1‖ = ‖∑' k, firstSource_expCoefficient true z k‖ := by
      rw [(firstSource_expCoefficient_hasSum true z).tsum_eq]
      rfl
    _ ≤ ∑' k, ‖firstSource_expCoefficient true z k‖ :=
      norm_tsum_le_tsum_norm (firstSource_expCoefficient_norm_summable true z)
    _ = Real.exp ‖z‖ - 1 := by
      have hsum : (∑' k, firstSource_expMajorant true ‖z‖ k) = Real.exp ‖z‖ - 1 := by
        simpa only [ite_true, Bool.true_eq] using
          (firstSource_expMajorant_hasSum true ‖z‖).tsum_eq
      rw [← hsum]
      exact tsum_congr fun k => by
        unfold firstSource_expCoefficient firstSource_expMajorant
        split_ifs <;> simp [norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ Real.exp R - 1 := sub_le_sub_right (Real.exp_le_exp.mpr h) 1

private theorem sampledUV_prod_sub_le {ι : Type*} (s : Finset ι)
    (z c : ι → ℂ) (R : ι → ℝ)
    (hn : ∀ i ∈ s, ‖z i‖ ≤ R i)
    (hd : ∀ i ∈ s, ‖z i - c i‖ ≤ R i - ‖c i‖) :
    ‖(∏ i ∈ s, z i) - ∏ i ∈ s, c i‖ ≤ (∏ i ∈ s, R i) - ∏ i ∈ s, ‖c i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    let Z := ∏ j ∈ s, z j
    let C := ∏ j ∈ s, c j
    let B := ∏ j ∈ s, R j
    have hni := hn i (Finset.mem_insert_self i s)
    have hdi := hd i (Finset.mem_insert_self i s)
    have hs : ‖Z - C‖ ≤ B - ‖C‖ := by
      simpa only [B, Z, C, norm_prod] using
        ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
          (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    change ‖z i * Z - c i * C‖ ≤ R i * B - ‖c i‖ * ∏ j ∈ s, ‖c j‖
    rw [← norm_prod, show z i * Z - c i * C = z i * (Z - C) + (z i - c i) * C by ring]
    calc
      _ ≤ ‖z i‖ * ‖Z - C‖ + ‖z i - c i‖ * ‖C‖ := by
        simpa only [norm_mul] using norm_add_le (z i * (Z - C)) ((z i - c i) * C)
      _ ≤ R i * (B - ‖C‖) + (R i - ‖c i‖) * ‖C‖ := add_le_add
        (mul_le_mul hni hs (norm_nonneg _) ((norm_nonneg _).trans hni))
        (mul_le_mul_of_nonneg_right hdi (norm_nonneg _))
      _ = _ := by ring

/-- A real nonnegative edge profile bounds the positive-source part on
the entire complex polydisc. The subtraction of the zero-source factor
retains the mark and makes the bound vanish on the zero profile. -/
theorem hmsosSampledUVTupleSource_sub_zero_norm_le
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T S) (A : RGTorusEdgeOrbit T → ℂ)
    (R : RGTorusEdgeOrbit T → ℝ) (hA : ∀ e, ‖A e‖ ≤ R e) :
    ‖hmsosSampledUVTupleSource p A - hmsosSampledUVTupleSource p 0‖ ≤
      ‖hmsosSampledUVTupleSource p (fun e => (R e : ℂ))‖ -
        ‖hmsosSampledUVTupleSource p 0‖ := by
  let B (e : RGTorusEdgeOrbit T) := (R e : ℂ)
  let f := torusFirstTreesInputSourceFactor (F := S)
  have hfac (q : TorusFirstTreesInput T S) :
      ‖f A q‖ ≤ ‖f B q‖ ∧ ‖f A q - f 0 q‖ ≤ ‖f B q‖ - ‖f 0 q‖ := by
    cases q with
    | inl Q =>
      let z := ∑ e ∈ Q.val, A e
      let r := ∑ e ∈ Q.val, R e
      have hz : ‖z‖ ≤ r := (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => hA e)
      have hfa : f A (.inl Q) = Complex.exp z := by
        simp [f, z, torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Complex.exp_sum]
      have hfb : f B (.inl Q) = Complex.exp (r : ℂ) := by
        simp [f, B, r, torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Complex.exp_sum]
      have hf0 : f 0 (.inl Q) = 1 := by
        simp [f, torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier]
      simp only [hfa, hfb, hf0, norm_one, Complex.norm_exp, Complex.ofReal_re]
      exact ⟨Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz), sampledUV_exp_sub_one_le z hz⟩
    | inr e =>
      have hn : 0 ≤ Real.exp (R e.val) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp ((norm_nonneg _).trans (hA e.val)))
      have hfb : ‖Complex.exp (B e.val) - 1‖ = Real.exp (R e.val) - 1 := by
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
      simp only [f, torusFirstTreesInputSourceFactor, Pi.zero_apply, Complex.exp_zero, sub_self,
        sub_zero, norm_zero, hfb]
      exact ⟨sampledUV_exp_sub_one_le _ (hA e.val), sampledUV_exp_sub_one_le _ (hA e.val)⟩
  simpa only [hmsosSampledUVTupleSource, norm_prod] using
    sampledUV_prod_sub_le Finset.univ (fun i => f A (p i)) (fun i => f 0 (p i))
      (fun i => ‖f B (p i)‖) (fun i _ => (hfac (p i)).1) (fun i _ => (hfac (p i)).2)

set_option backward.isDefEq.respectTransparency false in
/-- At the shared finite-source cutoff, summability of the marked UV
majorant at the fixed radius and of the zero-source expansion supplies
the source-prefix `ultravioletSummable` field. The majorant is independent
of the amplitude and uses the projected real radius, so collisions add
their contributions. The absolute sum includes the vacuum coordinate
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledUVSummable_of_markedRows
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    (Ncan : Finset CoefficientRgEdge → ℕ) (radius : Finset CoefficientRgEdge → ℝ)
    (zero : ∀ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      Summable (fun r => ‖(monomialBasis _).coord U
        (hmsosSampledUVSiteOrder F β ξ T hT w y P 0 r)‖))
    (marked : ∀ E : Finset CoefficientRgEdge, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
        let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
        let B := torusFirstStepProjectSources T E (fun _ => (radius E : ℂ))
        Summable (fun i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S) =>
          (‖hmsosSampledUVTupleSource i.2 B‖ - ‖hmsosSampledUVTupleSource i.2 0‖) *
            ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U‖)) :
    ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
        Summable (fun r => ‖hmsosSampledSourceUVOrder F β ξ T hT w y P
          (torusFirstStepProjectSources T E A) r‖) := by
  classical
  refine hmsosCanonicalSampledUVSummable_of_spatialCoefficients F β ξ T hT w y P hχ Ncan radius ?_
  intro E hN A hA U
  let q (e : E) := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let Aₜ := torusFirstStepProjectSources T E A
  let R (e : RGTorusEdgeOrbit T) := ∑ a : E, if q a = e then radius E else 0
  have hR (e : RGTorusEdgeOrbit T) : ‖Aₜ e‖ ≤ R e := by
    unfold Aₜ torusFirstStepProjectSources R
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    by_cases he : q a = e
    · simpa only [q, he, ite_true] using (norm_le_pi_norm A a).trans hA
    · have he' : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a.val) ≠ e := he
      simp [he, he']
  have hB : (fun e => (R e : ℂ)) = torusFirstStepProjectSources T E (fun _ => (radius E : ℂ)) := by
    funext e
    unfold R torusFirstStepProjectSources
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    by_cases he : q a = e
    · have he' : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a.val) = e := he
      simp [he, he']
    · have he' : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a.val) ≠ e := he
      simp [he, he']
  have hsupport (e : RGTorusEdgeOrbit T) (he : e ∉ S) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro e' _
    have hne : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e'.val) ≠ e :=
      fun h => he (Finset.mem_image.mpr ⟨e', e'.property, h⟩)
    simp [hne]
  let f (r : ℕ) := (monomialBasis (torusFirstStepSiteCount T)).coord U
    (hmsosSampledUVSiteOrder F β ξ T hT w y P Aₜ r)
  let g (r : ℕ) := (monomialBasis (torusFirstStepSiteCount T)).coord U
    (hmsosSampledUVSiteOrder F β ξ T hT w y P 0 r)
  let term (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :=
    (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
      hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U
  have hs : Summable (fun i => ‖term i‖) := by
    apply (marked E hN U).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    unfold term
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [hB] using hmsosSampledUVTupleSource_sub_zero_norm_le i.2 Aₜ R hR
  have hd : Summable (fun r => ‖f (r + 1) - g (r + 1)‖) := by
    refine (firstSource_finite_order_norm_summable term hs).congr (fun r => congrArg norm ?_)
    have heq := hmsosCanonicalSampledUVIncrement_coordinate_eq_markedRows
      F β ξ T hT w y P S Aₜ hsupport r U
    rw [map_sub] at heq
    exact heq.symm
  have hds : Summable (fun r => ‖f r - g r‖) := (summable_nat_add_iff 1).mp hd
  have hg : Summable (fun r => ‖g r‖) := zero U
  have hsum := hds.add hg
  change Summable (fun r => ‖f r‖)
  apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro r
  calc
    ‖f r‖ = ‖(f r - g r) + g r‖ := by rw [sub_add_cancel]
    _ ≤ ‖f r - g r‖ + ‖g r‖ := norm_add_le _ _

end TiltedIsing.Impl.Transfer
end
