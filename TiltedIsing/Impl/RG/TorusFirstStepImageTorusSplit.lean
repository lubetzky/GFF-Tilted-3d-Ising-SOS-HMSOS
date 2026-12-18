-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
import TiltedIsing.Impl.RG.CoefficientSplitting

/-! # Thin and fat input choices in the signed source-free torus row -/

public section

open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The signed input scalar on the torus for the chosen part of the
coefficient certificate. Its sign is the one in the physical site series. -/
@[expose] noncomputable def torusFirstStepImageSplitScalar
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (fat : Bool) (P : RGTorusPattern T) : ℂ :=
  torusFirstTreesPatchInputSign P *
    (if fat then rgTorusLabelledFatCoefficient F β hβ ξ hξ hT Q D.cutoff.weights y P
     else rgTorusLabelledThinCoefficient F β hβ ξ hξ hT Q D.cutoff.weights y P)

/-- The two split scalars reconstruct the actual zero-source input,
including its signed ordered-edge insertion convention. -/
theorem torusFirstStep_imageSplitScalar_add
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :
    let P := torusFirstTreesInputPattern p
    torusFirstStepImageSplitScalar Q hT D y true P +
      torusFirstStepImageSplitScalar Q hT D y false P =
      (torusFirstTreesPatchInputSign P *
        torusFirstTreesInputBaseScalar F β ξ hT D.cutoff.weights y p) *
        torusFirstTreesInputSourceFactor 0 p := by
  cases p with
  | inr e => exact (Finset.notMem_empty _ e.property).elim
  | inl P =>
    simp only [torusFirstStepImageSplitScalar, Bool.false_eq_true, ite_true, ite_false,
      torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
      torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Pi.zero_apply,
      Complex.exp_zero, Finset.prod_const_one, mul_one,
      rgTorusLabelledFatCoefficient, rgTorusLabelledThinCoefficient, rgTorusLabelledCoefficient]
    rw [← mul_add, ← add_mul, ← Complex.ofReal_add, Q.torus_fat_part_definition,
      Q.torus_thin_part_definition]
    unfold rgSplitFatCoefficient
    ring

/-- Expand the regular part of the actual torus row by the same thin/fat
subsets as the planar row. Each subset uses its own balanced BBF choices.
The exceptional part stays on the original tuple carrier. -/
theorem torusFirstStep_imageTorusRow_eq_splitBBFSum_of_finiteConclusion
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ F.parameterRange) (hT : T ∈ F.tori)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (chart : Bool → ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ b P, torusFirstStepImageSplitScalar Q hT D y b P ≠ 0 →
      ((chart b P).patchMatrix D.cutoff.weights y).det ≠ 0)
    (a ρ threshold : ℝ) (hρ : 0 ≤ ρ) (M δ : ℝ≥0∞)
    (hfinite : TorusFirstStepFiniteConclusion F β hβ ξ hξ hT D y hy 1 a ρ M δ
      (F := ∅) (torusFirstStepImageSiteEquiv T)) :
    let F₀ : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T F₀)
    let out := torusFirstStepImageSiteEquiv T
    let base (p : TorusFirstTreesInput T F₀) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar F β ξ hT D.cutoff.weights y p
    let rB := 1 / √D.cutoff.d.1
    let rW := 1 * √D.cutoff.d.1
    let X (p : TorusFirstTreesInput T F₀) := torusFirstTreesPhysicalSiteInput D y rB rW
      out (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor 0 p)
    let G := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let terms := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional G) (∑ p, X p))
    let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
    let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
    let U := Finset.univ.image v
    let sign := (monomialBasis (torusFirstStepSiteCount T)).coord U
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1))
    let gauge := ∏ i, torusFirstStepLocalGauge y
      (infraredTorusImageEquiv (rgPeriodLattice T.basis) (x i, 0), q.1 i)
    let P (p : I) j := torusFirstTreesInputPattern (p.2 j)
    let coef (p : I) b j := torusFirstStepImageSplitScalar Q hT D y b (P p j)
    let large (p : I) := ∃ j, threshold ≤ (rgTorusPatternSize (P p j) : ℝ)
    let term (p : I) := gauge * sign *
      (torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base 0 U /
        ((p.1 + 1).factorial : ℂ))
    let ch (p : I) (E : Finset (Fin (p.1 + 1))) j := chart (decide (j ∈ E)) (P p j)
    let m (p : I) E j := (ch p E j).n
    let S (p : I) E j := torusEntropyPatches_quotientPatchSupport T
      (ch p E j).a (ch p E j).b (P p j)
      (ch p E j).selected (ch p E j).black_range (ch p E j).white_range
    let K (p : I) E j := (ch p E j).patchMatrix D.cutoff.weights y
    let V (p : I) E := torusFirstTreesTransformExternal (K p E)
      (torusFirstTreesPhysicalExternalVector (S p E) D y rB rW out)
    let C (p : I) E := torusFirstTreesSelectedCovariance (K p E)
      (torusFirstTreesPhysicalPatchCovariance (S p E) D.cutoff y)
    let words (p : I) E := firstTreePatchWord (m p E)
    let label (p : I) E := firstTreeInputSlotLabel (words p E)
    let idx (p : I) E := firstTreePatchSlotIndex (m p E)
    let bbF (p : I) (E : Finset (Fin (p.1 + 1))) (phase : Fin (p.1 + 1) → ℂ) :=
      (∏ j, phase j * (coef p (decide (j ∈ E)) j / (K p E j).det)) *
        (∑' k, torusFirstStepBBFCoordinateEntry (C p E)
          (firstTreeInputWordFamily (words p E)) (fun j => (label p E j).2)
          (idx p E) (idx p E) (V p E ∘ label p E) U k)
    ∃ phase : (p : I) → Finset (Fin (p.1 + 1)) → Fin (p.1 + 1) → ℂ,
      (∀ p E j, ‖phase p E j‖ = 1) ∧
      torusFirstStepImageTorusRow T y terms n q =
        (∑' p : I, if large p then 0 else (gauge * sign / ((p.1 + 1).factorial : ℂ)) *
          ∑ E, bbF p E (phase p E)) +
        ∑' p : I, if large p then term p else 0 := by
  classical
  intro F₀ I out base rB rW X G terms x v U sign gauge P coef large term ch m S K V C words label idx bbF
  have hseries := hfinite.2.2.2.2 (fun _ => 0) (fun _ _ => rfl)
    (fun _ => by simpa only [norm_zero] using hρ)
  have htu : Summable (fun p : I => ‖torusFirstTreesActualSiteTupleCoefficient D y 1 out
      p.2 base 0 U / ((p.1 + 1).factorial : ℂ)‖) := (hseries.2.2.2.2 U).1
  have htorus : HasSum term (torusFirstStepImageTorusRow T y terms n q) :=
    torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries β ξ hT D y n q htu
  choose phase hphase hbbf using fun p : I =>
    torusFirstStep_physicalSiteTuple_eq_sum_bbfSplit D y 1 out (P p) (coef p)
      (fun b j => chart b (P p j)) (fun b j => hdet b (P p j)) U
  refine ⟨phase, hphase, ?_⟩
  have hterm (p : I) :
      term p = (gauge * sign / ((p.1 + 1).factorial : ℂ)) * ∑ E, bbF p E (phase p E) := by
    let sum (E : Finset (Fin (p.1 + 1))) := bbF p E (phase p E)
    have h : torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base 0 U = ∑ E, sum E := by
      have he := hbbf p
      dsimp only at he
      simp_rw [show ∀ j, coef p true j + coef p false j =
        base (p.2 j) * torusFirstTreesInputSourceFactor 0 (p.2 j) from
          fun j => torusFirstStep_imageSplitScalar_add Q hT D y (p.2 j)] at he
      unfold torusFirstTreesActualSiteTupleCoefficient
      rw [he]
      apply Finset.sum_congr rfl
      intro E _
      dsimp only [sum, bbF]
      rw [← torusFirstStep_bbfCoordinateSum_eq_tsum]
    unfold term
    rw [h]
    ring
  have hm : Summable (fun p : I => ‖term p‖) := by
    unfold term
    simp_rw [norm_mul (gauge * sign)]
    exact htu.mul_left _
  have hs : Summable (fun p : I => if large p then 0 else term p) :=
    (hm.of_nonneg_of_le (g := fun p => ‖if large p then 0 else term p‖)
      (fun _ => norm_nonneg _) (fun _ => by split <;> simp)).of_norm
  have hl : Summable (fun p : I => if large p then term p else 0) :=
    (hm.of_nonneg_of_le (g := fun p => ‖if large p then term p else 0‖)
      (fun _ => norm_nonneg _) (fun _ => by split <;> simp)).of_norm
  simp_rw [← hterm]
  rw [← hs.tsum_add hl, ← htorus.tsum_eq]
  apply tsum_congr
  intro p
  by_cases hp : large p <;> simp only [hp, ite_true, ite_false, zero_add, add_zero]

end TiltedIsing.Impl.RG
