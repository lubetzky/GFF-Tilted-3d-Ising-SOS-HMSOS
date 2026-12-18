-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSelectedResidual
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedLines
import TiltedIsing.Impl.RG.TorusFirstStepImageJointTreeSum
import Mathlib.Tactic

/-! # Joint line and residual images for the sampled ultraviolet integration -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG MeasureTheory
open scoped Classical

/-- The displacement from the selected column centre to the lifted white
row, using the same signs as the sampled fast image row. -/
@[expose] noncomputable def hmsosSampledUVSelectedDisplacement
    {V : Type*} {n p : V → ℕ} (P : ∀ v, SelectedPatchSupport (n v) (p v))
    (a : V → HexCoord) (i j : Σ v, Fin (n v)) : HexCoord :=
  (firstTreePatchBlackPosition (P j.1) j.2).1 -
    (selectedPatchFourierCoord (-((P i.1).white i.2 + a i.1)) +
      torusFirstStepModeCoordinates (a j.1))

/-- The torus and exactly closing sums of a sampled ultraviolet BBF
summand have a common absolutely summable image series. The tree line
keeps its selected column and weighted row cap. Exterior lines use the
physical first-step plateau. The residual cost depends on its surviving
slots and is uniform over the lifts chosen by the line images.

Statement for the BBF summand in
`lem:finite-size-source-kernels#periodized-difference-and-marks`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The covariance is the moving sampled kernel of
the first integration (the proof of Lemma 5.27 [`lem:moving-first-integration`]). The selected charts are
regular and all twists are unit twists. The exterior cutoff has the
same bare weights as the fast family. A nonempty residual is selected
by `hk`. The exterior summations preserve their signed labels. Both
closing sums use the same lift-independent residual budget. -/
theorem hmsosSampledUVProjectedSummand_jointImages
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {C : FirstStepFamilyConstants}
    (G : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ G.tori)
    (L : ℕ+) (m : Dimers.PlaneHoneycombMatching)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (data : FirstStepFamilyData ι C) (member : ι)
    (hkernel : ∀ x, data.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol data.weights)
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (D : TorusFirstStepCutoff) (hw : D.cutoff.weights = data.weights)
    {r d q t k : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * G.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length)
    (rows cols : Fin q → Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1)
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L m (p v)).1))
    (U : Finset (Fin (2 * d)))
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (ho : ∀ j, quotientHex (rgPeriodLattice T.basis) (o j) = out (gen j))
    (Z : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) → Fin (r + 1) → rgPeriodLattice T.basis)
    (extWeight : Fin t → torusFirstStepModePeriodLattice T → ℝ)
    (hExtWeight : ∀ j γ, 1 ≤ extWeight j γ) :
    let n v := (firstTreeCanonicalInputData L m (p v)).1
    let P v := (firstTreeCanonicalInputData L m (p v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L m (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T data.weights y)
    let Γ := torusFirstStepModePeriodLattice T
    let X := (Fin S.toList.length → Γ) × (Fin t → Γ)
    let I := TorusFirstStepMinorImageIndex Γ (k + 1)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance ST y (sourceFastSetup F z))
        ((firstTreePatchEnum n).symm (rows i)) ((firstTreePatchEnum n).symm (cols j))
    let CP (x : X) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      let lifted v := (P v).translate (Z x v).val
      let W := (lifted (rows i).1).white (rows i).2
      let B l := (lifted (cols j).1).black l
      (τ (R W))⁻¹ * (τ (R (Z x (cols j).1).val) *
        torusFirstStepProjectedColumnPhase y (P (cols j).1) (cols j).2) *
        ∑ l, selectedPatchMatrix (lifted (cols j).1) data.weights l (cols j).2 *
          dressedSourceFastSpatialMatrixElement F z (R (W - B l))
    let rowL l := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL l := cols ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let tree l (γ : Γ) := ∑ v, K (colL l).1 v (colL l).2 *
      hmsosSampledUVPairImage T F z y ((P (colL l).1).black v) ((P (rowL l).1).white (rowL l).2) γ
    let treeWeight l (γ : Γ) := firstIntegrationTreeSpatialWeight C.rowExponent
      (hmsosSampledUVSelectedDisplacement P 0 (rowL l) (colL l) + γ.val)
    let ext j := torusFirstStepProjectedExternalImage T L m D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) p hi 0 (slot j) (o j)
    let e j := torusFirstTreesTransformExternal
      K
      (torusFirstTreesPhysicalExternalVector ST D y
        (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) out) (slot j)
    let fast (γ : Fin S.toList.length → Γ) := ∏ l, tree l (γ l)
    let exterior (γ : Fin t → Γ) := ∏ j, ext j (γ j)
    let Wl (x : X) := (∏ l, treeWeight l (x.1 l)) * ∏ j, extWeight j (x.2 j)
    let ir i := rows (contractionResidualBlack h (finCongr hk i))
    let jc j := cols (contractionResidualWhite h (finCongr hk j))
    let W := Real.sqrt (1 + u ^ 2)
    let cost j := if (P (jc j).1).IsWhiteInterior (jc j).2 then 1 else
      max 1 (max (3 * M / u) (3 * C.ordinaryMass / u))
    let wt (x : X) : I → ℝ := Sum.elim (fun _ => 1)
      (fun s => firstIntegrationTreeSpatialWeight C.rowExponent
        (hmsosSampledUVSelectedDisplacement P (fun v => (Z x v).val)
          (ir s.1.1) (jc s.1.2) + s.2.val))
    let bound := W ^ (k + 1) * (∏ j, cost j) +
      ∑ _i : Fin (k + 1), ∑ j : Fin (k + 1),
        (W ^ k * ∏ l : Fin k, cost (j.succAbove l)) * C.rowMass
    let planar (x : X) := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (CP x) s h).det
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    (∀ j, Summable (fun γ => extWeight j γ * ‖ext j γ‖)) →
    ∃ residual : X → I → ℂ,
      let value (i : Σ _ : X, I) := factor * ((fast i.1.1 * exterior i.1.2) * residual i.1 i.2)
      let mass (i : Σ _ : X, I) := Wl i.1 * wt i.1 i.2 * ‖value i‖
      HasSum (fun i => if (torusFirstStepMinorClosing i.2 : HexCoord ⧸ Γ) = 0 then value i else 0)
        (torusFirstStepBBFCoordinateSummand a CT e U S h gen) ∧
      HasSum (fun i => if torusFirstStepMinorClosing i.2 = 0 then value i else 0)
        (factor * ∑' x, (fast x.1 * exterior x.2) * planar x) ∧
      Summable mass ∧
      (∑' i, mass i) ≤ ‖factor‖ *
        ((C.rowMass ^ S.toList.length * ∏ j, ∑' γ, extWeight j γ * ‖ext j γ‖) * bound) := by
  intro n P ST K Γ X I τ R CT CP rowL colL tree treeWeight ext e fast exterior Wl ir jc W cost
    wt bound planar factor hExt
  have hkernelSum : Summable (fun v => ‖dressedSourceFastSpatialMatrixElement F z v‖) := by
    apply data.envelope_summable.of_nonneg_of_le (fun v => norm_nonneg _)
    intro v
    rw [← hkernel]
    exact (data.ordinary_le member v).trans (le_mul_of_one_le_left (data.envelope_nonneg v)
      (Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))))
  have hWeight (v : HexCoord) : 1 ≤ firstIntegrationTreeSpatialWeight C.rowExponent v :=
    Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))
  have hTree (l : Fin S.toList.length) :
      Summable (fun γ => treeWeight l γ * ‖tree l γ‖) ∧
      (∑' γ, treeWeight l γ * ‖tree l γ‖) ≤ C.rowMass := by
    simpa only [tree, treeWeight, hmsosSampledUVSelectedDisplacement, Pi.zero_apply,
      ZeroMemClass.coe_zero, add_zero, map_zero] using
      hmsosSampledUVProjectedSelected_imageMass_le G T hT L m F z data member hkernel
        y hy₀ hy p hi hsmall 0 (rowL l) (colL l)
  have hFast : HasSum fast (contractionCovarianceProduct CT h) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    apply jetWick_split_product_hasSum
    · intro l
      exact (hTree l).1.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ =>
        le_mul_of_one_le_left (norm_nonneg _) (hWeight _))
    · intro l
      simpa only [tree, CT, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero] using
        (hmsosSampledUVProjectedSelected_images G T hT L m F z hkernelSum data.weights
          y hy₀ hy p hi hsmall 0 (rowL l) (colL l)).2.1
  have hExterior : HasSum exterior (∏ j, e j (gen j)) := by
    dsimp only [e, K]
    rw [← hw]
    apply jetWick_split_product_hasSum
    · exact fun j => (torusFirstStep_projectedExternal_images T L m D y _ _ out
        p hi 0 (slot j) (gen j) (o j) (ho j)).1
    · exact fun j => (torusFirstStep_projectedExternal_images T L m D y _ _ out
        p hi 0 (slot j) (gen j) (o j) (ho j)).2
  let f (γ : Fin S.toList.length → Γ) := ∏ l, treeWeight l (γ l) * ‖tree l (γ l)‖
  let g (γ : Fin t → Γ) := ∏ j, extWeight j (γ j) * ‖ext j (γ j)‖
  have hfn (l : Fin S.toList.length) (γ : Γ) : 0 ≤ treeWeight l γ * ‖tree l γ‖ :=
    mul_nonneg (zero_le_one.trans (hWeight _)) (norm_nonneg _)
  have hgn (j : Fin t) (γ : Γ) : 0 ≤ extWeight j γ * ‖ext j γ‖ :=
    mul_nonneg (zero_le_one.trans (hExtWeight _ _)) (norm_nonneg _)
  obtain ⟨hf, hfb⟩ := jetKernelOneStep_fintype_product_rows _ (fun _ : Fin S.toList.length => C.rowMass)
    hfn (fun l => (hTree l).1) (fun l => (hTree l).2)
  obtain ⟨hg, hgb⟩ := jetKernelOneStep_fintype_product_rows _
    (fun j : Fin t => ∑' γ, extWeight j γ * ‖ext j γ‖) hgn hExt (fun _ => le_rfl)
  have hwgt (x : X) : 1 ≤ Wl x := by
    unfold Wl
    exact one_le_mul_of_one_le_of_one_le
      (Finset.one_le_prod₀ fun l _ => hWeight (hmsosSampledUVSelectedDisplacement P 0
        (rowL l) (colL l) + (x.1 l).val))
      (Finset.one_le_prod₀ fun j _ => hExtWeight j (x.2 j))
  have hwt (x : X) : ∀ i, 1 ≤ wt x i := by
    rintro (_ | ⟨⟨_, _⟩, _⟩)
    · exact le_rfl
    · exact hWeight _
  have hfg (x : X) : Wl x * ‖fast x.1 * exterior x.2‖ = f x.1 * g x.2 := by
    simp only [f, g, Wl, fast, exterior, norm_mul, norm_prod, Finset.prod_mul_distrib]
    ring
  have hfgn (x : X) : 0 ≤ f x.1 * g x.2 :=
    mul_nonneg (Finset.prod_nonneg fun l _ => hfn l _) (Finset.prod_nonneg fun j _ => hgn j _)
  have hfgs : Summable (fun x : X => f x.1 * g x.2) :=
    (summable_prod_of_nonneg hfgn).2 ⟨fun x => hg.mul_left (f x), by
      simp only [tsum_mul_left]
      exact hf.mul_right _⟩
  have hline : Summable (fun x : X => Wl x * ‖fast x.1 * exterior x.2‖) :=
    hfgs.congr fun x => (hfg x).symm
  have hlineBound : (∑' x : X, Wl x * ‖fast x.1 * exterior x.2‖) ≤
      C.rowMass ^ S.toList.length * ∏ j, ∑' γ, extWeight j γ * ‖ext j γ‖ := by
    simp only [hfg]
    rw [← hf.tsum_mul_tsum hg hfgs]
    exact mul_le_mul (by simpa using hfb) hgb
      (tsum_nonneg fun γ => Finset.prod_nonneg fun j _ => hgn j (γ j))
      (pow_nonneg C.rowMass_pos.le _)
  have hResidual (x : X) :=
    hmsosSampledUVProjectedResidual_commonImage G T hT L m F z data member hkernel hμ M u hM hu hfast
      y hy₀ hy p hi hsmall (Z x) S hS h hk a.blackVertex a.whiteVertex rows cols
  dsimp only at hResidual
  choose residual hResT hResP hResMass hResBound _ using hResidual
  have hs (x : X) : Summable (fun i => wt x i * ‖residual x i‖) ∧
      (∑' i, wt x i * ‖residual x i‖) ≤ bound :=
    ⟨hResMass x, hResBound x⟩
  have allImages := torusFirstStep_bbfCoordinateSummand_hasSum_of_jointImages a CT e U S h gen
    fast exterior Wl residual wt (fun _ i => (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0)
    (fun _ i => torusFirstStepMinorClosing i = 0) planar bound hwgt hwt hline
    hFast hExterior hs (fun x => by convert hResT x using 2; split_ifs <;> rfl)
    (fun x => by convert hResP x using 2; split_ifs <;> rfl)
  refine ⟨residual, ?_, ?_, allImages.2.2.1, allImages.2.2.2.trans ?_⟩
  · convert allImages.1 using 2; split_ifs <;> rfl
  · convert allImages.2.1 using 2; split_ifs <;> rfl
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlineBound ?_) (norm_nonneg _)
    exact (tsum_nonneg fun i => mul_nonneg (zero_le_one.trans (hwt (0, 0) i))
      (norm_nonneg _)).trans (hs (0, 0)).2

end TiltedIsing.Impl.Transfer

end
