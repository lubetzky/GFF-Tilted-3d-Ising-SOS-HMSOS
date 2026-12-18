-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletJointImages
public import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
import all TiltedIsing.Impl.RG.FirstTreesPatchEndpoints
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedSummand
import Mathlib.Tactic

/-! # Winding weights on selected sampled ultraviolet images -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

private theorem sampledUVSelectedDisplacement_eq
    {V : Type*} {n p : V → ℕ} (P : ∀ v, SelectedPatchSupport (n v) (p v))
    (a : V → HexCoord) (i j : Σ v, Fin (n v)) :
    let R := torusFirstStepModeCoordinates
    let v := if (P j.1).patch j.2 = none then R ((P j.1).black j.2) else R ((P j.1).white j.2)
    hmsosSampledUVSelectedDisplacement P a i j =
      R ((P i.1).white i.2) - v + R (a i.1 - a j.1) := by
  intro R v
  have hreflected (x : HexCoord) : selectedPatchFourierCoord (-x) = -R x := by
    ext <;> simp [selectedPatchFourierCoord, R, torusFirstStepModeCoordinates]
  have hpos : (firstTreePatchBlackPosition (P j.1) j.2).1 = -v := by
    unfold v firstTreePatchBlackPosition
    split <;> simp only [firstTreePatchWhitePosition, hreflected]
  unfold hmsosSampledUVSelectedDisplacement
  rw [hpos, hreflected, map_add, map_sub]
  abel

private theorem sampledUVPatternDist_le_selectedDisplacement
    (L : ℕ+) (m : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (a : Fin (r + 1) → HexCoord)
    (i j : Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1) (γ : HexCoord) :
    let P v := (firstTreeCanonicalInputData L m (p v)).2.2
    torusFirstStepPatternDist L m p i.1 j.1
      (torusFirstStepModeCoordinates (a i.1 - a j.1) + γ) ≤
      torusFirstStepHexNorm (hmsosSampledUVSelectedDisplacement P a i j + γ) := by
  intro P
  let R := torusFirstStepModeCoordinates
  let u := R ((P i.1).white i.2)
  let v := if (P j.1).patch j.2 = none then R ((P j.1).black j.2) else R ((P j.1).white j.2)
  have hu : u ∈ torusFirstStepPatternSites L m p i.1 :=
    torusFirstStep_white_mem_patternSites L m p i.1 i.2
  have hv : v ∈ torusFirstStepPatternSites L m p j.1 := by
    unfold v
    split
    · exact torusFirstStep_black_mem_patternSites L m p j.1 j.2
    · exact torusFirstStep_white_mem_patternSites L m p j.1 j.2
  have hdisp : hmsosSampledUVSelectedDisplacement P a i j = u - v + R (a i.1 - a j.1) :=
    sampledUVSelectedDisplacement_eq P a i j
  calc
    _ ≤ torusFirstStepHexNorm (u - v + (R (a i.1 - a j.1) + γ)) :=
      finsetPairDist_le torusFirstStepHexNorm (R (a i.1 - a j.1) + γ) hu hv
    _ = _ := by rw [← add_assoc, ← hdisp]

/-- Every nonzero closing mark of a coherently lifted selected sampled BBF
tree pays a uniform winding weight. The lifted tree uses the selected column
centres, including a white centre for a transformed black column. The
diameter reserve accounts for motion within each input patch. The residual
uses the same selected displacements as the joint image sum.

Statement for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The incidence and relative period
are those of the selected contraction tree. The systole bound is uniform in
the chosen shape class. The exponent can be fixed by the common ultraviolet
family before torus, twist or source support is chosen. -/
theorem hmsosSampledUVSelectedClosingWinding_le
    {Ξ : Type} [TopologicalSpace Ξ] (G : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ G.tori)
    (L : ℕ+) (m : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (row col : Fin S.toList.length → Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1)
    (hedge : ∀ l, s((row l).1, (col l).1) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (a : Fin (r + 1) → rgPeriodLattice T.basis)
    (image : Fin S.toList.length → torusFirstStepModePeriodLattice T)
    (himage : ∀ l, (image l).val =
      torusFirstStepModeCoordinates ((a (row l).1).val - (a (col l).1).val))
    (i j : Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1)
    (γ : torusFirstStepModePeriodLattice T) (hγ : γ ≠ 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let P v := (firstTreeCanonicalInputData L m (p v)).2.2
    Real.exp ((κ / 2) * Real.sqrt ((T.scale : ℝ) / (6 * G.shapeConstant))) ≤
      ((∏ v, Real.exp (κ * Real.sqrt (torusFirstStepPatternDiam L m p v))) *
        ∏ l, firstIntegrationTreeSpatialWeight κ
          (hmsosSampledUVSelectedDisplacement P 0 (row l) (col l) + (image l).val)) *
      firstIntegrationTreeSpatialWeight κ
        (hmsosSampledUVSelectedDisplacement P (fun v => (a v).val) i j + γ.val) := by
  intro P
  let sites := torusFirstStepPatternSites L m p
  have hne (x : Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1) : (sites x.1).Nonempty :=
    ⟨_, torusFirstStep_white_mem_patternSites L m p x.1 x.2⟩
  let rate := Real.exp ((κ / 2) * Real.sqrt ((T.scale : ℝ) / (6 * G.shapeConstant)))
  have hpath := torusFirstStep_liftedMarkedWeight_le G hT S hS
    (fun l => (row l).1) (fun l => (col l).1) hedge sites
    (fun l => ⟨hne (row l), hne (col l)⟩) (κ / 2) rate (by positivity) le_rfl
    a i.1 j.1 (hne i) (hne j) γ hγ
  have hc : 2 * (κ / 2) = κ := by ring
  rw [hc] at hpath
  refine hpath.trans ?_
  have weight_le {b : ℝ} {x : HexCoord} (hb : b ≤ κ) {δ : ℝ}
      (hδ : δ ≤ torusFirstStepHexNorm x) :
      Real.exp (b * Real.sqrt δ) ≤ firstIntegrationTreeSpatialWeight κ x := by
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hκ
    apply Real.sqrt_le_sqrt
    exact hδ.trans (le_add_of_nonneg_left zero_le_one)
  have hTree (l : Fin S.toList.length) :
      Real.exp (κ * Real.sqrt (finsetPairDist torusFirstStepHexNorm (sites (row l).1)
        (sites (col l).1) (torusFirstStepModeCoordinates
          ((a (row l).1).val - (a (col l).1).val)))) ≤
        firstIntegrationTreeSpatialWeight κ
          (hmsosSampledUVSelectedDisplacement P 0 (row l) (col l) + (image l).val) := by
    rw [← himage l]
    apply weight_le le_rfl
    simpa only [torusFirstStepPatternDist, sites, Pi.zero_apply, sub_self, map_zero, zero_add] using
      sampledUVPatternDist_le_selectedDisplacement L m p 0 (row l) (col l) (image l).val
  have hResidual :
      Real.exp ((κ / 2) * Real.sqrt (finsetPairDist torusFirstStepHexNorm (sites i.1)
        (sites j.1) (torusFirstStepModeCoordinates ((a i.1).val - (a j.1).val) + γ.val))) ≤
        firstIntegrationTreeSpatialWeight κ
          (hmsosSampledUVSelectedDisplacement P (fun v => (a v).val) i j + γ.val) :=
    weight_le (by linarith) (sampledUVPatternDist_le_selectedDisplacement L m p
      (fun v => (a v).val) i j γ.val)
  apply mul_le_mul _ hResidual (Real.exp_pos _).le
    (mul_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun l _ => hTree l))
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

/-- A selected fast tree image is exactly the phased planar selected line
at the coherent lifts. The shift uses the full moving fast column,
including the original Kasteleyn entries. The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVProjectedSelected_eq_at_lifts
    {Ξ : Type} [TopologicalSpace Ξ] (G : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ G.tori)
    (L : ℕ+) (m : Dimers.PlaneHoneycombMatching)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement F z x‖))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * G.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : Fin (r + 1) → rgPeriodLattice T.basis)
    (i j : Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1)
    (γ : torusFirstStepModePeriodLattice T)
    (hγ : γ.val = torusFirstStepModeCoordinates ((a i.1).val - (a j.1).val)) :
    let P v := (firstTreeCanonicalInputData L m (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L m (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter y
    let W := (P i.1).white i.2 + (a i.1).val
    let B l := (P j.1).black l + (a j.1).val
    (∑ l, K j.1 l j.2 * hmsosSampledUVPairImage T F z y ((P j.1).black l) ((P i.1).white i.2) γ) =
      (τ (R W))⁻¹ * (τ (R (a j.1).val) * torusFirstStepProjectedColumnPhase y (P j.1) j.2) *
        ∑ l, selectedPatchMatrix (P j.1) w l j.2 *
          dressedSourceFastSpatialMatrixElement F z (R (W - B l)) := by
  intro P K R τ W B
  have hshift (l : Fin (firstTreeCanonicalInputData L m (p j.1)).1) :
      hmsosSampledUVPairImage T F z y ((P j.1).black l) ((P i.1).white i.2) γ =
        hmsosSampledUVPairImage T F z y (B l) W 0 := by
    unfold hmsosSampledUVPairImage
    simp only [hγ, ZeroMemClass.coe_zero, add_zero, ← map_add]
    congr 2
    unfold W B
    abel
  calc
    _ = ∑ l, K j.1 l j.2 * hmsosSampledUVPairImage T F z y (B l) W 0 :=
      Finset.sum_congr rfl (fun l _ => congrArg (fun x => K j.1 l j.2 * x) (hshift l))
    _ = _ := by
      have h := (hmsosSampledUVProjectedSelected_images G T hT L m F z hs w y
        hy₀ hy p hi hsmall a i j).2.2 0
      simpa only [P, K, R, τ, W, B, ZeroMemClass.coe_zero, add_zero, mul_assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- The regular projected BBF term on the moving sampled grid differs from
its coherently lifted exact closing sum by the winding factor. The cost
uses the selected fast rows and the residual Gram bound slot by slot.
The exterior factors remain in their original signed coefficient.

Statement for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The twist is a unit
character. The projection, fast kernel and physical exterior cutoff
are those of the selected regular chart. The patch diameter reserve
and the common fast exponent pay for every nonzero closing mark. -/
theorem hmsosSampledUVProjectedSummand_winding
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
    let ext j := torusFirstStepProjectedExternalImage T L m D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) p hi 0 (slot j) (o j)
    let e j := torusFirstTreesTransformExternal
      K
      (torusFirstTreesPhysicalExternalVector ST D y
        (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) out) (slot j)
    let fast (γ : Fin S.toList.length → Γ) := ∏ l, tree l (γ l)
    let exterior (γ : Fin t → Γ) := ∏ j, ext j (γ j)
    let jc j := cols (contractionResidualWhite h (finCongr hk j))
    let W := Real.sqrt (1 + u ^ 2)
    let cost j := if (P (jc j).1).IsWhiteInterior (jc j).2 then 1 else
      max 1 (max (3 * M / u) (3 * C.ordinaryMass / u))
    let bound := W ^ (k + 1) * (∏ j, cost j) +
      ∑ _i : Fin (k + 1), ∑ j : Fin (k + 1),
        (W ^ k * ∏ l : Fin k, cost (j.succAbove l)) * C.rowMass
    let planar (x : X) := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (CP x) s h).det
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    (∀ j, Summable (fun γ => extWeight j γ * ‖ext j γ‖)) →
    (∀ l, s((rowL l).1, (colL l).1) = s((S.toList.get l).1.1, (S.toList.get l).1.2)) →
    (∀ x l, (x.1 l).val =
      R ((Z x (rowL l).1).val - (Z x (colL l).1).val)) →
    let diameterWeight := ∏ v, Real.exp (C.rowExponent * Real.sqrt (torusFirstStepPatternDiam L m p v))
    let rate := Real.exp ((C.rowExponent / 2) * Real.sqrt ((T.scale : ℝ) / (6 * G.shapeConstant)))
    rate * ‖torusFirstStepBBFCoordinateSummand a CT e U S h gen -
      factor * ∑' x, (fast x.1 * exterior x.2) * planar x‖ ≤
      diameterWeight * (‖factor‖ *
        ((C.rowMass ^ S.toList.length * ∏ j, ∑' γ, extWeight j γ * ‖ext j γ‖) * bound)) := by
  intro n P ST K Γ X τ R CT CP rowL colL tree ext e fast exterior jc W cost
    bound planar factor hExt hedge hLift diameterWeight rate
  let I := TorusFirstStepMinorImageIndex Γ (k + 1)
  let treeWeight l (γ : Γ) := firstIntegrationTreeSpatialWeight C.rowExponent
    (hmsosSampledUVSelectedDisplacement P 0 (rowL l) (colL l) + γ.val)
  let ir i := rows (contractionResidualBlack h (finCongr hk i))
  let Wl (x : X) := (∏ l, treeWeight l (x.1 l)) * ∏ j, extWeight j (x.2 j)
  let wt (x : X) : I → ℝ := Sum.elim (fun _ => 1)
    (fun s => firstIntegrationTreeSpatialWeight C.rowExponent
      (hmsosSampledUVSelectedDisplacement P (fun v => (Z x v).val)
        (ir s.1.1) (jc s.1.2) + s.2.val))
  obtain ⟨residual, hTsum, hPsum, hmass, hbound⟩ :=
    hmsosSampledUVProjectedSummand_jointImages G T hT L m F z data member hkernel hμ M u hM hu
      hfast y hy₀ hy D hw p hi hsmall a S hS h hk rows cols slot U out gen o ho Z extWeight
      hExtWeight hExt
  let value (i : Σ _ : X, I) := factor * ((fast i.1.1 * exterior i.1.2) * residual i.1 i.2)
  let closedT (i : I) : Prop := (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0
  let closedP (i : I) : Prop := torusFirstStepMinorClosing i = 0
  let liftWeight (x : X) := diameterWeight * Wl x
  have hdiam : 1 ≤ diameterWeight := Finset.one_le_prod₀ fun _ _ =>
    Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))
  have hweight (v : HexCoord) : 1 ≤ firstIntegrationTreeSpatialWeight C.rowExponent v :=
    Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))
  have hWl (x : X) : 1 ≤ Wl x := by
    unfold Wl
    exact one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun l _ =>
      hweight (hmsosSampledUVSelectedDisplacement P 0 (rowL l) (colL l) + (x.1 l).val))
      (Finset.one_le_prod₀ fun j _ => hExtWeight j (x.2 j))
  have hwt (x : X) : ∀ i, 1 ≤ wt x i := by
    rintro (_ | ⟨⟨_, _⟩, _⟩)
    · exact le_rfl
    · exact hweight _
  have hweights x i : 1 ≤ liftWeight x * wt x i :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdiam (hWl x)) (hwt x i)
  have hmonotone (i : I) (hi : closedP i) : closedT i := by
    unfold closedP at hi
    unfold closedT
    rw [hi]
    exact QuotientAddGroup.mk_zero Γ
  have hmass' : Summable (fun i : Σ _ : X, I => liftWeight i.1 * wt i.1 i.2 * ‖value i‖) := by
    refine hmass.mul_left diameterWeight |>.congr ?_
    intro i
    unfold liftWeight value
    ring
  have hmark (x : X) (i : I) (_ : closedT i) (hn : ¬ closedP i) :
      rate ≤ liftWeight x * wt x i := by
    rcases i with _ | ⟨⟨i, j⟩, γ⟩
    · exact False.elim (hn rfl)
    · have hγ : γ ≠ 0 := fun hg => hn (congrArg Subtype.val hg)
      have hgeom := hmsosSampledUVSelectedClosingWinding_le G T hT L m p S hS rowL colL
        hedge (Z x) x.1 (hLift x) (ir i) (jc j) γ hγ C.rowExponent C.rowExponent_pos.le
      refine hgeom.trans ?_
      have hext : 1 ≤ ∏ j, extWeight j (x.2 j) :=
        Finset.one_le_prod₀ fun j _ => hExtWeight j (x.2 j)
      have hTreeNonneg : 0 ≤ ∏ l, treeWeight l (x.1 l) :=
        Finset.prod_nonneg fun l _ => zero_le_one.trans (hweight
          (hmsosSampledUVSelectedDisplacement P 0 (rowL l) (colL l) + (x.1 l).val))
      have hext' := le_mul_of_one_le_right
        (mul_nonneg (zero_le_one.trans hdiam) hTreeNonneg) hext
      dsimp only [liftWeight, Wl, wt, Sum.elim_inr]
      rw [← mul_assoc diameterWeight]
      exact mul_le_mul_of_nonneg_right hext' (zero_le_one.trans (hweight _))
  have hdiff := torusFirstStep_markedDifference_le_of_weights value closedT closedP liftWeight wt
    rate _ _ (Real.exp_pos _).le (by convert hTsum using 2; split_ifs <;> rfl)
    (by convert hPsum using 2; split_ifs <;> rfl) hmonotone hweights hmass' hmark
  refine hdiff.trans ?_
  have hsum : (∑' i : Σ _ : X, I, liftWeight i.1 * wt i.1 i.2 * ‖value i‖) =
      diameterWeight * ∑' i : Σ _ : X, I, Wl i.1 * wt i.1 i.2 * ‖value i‖ := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    unfold liftWeight
    ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_left hbound (zero_le_one.trans hdiam)

end TiltedIsing.Impl.Transfer

end
