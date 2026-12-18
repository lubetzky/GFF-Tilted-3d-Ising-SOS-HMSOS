-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSelectedImages
public import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedResidual
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSelectedGram
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletLineMass
import TiltedIsing.Impl.RG.FirstStepFamilyContractions
import all TiltedIsing.Impl.RG.TorusFirstStepImageResidualSlotCosts
import Mathlib.Tactic

/-! # Marked selected residuals of the moving sampled ultraviolet covariance -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG MeasureTheory
open scoped Classical InnerProductSpace

private theorem sampledUVProjectedInterior_character
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (j : Fin (firstTreeCanonicalInputData L M p).1)
    (hj : (firstTreeCanonicalInputData L M p).2.2.IsWhiteInterior j) :
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let e := torusFirstStepModeQuotientEquiv T
    torusFirstStepModeGauge y * (∑ i, K i j * η (e (ST.black i).val.1)) =
      rgBerezinModeSymbol w y η * η (e (ST.white j).val.1) := by
  classical
  intro ST K e
  let S := (firstTreeCanonicalInputData L M p).2.2
  have havail (r : Fin 3) : ∃ i, ST.patch i = ST.patch j ∧
      ST.black i = torusFirstTreesIncomingBlack (T := T) (ST.white j) r := by
    obtain ⟨i, hi, hcoord⟩ := hj.2 r
    have hn (x : HexCoord) : -honeycombNeighborCoord (-x) r = honeycombWhiteNeighborCoord x r := by
      fin_cases r <;> apply Prod.ext <;>
        simp [honeycombNeighborCoord, honeycombWhiteNeighborCoord] <;> ring
    change -S.black i = honeycombNeighborCoord (-S.white j) r at hcoord
    have hi' : S.black i = honeycombWhiteNeighborCoord (S.white j) r := by
      rw [← hn, ← hcoord, neg_neg]
    refine ⟨i, hi, Subtype.ext ?_⟩
    change quotientHex (rgPeriodLattice T.basis) (blackVertex (S.black i)) =
      quotientNeighbor (rgPeriodLattice T.basis)
        (quotientHex (rgPeriodLattice T.basis) (whiteVertex (S.white j))) r
    rw [quotientNeighbor_mk, hi']
    rfl
  have hsum := torusFirstTrees_fatPatchColumn_retainedDirections ST w y
    (fun i => η (e (ST.black i).val.1)) j hj.1
  simp only [smul_eq_mul] at hsum
  change torusFirstStepModeGauge y * (∑ i, rgTorusPatchMatrix ST
    (torusEntropyPatches_actualBerezinPatchKernel T w y) i j * η (e (ST.black i).val.1)) = _
  rw [hsum, rgBerezinModeSymbol, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨i, hi⟩ := havail r
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hi, hi.2]
    have hshift : (torusFirstTreesIncomingBlack (T := T) (ST.white j) r).val.1 =
        (ST.white j).val.1 - (honeycombOffset r : HexCoord ⧸ rgPeriodLattice T.basis) := by
      simp [torusFirstTreesIncomingBlack, quotientNeighbor, (ST.white j).property, sub_eq_add_neg]
    rw [hshift, map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    have hoff (x : HexCoord) : e (x : HexCoord ⧸ rgPeriodLattice T.basis) =
        (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T))
          (torusFirstStepModeCoordinates x) := rfl
    rw [hoff, show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl,
      map_zero, (QuotientAddGroup.mk' (torusFirstStepModePeriodLattice T)).map_zero, sub_zero]
    ring
  · intro k _ hk
    exact ite_eq_right fun h => hk (ST.black_injective (h.2.trans hi.2.symm))
  · simp

/-- The regular projected canonical patch has the same interior and
exceptional Gram costs as the cut-open torus chart. This is on the moving
sampled grid, with the full bare-symbol identity at every mode
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosSampledUVProjectedSelected_gram
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (w : LiquidHoneycombWeights) (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (T : RGTorusShape) (L : ℕ+) (m : Dimers.PlaneHoneycombMatching)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1) :
    let n v := (firstTreeCanonicalInputData L m (p v)).1
    let S v := (firstTreeCanonicalInputData L m (p v)).2.2
    let ST v := torusFirstStepCanonicalProjectedPatch T L m (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let H := EuclideanSpace ℂ (Fin (torusFirstStepSiteCount T))
    ∃ A B : (Σ v, Fin (n v)) → WithLp 2 (H × H),
      (∀ i j, torusFirstTreesSelectedCovariance K
        (hmsosSampledUVPatchCovariance ST y (sourceFastSetup F z))
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) = ⟪A i, B j⟫_ℂ) ∧
      (∀ i, ‖A i‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
      (∀ j, (S j.1).IsWhiteInterior j.2 → ‖B j‖ ≤ 1) ∧
      (∀ j, ¬ (S j.1).IsWhiteInterior j.2 → ‖B j‖ ≤ 3 * M / u) := by
  classical
  intro n S ST K H
  let P := sourceFastSetup F z
  let N := torusFirstStepSiteCount T
  let I := torusFirstStepCharacterModeIndex T
  let e := torusFirstStepModeQuotientEquiv T
  let g (l : Fin N) := movingFastCovarianceSymbol P (hmsosStoppedMomentum T y l)
  let row (i : Σ v, Fin (n v)) (l : Fin N) := I.symm l (-e ((ST i.1).white i.2).val.1)
  let column (j : Σ v, Fin (n v)) (l : Fin N) := torusFirstStepModeGauge y *
    (∑ k, K j.1 k j.2 * I.symm l (e ((ST j.1).black k).val.1))
  let inside (j : Σ v, Fin (n v)) (l : Fin N) := I.symm l (e ((ST j.1).white j.2).val.1) *
    (1 - (physicalDispersionCutoff P (hmsosStoppedMomentum T y l) : ℂ))
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := HexCoord ⧸ rgPeriodLattice T.basis))
  have hrow (i : Σ v, Fin (n v)) (l : Fin N) : ‖row i l‖ ≤ 1 := (AddChar.norm_apply ..).le
  have hcolumn (j : Σ v, Fin (n v)) (l : Fin N) : ‖column j l‖ ≤ 3 := by
    have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
      unfold torusFirstStepModeGauge
      simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
    simp only [column, norm_mul, hg, one_mul]
    simpa only [smul_eq_mul, mul_one] using
      (torusFirstTrees_fatPatchColumn_norm_le (ST j.1) w y hy
        (fun k => I.symm l (e ((ST j.1).black k).val.1)) 1 zero_le_one
        (fun _ => (AddChar.norm_apply ..).le) j.2)
  have hinside (j : Σ v, Fin (n v)) (l : Fin N) : ‖inside j l‖ ≤ 1 := by
    simpa only [inside, norm_mul, AddChar.norm_apply, one_mul] using
      firstStepFamilyMoving_interiorBound F z (hmsosStoppedMomentum T y l)
  have hinterior (j : Σ v, Fin (n v)) (l : Fin N) (hj : (S j.1).IsWhiteInterior j.2) :
      column j l * g l = inside j l := by
    have hc := sampledUVProjectedInterior_character T L m (p j.1) (hi j.1) w y (I.symm l) j.2 hj
    change column j l = rgBerezinModeSymbol w y (I.symm l) * I.symm l (e ((ST j.1).white j.2).val.1) at hc
    have hm : P.mu (hmsosStoppedMomentum T y l) * g l =
        1 - (physicalDispersionCutoff P (hmsosStoppedMomentum T y l) : ℂ) :=
      movingFirstIntegration_fastCovariance_fullMultiplierIdentity F z _
    have hsym : rgBerezinModeSymbol w y (I.symm l) = P.mu (hmsosStoppedMomentum T y l) := by
      rw [rgBerezinModeSymbol_eq_kasteleyn w y hy₀ (hy 1) (hy 2), hμ]
      rfl
    rw [hc, hsym, mul_comm (P.mu _), mul_assoc, hm]
  have hmass : (N : ℝ)⁻¹ * ∑ l, ‖g l‖ ≤ M := by
    calc
      _ ≤ (N : ℝ)⁻¹ * ∑ _l : Fin N, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
          hfast _ (torusFirstStepActualModeMomentum_mem y (I.symm l))) (by positivity)
      _ = M := by simp [Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN.ne']
  have hone : (N : ℝ)⁻¹ * ∑ _l : Fin N, ‖(1 : ℂ)‖ ≤ 1 := by
    simp [Fintype.card_fin, inv_mul_cancel₀ hN.ne']
  obtain ⟨U, V, hUV, hU, hV⟩ := finiteSpectral_gram_of_mass (N : ℝ)⁻¹ M
    (by positivity) hM.le g row column (fun _ => 1) (fun _ => 3)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun i l _ => hrow i l) (fun j l _ => hcolumn j l) hmass
  obtain ⟨X, Y, hXY, hX, hY⟩ := finiteSpectral_gram_of_mass (N : ℝ)⁻¹ 1
    (by positivity) zero_le_one (fun _ => 1) row inside (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun i l _ => hrow i l) (fun j l _ => hinside j l) hone
  have hV' (j) : ‖(1 / 3 : ℂ) • V j‖ ≤ Real.sqrt M := by
    rw [norm_smul]
    norm_num
    linarith [hV j]
  obtain ⟨A, B₀, B₁, hB₀, hB₁, hA, hn₁, hn₀⟩ := correctGram_directSum_tradeoff
    X Y U (fun j => (1 / 3 : ℂ) • V j) M hM u hu
    (fun i => by simpa using hX i) (fun j => by simpa using hY j)
    (fun i => by simpa using hU i) hV'
  let B j := if (S j.1).IsWhiteInterior j.2 then B₁ j else (3 : ℂ) • B₀ j
  refine ⟨A, B, ?_, hA, fun j hj => ?_, fun j hj => ?_⟩
  · intro i j
    have he := sampledUVSelectedCovariance_eq_sum ST w y P i j
    change _ = (N : ℂ)⁻¹ * ∑ l, row i l * column j l * g l at he
    rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    by_cases hj : (S j.1).IsWhiteInterior j.2
    · rw [show B j = B₁ j from ite_eq_left hj, hB₁, ← hXY]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_one, mul_assoc, hinterior j l hj]
    · rw [show B j = (3 : ℂ) • B₀ j from ite_eq_right hj, inner_smul_right, hB₀,
        inner_smul_right, ← hUV]
      ring
  · simpa only [B, ite_eq_left hj] using hn₁ j
  · simp only [B, ite_eq_right hj, norm_smul, Complex.norm_ofNat]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hn₀ j) (by norm_num)

private theorem sampledUVClosingDifference_le {Γ : AddSubgroup HexCoord} {d : ℕ}
    (signed : TorusFirstStepMinorImageIndex Γ d → ℂ)
    (weight : TorusFirstStepMinorImageIndex Γ d → ℝ) (gain : ℝ)
    (hgain : 0 < gain) (hweight : ∀ i, 0 ≤ weight i)
    (hmark : ∀ i, torusFirstStepMinorClosing i ≠ 0 → gain ≤ weight i)
    {T P : ℂ}
    (hT : HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 then signed i else 0) T)
    (hP : HasSum (fun i => if torusFirstStepMinorClosing i = 0 then signed i else 0) P)
    (hmass : Summable (fun i => weight i * ‖signed i‖)) :
    ‖T - P‖ ≤ gain⁻¹ * ∑' i, weight i * ‖signed i‖ := by
  classical
  let mark i := (if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 then signed i else 0) -
    (if torusFirstStepMinorClosing i = 0 then signed i else 0)
  have hdom i : ‖mark i‖ ≤ gain⁻¹ * (weight i * ‖signed i‖) := by
    have hq : (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 := by
      rcases i with j | ⟨⟨j, k⟩, γ⟩
      · exact QuotientAddGroup.mk_zero Γ
      · exact (QuotientAddGroup.eq_zero_iff γ.val).2 γ.property
    by_cases hi : torusFirstStepMinorClosing i = 0
    · unfold mark
      rw [ite_eq_left hq, ite_eq_left hi, sub_self, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hgain.le) (mul_nonneg (hweight i) (norm_nonneg (signed i)))
    · simp only [mark, hi, hq, ite_true, ite_false, sub_zero]
      have h := mul_le_mul_of_nonneg_right (hmark i hi) (norm_nonneg (signed i))
      exact (le_inv_mul_iff₀ hgain).2 h
  have hsum := hmass.mul_left gain⁻¹
  have hs := hsum.of_nonneg_of_le (fun i => norm_nonneg (mark i)) hdom
  rw [← (hT.sub hP).tsum_eq, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hdom hsum)

/-- The two closing sums of the actual moving sampled BBF residual on
a regular projected canonical tuple. The principal entries are the
phased planar selected columns. Every marked entry carries the full
selected column and retains the separate Gram costs of the surviving
slots. The same fast-family row cap bounds each marked image sum. On a
short lift, every nonzero closing discrepancy pays the winding factor.

Intermediate estimate for
`lem:finite-size-source-kernels#periodized-difference-and-marks`,
the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], on the moving fast covariance. The numerical
costs are from the common fast bounds and the common balancing
parameter. The regular-chart condition is the existing shape and patch
condition. Every unit twist is allowed. The residual size is positive
here, as the empty determinant is identically one. -/
theorem hmsosSampledUVProjectedResidual_commonImage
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
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * G.shapeConstant)⁻¹ * (T.scale : ℝ))
    (a : Fin (r + 1) → rgPeriodLattice T.basis)
    {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length)
    (b w : Fin q → V)
    (rows cols : Fin q → Σ v, Fin (firstTreeCanonicalInputData L m (p v)).1) :
    let n v := (firstTreeCanonicalInputData L m (p v)).1
    let P v := (firstTreeCanonicalInputData L m (p v)).2.2
    let P' v := (P v).translate (a v).val
    let ST v := torusFirstStepCanonicalProjectedPatch T L m (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T data.weights y)
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let B (j : Σ v, Fin (n v)) := τ (R (a j.1).val) *
      torusFirstStepProjectedColumnPhase y (P j.1) j.2
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance ST y (sourceFastSetup F z))
        ((firstTreePatchEnum n).symm (rows i)) ((firstTreePatchEnum n).symm (cols j))
    let CP : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      (τ (R ((P' (rows i).1).white (rows i).2)))⁻¹ * B (cols j) *
        ∑ l, selectedPatchMatrix (P' (cols j).1) data.weights l (cols j).2 *
          dressedSourceFastSpatialMatrixElement F z
            (R ((P' (rows i).1).white (rows i).2 - (P' (cols j).1).black l))
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let ir i := rows (contractionResidualBlack h (finCongr hk i))
    let jc j := cols (contractionResidualWhite h (finCongr hk j))
    let x i j := (firstTreePatchBlackPosition (P (jc j).1) (jc j).2).1 -
      (selectedPatchFourierCoord (-((P' (ir i).1).white (ir i).2)) + R (a (jc j).1).val)
    let W := Real.sqrt (1 + u ^ 2)
    let cost j := if (P (jc j).1).IsWhiteInterior (jc j).2 then 1 else
      max 1 (max (3 * M / u) (3 * C.ordinaryMass / u))
    let wt : TorusFirstStepMinorImageIndex Γ (k + 1) → ℝ :=
      Sum.elim (fun _ => 1) (fun s => firstIntegrationTreeSpatialWeight C.rowExponent
        (x s.1.1 s.1.2 + s.2.val))
    let bound := W ^ (k + 1) * (∏ j, cost j) +
      ∑ _i : Fin (k + 1), ∑ j : Fin (k + 1), (W ^ k * ∏ l : Fin k, cost (j.succAbove l)) * C.rowMass
    let radius := (T.scale : ℝ) / (24 * G.shapeConstant * Real.sqrt 2)
    let finite := ∫ t in cube, (wickResidualMatrix S b w CT t h).det
    let planar := ∫ t in cube, (wickResidualMatrix S b w CP t h).det
    ∃ signed : TorusFirstStepMinorImageIndex Γ (k + 1) → ℂ,
      HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 then signed i else 0)
        finite ∧
      HasSum (fun i => if torusFirstStepMinorClosing i = 0 then signed i else 0) planar ∧
      Summable (fun i => wt i * ‖signed i‖) ∧ (∑' i, wt i * ‖signed i‖) ≤ bound ∧
      ((∀ i j, ‖rgIntegerDisplacement (x i j)‖ ≤ radius) →
        ‖finite - planar‖ ≤ Real.exp (-C.rowExponent * Real.sqrt radius) * bound) := by
  intro n P P' ST K Γ τ R B CT CP cube ir jc x W cost wt bound radius finite planar
  have hs : Summable (fun v => ‖dressedSourceFastSpatialMatrixElement F z v‖) := by
    apply data.envelope_summable.of_nonneg_of_le (fun v => norm_nonneg _)
    intro v
    rw [← hkernel]
    exact (data.ordinary_le member v).trans (le_mul_of_one_le_left (data.envelope_nonneg v)
      (Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))))
  let entry (i j : Fin (k + 1)) (γ : Γ) :=
    ∑ l, K (jc j).1 l (jc j).2 * hmsosSampledUVPairImage T F z y
      ((P' (jc j).1).black l) ((P' (ir i).1).white (ir i).2) γ
  let weight (i j : Fin (k + 1)) (γ : Γ) :=
    firstIntegrationTreeSpatialWeight C.rowExponent (x i j + γ.val)
  have hweight i j γ : 1 ≤ weight i j γ :=
    Real.one_le_exp (mul_nonneg C.rowExponent_pos.le (Real.sqrt_nonneg _))
  have hrow (i j) : Summable (fun γ => weight i j γ * ‖entry i j γ‖) ∧
      ∑' γ, weight i j γ * ‖entry i j γ‖ ≤ C.rowMass :=
    hmsosSampledUVProjectedSelected_imageMass_le G T hT L m F z data member hkernel
      y hy₀ hy p hi hsmall a (ir i) (jc j)
  obtain ⟨A, E, hAE, hA, hE₁, hE₀⟩ :=
    hmsosSampledUVProjectedSelected_gram M u hM hu F z hfast data.weights hμ T L m p hi y hy₀ hy
  obtain ⟨WP, BP, hP, _⟩ := firstStepFamily_uniformGram data.covariance data.weights u hu member
  let form j := firstNodePatchForm (P' (jc j).1) data.weights (jc j).2
  let aP i := (starRingEnd ℂ ((τ (R ((P' (ir i).1).white (ir i).2)))⁻¹)) •
    WP (selectedPatchFourierCoord (-((P' (ir i).1).white (ir i).2)))
  let bP j := B (jc j) • BP (form j)
  have hBP j : ‖B (jc j)‖ = 1 := by
    simp only [B, τ, norm_mul, torusFirstStepOrientationCharacter_norm,
      torusFirstStepProjectedColumnPhase_norm, one_mul]
  have haP i : ‖aP i‖ ≤ W := by
    simp only [aP, τ, norm_smul, Complex.norm_conj, norm_inv, torusFirstStepOrientationCharacter_norm,
      inv_one, one_mul]
    exact hP.2.1 _
  have hbP j : ‖bP j‖ ≤ cost j := by
    simp only [bP, norm_smul, hBP, one_mul]
    apply (firstStepFamily_patchGram data member u WP BP hP (P' (jc j).1) (jc j).2).trans
    rw [torusFirstStep_patchWhiteInterior_translate_iff]
    dsimp only [cost]
    split_ifs
    · exact le_rfl
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hbT j : ‖E (jc j)‖ ≤ cost j := by
    dsimp only [cost]
    split_ifs with hj
    · exact hE₁ _ hj
    · exact (hE₀ _ hj).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCP (i j : Fin (k + 1)) :
      CP (contractionResidualBlack h (finCongr hk i))
        (contractionResidualWhite h (finCongr hk j)) = ⟪aP i, bP j⟫_ℂ := by
    simp only [aP, bP, inner_smul_left, inner_smul_right, starRingEnd_self_apply, ← hP.1]
    change _ = B (jc j) * ((τ (R ((P' (ir i).1).white (ir i).2)))⁻¹ *
      firstStepFamilyCovariance data.covariance data.weights member (form j)
        (selectedPatchFourierCoord (-((P' (ir i).1).white (ir i).2))))
    rw [show form j = firstNodePatchForm (P' (jc j).1) data.weights (jc j).2 from rfl,
      firstStepFamilyPatchForm_covariance]
    simp only [CP, ir, jc, hkernel, selectedPatchFourierCoord_sub_eq_mode]
    ring
  have hzero (i j) : entry i j 0 = ⟪aP i, bP j⟫_ℂ := by
    rw [← hCP]
    have he := (hmsosSampledUVProjectedSelected_images G T hT L m F z hs
      data.weights y hy₀ hy p hi hsmall a (ir i) (jc j)).2.2 0
    change entry i j 0 = _ at he
    simp only [CP, P', selectedPatchMatrix_translate]
    simpa only [B, P, τ, R, ir, jc, SelectedPatchSupport.translate,
      AddSubgroup.coe_zero, add_zero, mul_assoc] using he
  have htotal (i j) : HasSum (entry i j) ⟪A (ir i), E (jc j)⟫_ℂ := by
    rw [← hAE]
    exact (hmsosSampledUVProjectedSelected_images G T hT L m F z hs data.weights
      y hy₀ hy p hi hsmall a (ir i) (jc j)).2.1
  let graph := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let s := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  have hg : graph.IsAcyclic := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  let μ := volume.restrict cube
  have sampledUVForestCubeProbability : IsProbabilityMeasure μ :=
    ⟨by simp [μ, cube, Real.volume_Icc_pi]⟩
  let iB (i : Fin (k + 1)) := contractionResidualBlack h (finCongr hk i)
  let iW (j : Fin (k + 1)) := contractionResidualWhite h (finCongr hk j)
  obtain ⟨hTsum, hPsum, hmass, hbound⟩ := torusFirstStep_selectedResidual_commonImage_of_slotGram
    graph hg s (continuous_forestEdgeParameters _ _ S) μ (b ∘ iB) (w ∘ iW)
    aP bP (A ∘ ir) (E ∘ jc) (fun _ => W) cost haP hbP (fun i => hA (ir i)) hbT
    entry weight hweight (fun i j => (hrow i j).1) hzero htotal
  let α (t : S → ℝ) (i j : Fin (k + 1)) : ℂ :=
    forestInterpolation graph (s t) (b (iB i)) (w (iW j))
  have hdetT : finite = ∫ t, (Matrix.of (fun i j =>
      ⟪A (ir i), E (jc j)⟫_ℂ * α t i j)).det ∂μ := by
    apply integral_congr_ae
    filter_upwards with t
    rw [← Matrix.det_submatrix_equiv_self (finCongr hk) (wickResidualMatrix S b w CT t h)]
    congr 1
    ext i j
    have he : CT (iB i) (iW j) = ⟪A (ir i), E (jc j)⟫_ℂ := hAE (ir i) (jc j)
    change α t i j * CT (iB i) (iW j) = ⟪A (ir i), E (jc j)⟫_ℂ * α t i j
    rw [he, mul_comm]
  have hdetP : planar = ∫ t, (Matrix.of (fun i j => ⟪aP i, bP j⟫_ℂ * α t i j)).det ∂μ := by
    apply integral_congr_ae
    filter_upwards with t
    rw [← Matrix.det_submatrix_equiv_self (finCongr hk) (wickResidualMatrix S b w CP t h)]
    congr 1
    ext i j
    change α t i j * CP (iB i) (iW j) = ⟪aP i, bP j⟫_ℂ * α t i j
    rw [hCP i j, mul_comm]
  have hTsum' := hdetT.symm ▸ hTsum
  have hPsum' := hdetP.symm ▸ hPsum
  have hbound' := hbound.trans (show _ ≤ bound from by
    let row (i j : Fin (k + 1)) (γ : Γ) := if γ = 0 then 0 else entry i j γ
    have hn i j γ : 0 ≤ weight i j γ * ‖row i j γ‖ :=
      mul_nonneg (zero_le_one.trans (hweight i j γ)) (norm_nonneg _)
    have hle i j γ : weight i j γ * ‖row i j γ‖ ≤ weight i j γ * ‖entry i j γ‖ := by
      by_cases hg : γ = 0
      · simpa only [row, hg, ite_true, norm_zero, mul_zero] using
          mul_nonneg (zero_le_one.trans (hweight i j γ)) (norm_nonneg (entry i j γ))
      · simp only [row, hg, ite_false, le_refl]
    have hrows i j := (hrow i j).1.of_nonneg_of_le (hn i j) (hle i j)
    have hsum i j := ((hrows i j).tsum_le_tsum (hle i j) (hrow i j).1).trans (hrow i j).2
    let cofactorCost (j : Fin (k + 1)) := W ^ k * ∏ l : Fin k, cost (j.succAbove l)
    have hcost j : 0 ≤ cofactorCost j := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Finset.prod_nonneg fun l _ => (norm_nonneg _).trans (hbP _))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cofactorCost, row] using
      residualImage_bound_sum (W ^ (k + 1) * ∏ j, cost j) cofactorCost hcost
        (fun i j γ => weight i j γ * ‖row i j γ‖)
        (fun _ _ => C.rowMass) hn hrows hsum)

  refine ⟨_, hTsum', hPsum', hmass, hbound', ?_⟩
  intro hshort
  let gain := Real.exp (C.rowExponent * Real.sqrt radius)
  have hshape := G.shapeConstant_pos
  have hr : 0 ≤ radius := by dsimp [radius]; positivity
  have hw : ∀ l, 0 ≤ wt l := by
    rintro (u | ⟨⟨i, j⟩, γ⟩)
    · exact zero_le_one
    · exact (Real.exp_pos _).le
  have hg : ∀ l, torusFirstStepMinorClosing l ≠ 0 → gain ≤ wt l := by
    rintro (u | ⟨⟨i, j⟩, γ⟩) hγ
    · exact False.elim (hγ rfl)
    · have hγ' : γ ≠ 0 := fun he => hγ (congrArg Subtype.val he)
      have hperiod := sampledUV_period_productNorm_lower G hT γ hγ'
      have hfour : (T.scale : ℝ) / (6 * G.shapeConstant * Real.sqrt 2) = 4 * radius := by
        dsimp [radius]
        ring
      rw [hfour] at hperiod
      have hdis : rgIntegerDisplacement γ.val =
          rgIntegerDisplacement (x i j + γ.val) - rgIntegerDisplacement (x i j) := by
        ext <;> simp [rgIntegerDisplacement]
      have htri : ‖rgIntegerDisplacement γ.val‖ ≤
          ‖rgIntegerDisplacement (x i j + γ.val)‖ + ‖rgIntegerDisplacement (x i j)‖ := by
        rw [hdis]
        exact norm_sub_le _ _
      have hlong : radius ≤ ‖rgIntegerDisplacement (x i j + γ.val)‖ := by
        linarith [hshort i j]
      have hmomentum := hlong.trans (momentumProductNorm_le _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hmomentum.trans (le_add_of_nonneg_left zero_le_one)))
        C.rowExponent_pos.le)
  have hdiff := sampledUVClosingDifference_le _ wt gain (Real.exp_pos _) hw hg hTsum' hPsum' hmass
  have hrate : gain⁻¹ = Real.exp (-C.rowExponent * Real.sqrt radius) := by
    rw [neg_mul, Real.exp_neg]
  rw [← hrate]
  exact hdiff.trans (mul_le_mul_of_nonneg_left hbound' (inv_nonneg.mpr (Real.exp_pos _).le))

end TiltedIsing.Impl.Transfer

end
