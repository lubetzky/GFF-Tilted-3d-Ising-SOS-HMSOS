-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletStencil
public import TiltedIsing.Impl.RG.FirstStepFamilyMoving
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # Selected Gram costs on the moving ultraviolet grid -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG
open scoped InnerProductSpace

private theorem sampledUVInteriorColumn_character
    (T : RGTorusShape) (a b : ℝ) (Q : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b Q).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b Q).white : Set HexCoord))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (j : Fin n) (hj : S.IsWhiteInterior j) :
    let ST := torusEntropyPatches_quotientPatchSupport T a b Q S hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let e := torusFirstStepModeQuotientEquiv T
    torusFirstStepModeGauge y * (∑ i, K i j * η (e (ST.black i).val.1)) =
      rgBerezinModeSymbol w y η * η (e (ST.white j).val.1) := by
  classical
  intro ST K e
  have havail (r : Fin 3) : ∃ i : Fin n, ST.patch i = ST.patch j ∧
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
      simp [torusFirstTreesIncomingBlack, quotientNeighbor, (ST.white j).property,
        sub_eq_add_neg]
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

private theorem sampledUVSelectedCovariance_eq_sum
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    {T : RGTorusShape} (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (i j : Σ v, Fin (n v)) :
    let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let e := torusFirstStepModeQuotientEquiv T
    let I := torusFirstStepCharacterModeIndex T
    let N := torusFirstStepSiteCount T
    torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance S y P)
      ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) =
      (N : ℂ)⁻¹ * ∑ l : Fin N, I.symm l (-e ((S i.1).white i.2).val.1) *
        (torusFirstStepModeGauge y * (∑ k, K j.1 k j.2 * I.symm l (e ((S j.1).black k).val.1))) *
        movingFastCovarianceSymbol P (hmsosStoppedMomentum T y l) := by
  classical
  intro K e I N
  let g := hmsosSampledUVPatchCovariance S y P ((firstTreePatchEnum n).symm i)
  have hcol := torusFirstTrees_inputColumnMatrix_sum K g j.1 j.2
  simp only [smul_eq_mul] at hcol
  rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
  change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * g k) = _
  rw [hcol]
  have hp (k : Fin (n j.1)) : g ((firstTreePatchEnum n).symm ⟨j.1, k⟩) =
      torusFirstStepModeGauge y * hmsosSampledUVFastValue T y P
        (((S i.1).white i.2).val.1 - ((S j.1).black k).val.1) := by
    simp only [g, hmsosSampledUVPatchCovariance, Matrix.submatrix_apply, Matrix.transpose_apply]
    rw [(firstTreePatchEnum n).apply_symm_apply i,
      (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩,
      hmsosSampledUVSiteCovariance_eq_fastValue]
  simp_rw [hp, hmsosSampledUVFastValue, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [e, I, N, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sub, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- The moving sampled selected covariance has a common Gram system in
which an interior black slot has cost at most one. The white cost can
be made arbitrarily close to one at the expense of the exceptional
black cost only. The full Kasteleyn column acts by (1-X_y) at every
mode, including the bare zeros (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVActualSelectedCovariance_gram
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (w : LiquidHoneycombWeights) (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (T : RGTorusShape) (a b : V → ℝ) (Q : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (Q v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (Q v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ r, ‖y r‖ = 1) :
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (Q v) (S v) (hB v) (hW v)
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
  intro ST K H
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
    have hc : column j l = rgBerezinModeSymbol w y (I.symm l) * I.symm l (e ((ST j.1).white j.2).val.1) :=
      sampledUVInteriorColumn_character T (a j.1) (b j.1) (Q j.1) (S j.1)
        (hB j.1) (hW j.1) w y (I.symm l) j.2 hj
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
  obtain ⟨U, W, hUW, hU, hW'⟩ := finiteSpectral_gram_of_mass (N : ℝ)⁻¹ M
    (by positivity) hM.le g row column (fun _ => 1) (fun _ => 3)
    (fun _ => zero_le_one) (fun _ => by norm_num)
    (fun i l _ => hrow i l) (fun j l _ => hcolumn j l) hmass
  obtain ⟨X, Y, hXY, hX, hY⟩ := finiteSpectral_gram_of_mass (N : ℝ)⁻¹ 1
    (by positivity) zero_le_one (fun _ => 1) row inside (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun i l _ => hrow i l) (fun j l _ => hinside j l) hone
  let s := u / Real.sqrt M
  have hs : 0 < s := div_pos hu (Real.sqrt_pos.2 hM)
  let A i : WithLp 2 (H × H) := WithLp.toLp 2 (((s : ℂ) • U i), X i)
  let B j : WithLp 2 (H × H) := if (S j.1).IsWhiteInterior j.2 then
    WithLp.toLp 2 (0, Y j) else WithLp.toLp 2 ((((s : ℂ)⁻¹) • W j), 0)
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro i j
    have he : torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance ST y P)
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l, row i l * column j l * g l := by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
      exact sampledUVSelectedCovariance_eq_sum ST w y P i j
    change torusFirstTreesSelectedCovariance K (hmsosSampledUVPatchCovariance ST y P)
      ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) = _
    rw [he]
    by_cases hj : (S j.1).IsWhiteInterior j.2
    · simp only [A, B, ite_eq_left hj, WithLp.prod_inner_apply,
        inner_zero_right, zero_add, ← hXY, mul_one]
      congr 1
      exact Finset.sum_congr rfl (fun l _ => by rw [mul_assoc, hinterior j l hj])
    · simp only [A, B, ite_eq_right hj, WithLp.prod_inner_apply,
        inner_zero_right, add_zero, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_mul]
      exact hUW i j
  · intro i
    have hUi : ‖(s : ℂ) • U i‖ ≤ u := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact (mul_le_mul_of_nonneg_left (by simpa using hU i) hs.le).trans_eq
        (div_mul_cancel₀ u (Real.sqrt_ne_zero'.mpr hM))
    have hXi : ‖X i‖ ≤ 1 := by simpa using hX i
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(s : ℂ) • U i‖ ^ 2 + ‖X i‖ ^ 2 ≤ 1 + u ^ 2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hUi 2,
      pow_le_pow_left₀ (norm_nonneg _) hXi 2]
  · intro j hj
    have hYj : ‖Y j‖ ≤ 1 := by simpa using hY j
    dsimp only [B]
    rw [ite_eq_left hj, WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0 : H)‖ ^ 2 + ‖Y j‖ ^ 2) ≤ 1
    simpa using hYj
  · intro j hj
    have hWj : ‖W j‖ ≤ 3 * Real.sqrt M := by simpa only [mul_comm] using hW' j
    have hscaled : ‖((s : ℂ)⁻¹) • W j‖ ≤ 3 * M / u := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
      refine (mul_le_mul_of_nonneg_left hWj (inv_nonneg.mpr hs.le)).trans_eq ?_
      rw [inv_div, div_mul_eq_mul_div, ← mul_assoc, mul_comm (Real.sqrt M) 3,
        mul_assoc, Real.mul_self_sqrt hM.le]
    dsimp only [B]
    rw [ite_eq_right hj, WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖((s : ℂ)⁻¹) • W j‖ ^ 2 + ‖(0 : H)‖ ^ 2) ≤ _
    simpa using hscaled

end TiltedIsing.Impl.Transfer
