-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletLineMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import TiltedIsing.Impl.RG.TorusFirstStepModeSplit
import Mathlib.Tactic

/-! # Gram marks for the moving sampled ultraviolet covariance -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG MeasureTheory
open scoped InnerProductSpace

/-- The sampled fast site entry in the gauge of the two lifted sites.
The boundary phase factors over the sites, so the same Gram system can
be used across all slots of a residual matrix (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVLiftedCovariance
    (T : RGTorusShape) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (b w : HexCoord) : ℂ :=
  (torusFirstStepOrientationCharacter y (w - b) * (torusFirstStepModeGauge y)⁻¹) *
    hmsosSampledUVSiteCovariance T y P
      (torusFirstStepBlackModeIndex T (b : HexCoord ⧸ torusFirstStepModePeriodLattice T))
      (torusFirstStepWhiteModeIndex T (w : HexCoord ⧸ torusFirstStepModePeriodLattice T))

private theorem sampledUVLiftedCovariance_gram_of_symbolBound
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (T : RGTorusShape) (y : Fin 3 → ℂ) :
    ∃ A B : HexCoord → EuclideanSpace ℂ (Fin (torusFirstStepSiteCount T)),
      (∀ b w, hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z) b w =
        ⟪A b, B w⟫_ℂ) ∧
      (∀ b, ‖A b‖ ≤ Real.sqrt M) ∧ (∀ w, ‖B w‖ ≤ Real.sqrt M) := by
  let Γ := torusFirstStepModePeriodLattice T
  let n := torusFirstStepSiteCount T
  let I := torusFirstStepCharacterModeIndex T
  let τ := torusFirstStepOrientationCharacter y
  let g (i : Fin n) := movingFastCovarianceSymbol (sourceFastSetup F z) (hmsosStoppedMomentum T y i)
  let a (b : HexCoord) (i : Fin n) := τ (-b) * I.symm i (b : HexCoord ⧸ Γ)
  let b (w : HexCoord) (i : Fin n) := τ w * I.symm i (-(w : HexCoord ⧸ Γ))
  have hn : 0 < (n : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := HexCoord ⧸ rgPeriodLattice T.basis))
  have hmass : (n : ℝ)⁻¹ * ∑ i, ‖g i‖ ≤ M := by
    calc
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          hbound _ (torusFirstStepActualModeMomentum_mem y (I.symm i))) (by positivity)
      _ = M := by simp [Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']
  obtain ⟨U, W, hinner, hU, hW⟩ := finiteSpectral_gram_of_mass (n : ℝ)⁻¹ M
    (by positivity) hM g a b (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one)
    (fun x i _ => by simp [a, τ, torusFirstStepOrientationCharacter_norm, AddChar.norm_apply])
    (fun x i _ => by simp [b, τ, torusFirstStepOrientationCharacter_norm, AddChar.norm_apply])
    hmass
  refine ⟨U, W, ?_, fun x => by simpa only [mul_one] using hU x,
    fun x => by simpa only [mul_one] using hW x⟩
  intro x w
  rw [← hinner, hmsosSampledUVLiftedCovariance, hmsosSampledUVSiteCovariance_eq_fourier]
  have hgauge : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  rw [mul_assoc, inv_mul_cancel_left₀ hgauge]
  change τ (w - x) * ((n : ℂ)⁻¹ * ∑ i, g i * I.symm i ((x : HexCoord ⧸ Γ) - w)) = _
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [a, b, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

private theorem sampledUVLiftedCovariance_commonGram_of_symbolBound
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ G : ℝ, 0 < G ∧ ∀ (F : DressedDispersionSourceFastFamily),
      (∀ z k, k ∈ physicalMomentumFundamentalSquare →
        ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M) →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape) (y : Fin 3 → ℂ),
        ∃ (A B : HexCoord → CorrectGramSpace)
          (U W : HexCoord → EuclideanSpace ℂ (Fin (torusFirstStepSiteCount T))),
          (∀ b w, dressedSourceFastSpatialMatrixElement F z (w - b) = ⟪A b, B w⟫_ℂ) ∧
          (∀ b w, hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z) b w =
            ⟪U b, W w⟫_ℂ) ∧
          (∀ b, ‖A b‖ ≤ G) ∧ (∀ w, ‖B w‖ ≤ G) ∧
          (∀ b, ‖U b‖ ≤ G) ∧ (∀ w, ‖W w‖ ≤ G) := by
  let G := Real.sqrt 2 + (M + 1) + Real.sqrt M
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨G, hG, ?_⟩
  intro F hbound z T y
  obtain ⟨D, _, hmult, _⟩ := firstStepFamilyMoving_covariance_of_supBound F hM hbound
  obtain ⟨A, B, _, hP, _, hA, _, hB⟩ := firstStepFamily_ordinaryInterior D 1 one_pos z
  obtain ⟨U, W, hT, hU, hW⟩ := sampledUVLiftedCovariance_gram_of_symbolBound F z M hM
    (hbound z) T y
  refine ⟨A, B, U, W, ?_, hT, ?_, ?_, ?_, ?_⟩
  · intro b w
    rw [hP w b, FirstStepFamilyCovariance.kernel, hmult, firstStepFamilyMoving_normalizedInverse]
  · intro b
    have hb := hA b
    norm_num at hb
    exact hb.trans (by dsimp [G]; linarith [Real.sqrt_nonneg M])
  · intro w
    have hw := hB w
    change ‖B w‖ ≤ (M + 1) / 1 at hw
    rw [div_one] at hw
    exact hw.trans (by dsimp [G]; linarith [Real.sqrt_nonneg M, Real.sqrt_nonneg 2])
  · intro b
    exact (hU b).trans (by dsimp [G]; linarith [Real.sqrt_nonneg 2])
  · intro w
    exact (hW w).trans (by dsimp [G]; linarith [Real.sqrt_nonneg 2])

private theorem sampledUVLiftedCovariance_short_of_decay
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (M c : ℝ) (hM : 0 < M) (hc : 0 < c) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (∀ x : HexCoord, ‖dressedSourceFastSpatialMatrixElement F z x‖ ≤
        M * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) →
      ∀ (T : RGTorusShape), T ∈ A.tori → ∀ (y : Fin 3 → ℂ) (b w : HexCoord),
        ‖rgIntegerDisplacement (w - b)‖ ≤ (T.scale : ℝ) / (24 * A.shapeConstant * Real.sqrt 2) →
        ‖hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z) b w -
          dressedSourceFastSpatialMatrixElement F z (w - b)‖ ≤
          C * Real.exp (-a * Real.sqrt (T.scale : ℝ)) := by
  classical
  obtain ⟨κ, a, C, hκ, ha, hC, hline⟩ :=
    hmsosSampledUVSiteCovariance_commonLineMass_of_uniformSpatialDecay A M c hM hc
  refine ⟨a, C, ha, hC, ?_⟩
  intro F z hdecay T hT y b w hshort
  let Γ := torusFirstStepModePeriodLattice T
  let Q := HexCoord ⧸ Γ
  let q : Q := (w - b : HexCoord)
  let proj : HexCoord →+ Q := QuotientAddGroup.mk' Γ
  let lift (p : Q) : HexCoord :=
    if p = q then w - b else (QuotientAddGroup.mk'_surjective Γ p).choose
  have hq : lift q = w - b := by simp [lift]
  have hlift (p : Q) : (lift p : Q) = p := by
    by_cases hp : p = q
    · subst p
      rw [hq]
    · exact (show proj (lift p) = p by
        rw [show lift p = (QuotientAddGroup.mk'_surjective Γ p).choose from ite_eq_right hp]
        exact (QuotientAddGroup.mk'_surjective Γ p).choose_spec)
  obtain ⟨B, hB, hmark, hmass⟩ := hline F z hdecay T hT y lift hlift
  have hn (p : Q) : 0 ≤ B p := (norm_nonneg _).trans (hB 0 p).1
  have hBq : B q ≤ C := by
    let W (p : Q) := Real.exp (κ * Real.sqrt (finiteVolumeJetDistance Γ p))
    exact ((le_mul_of_one_le_right (hn q)
      (Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _)))).trans
      (Finset.single_le_sum (f := fun p => B p * W p)
        (fun p _ => mul_nonneg (hn p) (Real.exp_pos _).le) (Finset.mem_univ q))).trans hmass
  have hmark' := hmark (b : Q) q (by simpa only [hq] using hshort)
  have hsum : (b : Q) + q = (w : Q) := by
    change proj b + proj (w - b) = proj w
    rw [← map_add, add_comm b, sub_add_cancel]
  exact ((by simpa only [hq, hsum, hmsosSampledUVLiftedCovariance] using hmark') :
    ‖hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z) b w -
        dressedSourceFastSpatialMatrixElement F z (w - b)‖ ≤
      Real.exp (-a * Real.sqrt (T.scale : ℝ)) * B q).trans
      ((mul_le_mul_of_nonneg_left hBq (Real.exp_pos _).le).trans_eq (mul_comm _ _))

/-- The marked residual BBF integral on a short physical ultraviolet lift.
Its two matrices use the moving sampled fast covariance and its principal
planar entry at the same lifted slots. The bound pays the squared
residual size for the choice of a marked entry and the common Gram
power, uniformly in the twist. The constants depend on the shape class and
the supplied common fast-symbol and spatial bounds, chosen before the
moving chart (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVResidualIntegral_short_of_uniformFastBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (M M' c : ℝ) (hM : 0 ≤ M) (hM' : 0 < M') (hc : 0 < c) :
    ∃ G a C : ℝ, 0 < G ∧ 0 < a ∧ 0 < C ∧
      ∀ (F : DressedDispersionSourceFastFamily),
        (∀ z k, k ∈ physicalMomentumFundamentalSquare →
          ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M) →
        ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
        (∀ x : HexCoord, ‖dressedSourceFastSpatialMatrixElement F z x‖ ≤
          M' * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) →
        ∀ (T : RGTorusShape), T ∈ A.tori → ∀ (y : Fin 3 → ℂ) (v q : ℕ)
        (S : Finset (ForestPair (Fin v))) (_ : S ∈ wickSpanningTrees)
        (b w : Fin q → Fin v) (h : ContractionHistory q S.toList.length)
        (x u : Fin q → HexCoord),
        let d := q - S.toList.length
        let principal : Matrix (Fin q) (Fin q) ℂ :=
          fun i j => dressedSourceFastSpatialMatrixElement F z (u j - x i)
        let sampled : Matrix (Fin q) (Fin q) ℂ :=
          fun i j => hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z) (x i) (u j)
        let J (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S b w M t h).det
        (∀ i j : Fin d,
          let p := u (contractionResidualWhite h j) - x (contractionResidualBlack h i)
          ‖rgIntegerDisplacement p‖ ≤ (T.scale : ℝ) / (24 * A.shapeConstant * Real.sqrt 2)) →
        ‖J sampled - J principal‖ ≤
          G ^ (2 * d) * ((d : ℝ) ^ 2 * C * Real.exp (-a * Real.sqrt (T.scale : ℝ))) := by
  obtain ⟨G, hG, hgram⟩ := sampledUVLiftedCovariance_commonGram_of_symbolBound M hM
  obtain ⟨a, C, ha, hC, herr⟩ := sampledUVLiftedCovariance_short_of_decay A M' c hM' hc
  refine ⟨G, a, C / G ^ 2, hG, ha, by positivity, ?_⟩
  intro F hsymbol z hdecay T hT y v q S hS b w h x u d principal sampled J hshort
  obtain ⟨L, R, L', R', hp, ht, hL, hR, hL', hR'⟩ := hgram F hsymbol z T y
  let f := Real.exp (-a * Real.sqrt (T.scale : ℝ))
  let l i := ((G : ℂ)⁻¹) • L (x i)
  let r j := ((G : ℂ)⁻¹) • R (u j)
  let l' i := ((G : ℂ)⁻¹) • L' (x i)
  let r' j := ((G : ℂ)⁻¹) • R' (u j)
  let P : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪l i, r j⟫_ℂ
  let Q : Matrix (Fin q) (Fin q) ℂ := fun i j => ⟪l' i, r' j⟫_ℂ
  let γ := (G : ℂ)⁻¹ ^ 2
  have hnorm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {a : H} (h : ‖a‖ ≤ G) : ‖((G : ℂ)⁻¹) • a‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hG.le]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hG.le)).trans_eq
      (inv_mul_cancel₀ hG.ne')
  have hP : P = γ • principal := by
    ext i j
    change ⟪l i, r j⟫_ℂ = γ * dressedSourceFastSpatialMatrixElement F z (u j - x i)
    rw [hp]
    simp only [l, r, γ, inner_smul_left, inner_smul_right,
      map_inv₀, Complex.conj_ofReal, pow_two]
    ring
  have hQ : Q = γ • sampled := by
    ext i j
    change ⟪l' i, r' j⟫_ℂ = γ * hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z) (x i) (u j)
    rw [ht]
    simp only [l', r', γ, inner_smul_left, inner_smul_right,
      map_inv₀, Complex.conj_ofReal, pow_two]
    ring
  have hγ : ‖γ‖ = (G ^ 2)⁻¹ := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hG.le, inv_pow]
  have hdiff (i j : Fin d) :
      ‖Q (contractionResidualBlack h i) (contractionResidualWhite h j) -
        P (contractionResidualBlack h i) (contractionResidualWhite h j)‖ ≤ C / G ^ 2 * f := by
    let s := x (contractionResidualBlack h i)
    let t := u (contractionResidualWhite h j)
    have hlocal := herr F z hdecay T hT y s t (hshort i j)
    rw [hP, hQ, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_sub, norm_mul, hγ]
    change ‖hmsosSampledUVLiftedCovariance T y (sourceFastSetup F z) s t -
      dressedSourceFastSpatialMatrixElement F z (t - s)‖ ≤ C * f at hlocal
    exact (mul_le_mul_of_nonneg_left hlocal (inv_nonneg.mpr (sq_nonneg G))).trans_eq (by ring)
  have hres : ‖J Q - J P‖ ≤ (d : ℝ) ^ 2 * (C / G ^ 2 * f) :=
    wickResidualIntegral_sub_le S b w hS h l r l' r'
      (fun i => hnorm (hL (x i))) (fun i => hnorm (hR (u i)))
      (fun i => hnorm (hL' (x i))) (fun i => hnorm (hR' (u i))) _ hdiff
  have hscale (M : Matrix (Fin q) (Fin q) ℂ) : J M = ((G : ℂ) ^ (2 * d)) * J (γ • M) := by
    have hdet (t : S → ℝ) :
        (wickResidualMatrix S b w (γ • M) t h).det =
          γ ^ d * (wickResidualMatrix S b w M t h).det := by
      have he : wickResidualMatrix S b w (γ • M) t h = γ • wickResidualMatrix S b w M t h := by
        ext i j
        simp only [wickResidualMatrix, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [he, Matrix.det_smul, Fintype.card_fin]
    simp only [J, hdet, integral_const_mul]
    rw [← mul_assoc]
    have hGc : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG.ne'
    simp only [γ, pow_mul, inv_pow]
    rw [mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hGc)), one_mul]
  rw [hscale sampled, hscale principal, ← hP, ← hQ, ← mul_sub, norm_mul,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hG.le]
  exact mul_le_mul_of_nonneg_left (hres.trans_eq (by ring)) (by positivity)

end TiltedIsing.Impl.Transfer

end
