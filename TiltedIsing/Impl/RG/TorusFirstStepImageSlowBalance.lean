-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
public import TiltedIsing.Impl.RG.TorusFirstStepSpatialToMode
import TiltedIsing.Impl.RG.TorusFirstTreesReducedNodeFourierCoefficients
import Mathlib.Tactic

/-! # Charge balance of the torus first-step image terms

Every dimer carries one black and one white Grassmann generator, so the
physical site input of a torus pattern is invariant under the charge scaling
that multiplies white site generators and black outputs by `s` and black site
generators and white outputs by `s⁻¹` (Theorem 5.15 [`thm:torus-first-step`]: the insertion is a sum
of products of dimer monomials `ψ_b ψ̄_w`). The fast covariance pairs a black
with a white generator, so the Gaussian integration intertwines the joint
scaling with the output scaling, and every external moment, hence every
logarithm coefficient of the source-free torus series, is fixed by the output
scaling. On the output generators the spatial output map
`torusFirstStepSpatialOutputToRetained` is the slow restriction
`torusFirstStepRestrictSlow` composed with the output scaling by `rB⁻¹`
(black) and `rW⁻¹` (white); with `rB rW = 1` the two agree on the image terms.
This is the first clause of `TorusFirstStepSlowOutputClauses`.
-/

public section
open Classical
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-! ### Fixed points of algebra maps -/

/-- An algebra map fixing every moment of a normalized moment series fixes
every ordinary logarithm coefficient of it. -/
theorem firstSourceOrdinaryLogCoefficient_momentSeries_fixed {A B : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (φ : B →ₐ[ℂ] B) (E : A →ₗ[ℂ] B) (X : A) (h : ∀ m, φ (E (X ^ m)) = E (X ^ m))
    (j : ℕ) :
    φ (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) j) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) j := by
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map]
  congr 1
  unfold firstSourceExternalMomentSeries
  congr 1
  funext m
  rw [h]

/-- A linear map of the joint generators that multiplies each physical site
vector of colour label `0` by `a` and of colour label `1` by `b`, with
`a b = 1`, fixes every physical site input: each dimer contributes one factor
of each label. -/
theorem torusFirstTreesPhysicalSiteInput_map_eq_of_scaling
    {T : RGTorusShape} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (g : (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ×
        GeneratorSpace d) →ₗ[ℂ]
      (GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × GeneratorSpace d))
    (a b : ℂ) (hab : a * b = 1)
    (hg : ∀ p, g (torusFirstTreesPhysicalSiteVector T D y rB rW out p) =
      (if p.2 = 0 then a else b) • torusFirstTreesPhysicalSiteVector T D y rB rW out p)
    (P : RGTorusPattern T) (coef : ℂ) :
    ExteriorAlgebra.map g (torusFirstTreesPhysicalSiteInput D y rB rW out P coef) =
      torusFirstTreesPhysicalSiteInput D y rB rW out P coef := by
  unfold torusFirstTreesPhysicalSiteInput torusFirstTreesPatternWord
  rw [map_smul]
  congr 1
  generalize P.1.toList = l
  induction l with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, map_mul, ih]
    congr 1
    simp only [torusFirstTreesPatternEdgeWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_mul, ExteriorAlgebra.map_apply_ι, hg, map_smul,
      show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false]
    rw [smul_mul_smul_comm, hab, one_smul]

/-! ### The charge scalings -/

/-- The charge scaling of the site generators: black generators by `s⁻¹`,
white generators by `s`. -/
@[expose] noncomputable def torusFirstStepSiteChargeScaling (n : ℕ) (s : ℂ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  firstStepGaussianLinearGeneratorMap (fun i j => if i = j then s⁻¹ else 0)
    (fun i j => if i = j then s else 0)

/-- The charge scaling of the output generators: an output of colour `true`
(black) by `a`, an output of colour `false` (white) by `b`. -/
@[expose] noncomputable def torusFirstStepOutputChargeScaling {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (a b : ℂ) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
  LinearMap.pi fun j => (if (out j).2 then a else b) • LinearMap.proj j

theorem torusFirstStepOutputChargeScaling_apply {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (a b : ℂ)
    (v : GeneratorSpace d) (j : Fin (2*d)) :
    torusFirstStepOutputChargeScaling out a b v j = (if (out j).2 then a else b) * v j := by
  simp only [torusFirstStepOutputChargeScaling, LinearMap.pi_apply]
  split_ifs <;> simp

theorem torusFirstStepSiteChargeScaling_black (n : ℕ) (s : ℂ) (i : Fin n) :
    torusFirstStepSiteChargeScaling n s (blackVector i) = s⁻¹ • blackVector i := by
  simp [torusFirstStepSiteChargeScaling, ite_smul, Finset.sum_ite_eq]

theorem torusFirstStepSiteChargeScaling_white (n : ℕ) (s : ℂ) (i : Fin n) :
    torusFirstStepSiteChargeScaling n s (whiteVector i) = s • whiteVector i := by
  simp [torusFirstStepSiteChargeScaling, ite_smul, Finset.sum_ite_eq]

/-- The Gaussian functional of a black–white covariance is invariant under
the site charge scaling. -/
theorem gaussianCovarianceFunctional_siteChargeScaling {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (hs : s ≠ 0) (F : Algebra n) :
    gaussianCovarianceFunctional C
        (ExteriorAlgebra.map (torusFirstStepSiteChargeScaling n s) F) =
      gaussianCovarianceFunctional C F := by
  have h := LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality C
    (fun i j => if i = j then s⁻¹ else 0) (fun i j => if i = j then s else 0)) F
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  have hC : (Matrix.of fun i j => ∑ a, ∑ b, (if i = a then s⁻¹ else 0) * C a b *
      (if j = b then s else 0)) = C := by
    ext i j
    simp only [Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    field_simp
  unfold torusFirstStepSiteChargeScaling
  rw [h, hC]

/-- The joint charge scaling multiplies each physical site vector by `s`
(white site, black outputs) or `s⁻¹` (black site, white outputs). -/
theorem torusFirstTreesPhysicalSiteVector_chargeScaling
    {T : RGTorusShape} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℂ)
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    ((torusFirstStepSiteChargeScaling _ s).prodMap (torusFirstStepOutputChargeScaling out s s⁻¹))
        (torusFirstTreesPhysicalSiteVector T D y rB rW out p) =
      (if p.2 = 0 then s else s⁻¹) • torusFirstTreesPhysicalSiteVector T D y rB rW out p := by
  unfold torusFirstTreesPhysicalSiteVector
  by_cases hp : p.2 = 0
  · simp only [hp, ite_true, LinearMap.prodMap_apply, Prod.smul_mk,
      torusFirstStepSiteChargeScaling_white]
    congr 1
    funext j
    rw [torusFirstStepOutputChargeScaling_apply]
    cases hj : (out j).2 <;> simp [hj]
  · simp only [hp, ite_false, LinearMap.prodMap_apply, Prod.smul_mk,
      torusFirstStepSiteChargeScaling_black]
    congr 1
    funext j
    rw [torusFirstStepOutputChargeScaling_apply]
    cases hj : (out j).2 <;> simp [hj]

/-- **Charge balance of the external moments.** Every Gaussian moment of a sum
of physical site inputs is fixed by the output charge scaling. -/
theorem torusFirstStep_externalMoment_chargeScaling {T : RGTorusShape} {ι : Type*}
    [Fintype ι] (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (P : ι → RGTorusPattern T) (coef : ι → ℂ) (s : ℂ) (hs : s ≠ 0) (m : ℕ) :
    ExteriorAlgebra.map (torusFirstStepOutputChargeScaling out s s⁻¹)
        (externalCovarianceFunctional C
          ((∑ p, torusFirstTreesPhysicalSiteInput D y rB rW out (P p) (coef p)) ^ m)) =
      externalCovarianceFunctional C
        ((∑ p, torusFirstTreesPhysicalSiteInput D y rB rW out (P p) (coef p)) ^ m) := by
  rw [← externalCovarianceFunctional_naturality_of_invariant C
    (torusFirstStepSiteChargeScaling _ s) (torusFirstStepOutputChargeScaling out s s⁻¹)
    (gaussianCovarianceFunctional_siteChargeScaling C s hs)]
  congr 1
  rw [map_pow, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact torusFirstTreesPhysicalSiteInput_map_eq_of_scaling D y rB rW out _ s s⁻¹
    (mul_inv_cancel₀ hs) (torusFirstTreesPhysicalSiteVector_chargeScaling D y rB rW out s)
    (P p) (coef p)

/-- **Charge balance of the image terms.** Every signed site term of the
source-free torus series is fixed by the output charge scaling. -/
theorem torusFirstStep_imageTorusTerms_chargeScaling {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s : ℂ) (hs : s ≠ 0) (r : ℕ) :
    ExteriorAlgebra.map (torusFirstStepOutputChargeScaling (torusFirstStepImageSiteEquiv T) s s⁻¹)
        (torusFirstStepImageTorusTerms A β ξ hT D y r) =
      torusFirstStepImageTorusTerms A β ξ hT D y r := by
  unfold torusFirstStepImageTorusTerms
  dsimp only
  exact firstSourceOrdinaryLogCoefficient_momentSeries_fixed _ _ _
    (fun m => torusFirstStep_externalMoment_chargeScaling D y _ _ _ _ _ _ s hs m) r

/-! ### The spatial output map on the output generators -/

private theorem blackFourierWave' {T : RGTorusShape} (y : Fin 3 → ℂ)
    (b : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    (torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y
        (blackVector (torusFirstStepBlackModeIndex T b)))).1
        (torusFirstStepCharacterModeIndex T η) = (n : ℂ)⁻¹ * η b := by
  intro n
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let q := Fintype.card Q
  have hn : q = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  rw [torusFirstTrees_actualGrassmann_blackOccurrenceCoefficient]
  unfold torusFirstTreesSpatialFourierCoefficient torusFirstTreesBlackOccurrenceSpatialKernel
  change ((q : ℂ)⁻¹ * ∑ z : Q,
    η z * if torusFirstStepBlackModeIndex T z = torusFirstStepBlackModeIndex T b
      then 1 else 0) = _
  rw [hn]
  congr 1
  calc
    _ = ∑ z : Q, if z = b then η z else 0 := by simp [mul_ite]
    _ = _ := Fintype.sum_ite_eq' b (fun z => η z)

private theorem whiteFourierWave' {T : RGTorusShape} (y : Fin 3 → ℂ)
    (w : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    (torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y
        (whiteVector (torusFirstStepWhiteModeIndex T w)))).2
        (torusFirstStepCharacterModeIndex T η) = torusFirstStepModeGauge y * η (-w) := by
  intro n
  rw [torusFirstTrees_actualGrassmann_whiteOccurrenceCoefficient,
    torusFirstStepModeFourierDualEquiv_apply_eq_spatialSum]
  unfold torusFirstTreesWhiteOccurrenceSpatialKernel
  simp [mul_ite]

private theorem blackModeIndex_symm_site' {T : RGTorusShape}
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    (torusFirstStepBlackModeIndex T).symm i =
      torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) := rfl

private theorem whiteModeIndex_symm_site' {T : RGTorusShape}
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    (torusFirstStepWhiteModeIndex T).symm i =
      torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) := by
  let Γ := rgPeriodLattice T.basis
  have hz : QuotientAddGroup.mk' Γ (honeycombOffset 2) = 0 := by
    rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) from rfl,map_zero]
  simp [torusFirstStepWhiteModeIndex,torusFirstStepTranslateEquiv,hz,Γ]

theorem torusFirstStepImageSiteEquiv_black {T : RGTorusShape}
    (i : Fin (torusFirstStepSiteCount T)) :
    torusFirstStepImageSiteEquiv T (i.castLE (by omega)) =
      (rgBerezinCoordinateIndex T i, true) := by
  change torusFirstStepSupportVertex T _ = _
  simp [torusFirstStepSupportVertex]

theorem torusFirstStepImageSiteEquiv_white {T : RGTorusShape}
    (i : Fin (torusFirstStepSiteCount T)) :
    torusFirstStepImageSiteEquiv T ⟨torusFirstStepSiteCount T + i.val, by omega⟩ =
      (rgBerezinCoordinateIndex T i, false) := by
  change torusFirstStepSupportVertex T _ = _
  simp [torusFirstStepSupportVertex]

/-- **The spatial output map on the output generators.** With the site basis
as output chart, the spatial output map is the slow retained projection of the
actual Fourier transform, after scaling black outputs by `rB⁻¹` and white
outputs by `rW⁻¹`. -/
theorem torusFirstStep_spatialOutputToRetained_imageSite {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ) :
    torusFirstStepSpatialOutputToRetained D y rB rW (torusFirstStepImageSiteEquiv T) =
      (firstStepRetainedGeneratorProjection (torusFirstStepRetainedModeEmbedding T D.cutoff y)).comp
        ((torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap.comp
          (torusFirstStepOutputChargeScaling (torusFirstStepImageSiteEquiv T)
            ((rB : ℂ)⁻¹) ((rW : ℂ)⁻¹))) := by
  have hc : torusFirstStepSiteCount T = Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := rfl
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y)
  let out := torusFirstStepImageSiteEquiv T
  let slow := torusFirstStepRetainedModeEmbedding T D.cutoff y
  let η j := (torusFirstStepCharacterModeIndex T).symm (slow j)
  let Q := torusFirstStepModeQuotientEquiv T
  let S := torusFirstStepSpatialOutputToRetained D y rB rW out
  let W v := torusFirstStepGeneratorColorEquiv n
      (torusFirstStepActualGrassmannFourierEquiv T y v)
  have hW₀ i : (W (whiteVector i)).1 = 0 := by
    simp only [W,n,torusFirstStepActualGrassmannFourierEquiv,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply]
    rw [show (torusFirstStepGeneratorColorEquiv (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (whiteVector i)).1 = 0 by
      funext j
      simp [torusFirstStepGeneratorColorEquiv,whiteVector,Pi.single_apply,Fin.ext_iff,
        show j.val ≠ Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)+i.val by omega],map_zero]
  have hB₀ i : (W (blackVector i)).2 = 0 := by
    simp only [W,n,torusFirstStepActualGrassmannFourierEquiv,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply]
    rw [show (torusFirstStepGeneratorColorEquiv (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) (blackVector i)).2 = 0 by
      funext j
      simp [torusFirstStepGeneratorColorEquiv,blackVector,Pi.single_apply,Fin.ext_iff,
        show Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)+j.val ≠ i.val by omega],map_zero]
  have hW i j : (W (whiteVector i)).2 (slow j) =
      torusFirstStepModeGauge y * η j (-Q (rgBerezinCoordinateIndex T i)) := by
    have h := whiteFourierWave' y ((torusFirstStepWhiteModeIndex T).symm i) (η j)
    dsimp only at h
    rw [(torusFirstStepWhiteModeIndex T).apply_symm_apply,
      (torusFirstStepCharacterModeIndex T).apply_symm_apply] at h
    rwa [whiteModeIndex_symm_site'] at h
  have hB i j : (W (blackVector i)).1 (slow j) =
      (n : ℂ)⁻¹ * η j (Q (rgBerezinCoordinateIndex T i)) := by
    have h := blackFourierWave' y ((torusFirstStepBlackModeIndex T).symm i) (η j)
    dsimp only at h
    rw [(torusFirstStepBlackModeIndex T).apply_symm_apply,
      (torusFirstStepCharacterModeIndex T).apply_symm_apply] at h
    rwa [blackModeIndex_symm_site'] at h
  have hs (v : GeneratorSpace n) : (torusFirstStepGeneratorColorEquiv k (S v)) =
      (fun i => (n : ℂ)⁻¹ * (rB : ℂ)⁻¹ *
        ∑ j, if (out j).2 then v j * η i (Q (out j).1) else 0,
      fun i => torusFirstStepModeGauge y * (rW : ℂ)⁻¹ *
        ∑ j, if (out j).2 then 0 else v j * η i (-Q (out j).1)) := by
    unfold S torusFirstStepSpatialOutputToRetained
    simp only [k,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rfl
  have hp (v : GeneratorSpace n) :
      torusFirstStepGeneratorColorEquiv k
        (firstStepRetainedGeneratorProjection slow (torusFirstStepActualGrassmannFourierEquiv T y v)) =
      ((W v).1 ∘ slow,(W v).2 ∘ slow) := by
    unfold firstStepRetainedGeneratorProjection
    simp only [k,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    rfl
  change S = _
  apply LinearMap.pi_ext
  intro j x
  rw [show (Pi.single j x : GeneratorSpace n) = x • Pi.single j (1 : ℂ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul]
  congr 1
  apply (torusFirstStepGeneratorColorEquiv k).injective
  rw [hs, LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val, hj⟩
    have hji : (Pi.single j (1 : ℂ) : GeneratorSpace n) = blackVector i := by
      unfold blackVector
      congr 1
    have hout : out j = (rgBerezinCoordinateIndex T i, true) := by
      have h := torusFirstStepImageSiteEquiv_black (T := T) i
      rwa [show (i.castLE (by omega) : Fin (2 * torusFirstStepSiteCount T)) = j from
        Fin.ext rfl] at h
    have ht : torusFirstStepOutputChargeScaling out ((rB : ℂ)⁻¹) ((rW : ℂ)⁻¹)
        (Pi.single j 1) = (rB : ℂ)⁻¹ • blackVector i := by
      funext z
      rw [torusFirstStepOutputChargeScaling_apply, hji]
      by_cases hz : z = j
      · subst hz
        simp [hout, blackVector, Pi.single_apply]
      · simp [blackVector, Pi.single_apply, show z ≠ i.castLE (by omega) from
          fun h => hz (h.trans (Fin.ext rfl))]
    rw [ht, map_smul, LinearEquiv.coe_coe, map_smul, map_smul, hp]
    have hsum (f : Fin (2*n) → ℂ) :
        (∑ z, if (out z).2 then (Pi.single j (1 : ℂ) : GeneratorSpace n) z * f z else 0) =
          f j := by
      rw [Finset.sum_eq_single j]
      · simp [hout]
      · intro z _ hz
        simp [Pi.single_apply, hz]
      · simp
    have hsum' (f : Fin (2*n) → ℂ) :
        (∑ z, if (out z).2 then 0 else (Pi.single j (1 : ℂ) : GeneratorSpace n) z * f z) =
          0 := by
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z = j
      · subst hz; simp [hout]
      · simp [Pi.single_apply, hz]
    apply Prod.ext
    · funext a
      simp only [hsum, Prod.smul_fst, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      rw [hB, hout]
      ring
    · funext a
      simp only [hsum', Prod.smul_snd, Pi.smul_apply, Function.comp_apply, smul_eq_mul, hB₀]
      simp
  · have hjn : n ≤ j.val := Nat.le_of_not_gt hj
    let i : Fin n := ⟨j.val - n, by omega⟩
    have hji : (Pi.single j (1 : ℂ) : GeneratorSpace n) = whiteVector i := by
      unfold whiteVector
      congr 1
      exact Fin.ext (by simp [i]; omega)
    have hout : out j = (rgBerezinCoordinateIndex T i, false) := by
      have h := torusFirstStepImageSiteEquiv_white (T := T) i
      rwa [show (⟨torusFirstStepSiteCount T + i.val, by omega⟩ : Fin (2 * torusFirstStepSiteCount T)) = j from
        Fin.ext (by simp [i]; omega)] at h
    have ht : torusFirstStepOutputChargeScaling out ((rB : ℂ)⁻¹) ((rW : ℂ)⁻¹)
        (Pi.single j 1) = (rW : ℂ)⁻¹ • whiteVector i := by
      rw [← hji]
      funext z
      rw [torusFirstStepOutputChargeScaling_apply]
      by_cases hz : z = j
      · subst hz
        simp [hout]
      · simp [Pi.single_apply, hz]
    rw [ht, map_smul, LinearEquiv.coe_coe, map_smul, map_smul, hp]
    have hsum (f : Fin (2*n) → ℂ) :
        (∑ z, if (out z).2 then (Pi.single j (1 : ℂ) : GeneratorSpace n) z * f z else 0) =
          0 := by
      apply Finset.sum_eq_zero
      intro z _
      by_cases hz : z = j
      · subst hz; simp [hout]
      · simp [Pi.single_apply, hz]
    have hsum' (f : Fin (2*n) → ℂ) :
        (∑ z, if (out z).2 then 0 else (Pi.single j (1 : ℂ) : GeneratorSpace n) z * f z) =
          f j := by
      rw [Finset.sum_eq_single j]
      · simp [hout]
      · intro z _ hz
        simp [Pi.single_apply, hz]
      · simp
    apply Prod.ext
    · funext a
      simp only [hsum, Prod.smul_fst, Pi.smul_apply, Function.comp_apply, smul_eq_mul, hW₀]
      simp
    · funext a
      simp only [hsum', Prod.smul_snd, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      rw [hW, hout]
      ring

end TiltedIsing.Impl.RG
