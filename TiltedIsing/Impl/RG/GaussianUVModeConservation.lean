-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.GaussianUVDictionaryComposition
import TiltedIsing.Impl.RG.GaussianUVYStep1LogBridge
import TiltedIsing.Impl.RG.TorusFirstTreesGaugeCumulant
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import all TiltedIsing.Impl.RG.GaussianUVYTransferSupport
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
public import TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import TiltedIsing.Impl.RG.GaussianUVMeasuredMass
import TiltedIsing.Impl.Reference.C3WardUVScalarVolume
import TiltedIsing.Impl.RG.GaussianUVPlaneRadius
import TiltedIsing.Impl.RG.GaussianUVYNativeCharacterComposition
import Mathlib.Tactic

public section
open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft
noncomputable section

private abbrev dimUV (L : ℝ) (N : ℤ) := irDim (gmt20NativeUVRadius N) L

private def sourceUV (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (J : ℤˣ → Momentum → ℂ) :=
  gmt20NativeUVBareColourMap (dimUV L N)
    (gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N J)

private def vertexUV (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) :=
  gmt20NativeUVBareColourMap (dimUV L N)
    (gmt20NativeUVVertex (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian 1 L N)

private def momentsUV (D : AdaptedInfraredCutoffData) (u : ℂ) (L : ℝ) (N : ℤ) :
    Algebra (dimUV L N) →ₗ[ℂ] ℂ :=
  let G := gaussianCovarianceFunctional (Matrix.diagonal
    (gmt20NativeUVCovariance (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D) L N))
  ∑ k ∈ Finset.range (4 * dimUV L N + 1), ((k.factorial : ℂ)⁻¹ * u^k) •
    G.comp (LinearMap.mul ℂ _ (vertexUV D L N ^ k))

private def connectedUV {m : ℕ} (E : Algebra m →ₗ[ℂ] ℂ) :
    Algebra m →ₗ[ℂ] Algebra m →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun X Y => E (X * Y) / E 1 - E X * E Y / (E 1)^2)
    (by intros; simp only [add_mul, map_add]; ring)
    (by intros; simp only [smul_mul_assoc, map_smul, smul_eq_mul]; ring)
    (by intros; simp only [mul_add, map_add]; ring)
    (by intros; simp only [mul_smul_comm, map_smul, smul_eq_mul]; ring)

private theorem connectedUV_apply {m : ℕ} (E : Algebra m →ₗ[ℂ] ℂ) (X Y : Algebra m) :
    connectedUV E X Y = E (X * Y) / E 1 - E X * E Y / (E 1)^2 := rfl

private theorem marksUV (D : AdaptedInfraredCutoffData) (u : ℂ) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → Momentum → ℂ) (S : Finset (Fin 2)) :
    packet8UVMarkedMomentReadout D L N J S u =
      momentsUV D u L N ((S.sort (· ≤ ·)).map (fun i => sourceUV D L N (J i))).prod := by
  simp only [momentsUV, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, LinearMap.mul_apply', packet8UVMarkedMomentReadout,
    sourceUV, vertexUV, dimUV]

private theorem mixedUV (D : AdaptedInfraredCutoffData) (u : ℂ) (L : ℝ) (N : ℤ)
    (J : Fin 2 → ℤˣ → Momentum → ℂ) :
    gmt20MixedDerivative (packet8UVScalarN D u J L N) =
      connectedUV (momentsUV D u L N) (sourceUV D L N (J 0)) (sourceUV D L N (J 1)) := by
  classical
  rw [connectedUV_apply]
  have hm := marksUV D u L N J
  have h0 : packet8UVMarkedMomentReadout D L N J ∅ u = momentsUV D u L N 1 := by simp [hm]
  by_cases h : momentsUV D u L N 1 = 0
  · have hv := (packet8UVFourMarkedReadouts_proved D L N J u).1.trans (h0.trans h)
    dsimp only at hv
    have hc : packet8UVScalarN D u J L N = fun _ => Complex.log 0 := by
      funext t
      rw [packet8UVScalarN, hv, div_zero]
    rw [hc, gmt20MixedDerivative, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0), h]
    simp
  have hs : ({0, 1} : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] := by
    rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide, Fin.sort_univ]
    rfl
  rw [packet8UVTwoDensity_eq_readoutQuotient_of_nonzeroVacuum D L N J u (by rw [h0]; exact h)]
  simp only [hm, hs, Finset.sort_singleton, Finset.sort_empty, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

private theorem wickDiag {m : ℕ} (c b w : Fin m → ℂ) (hw : ∀ i, b i * w i = 1)
    (X : Algebra m) :
    gaussianCovarianceFunctional (Matrix.diagonal c)
      (ExteriorAlgebra.map (torusFirstTreesFastDiagonalGauge b w) X) =
        gaussianCovarianceFunctional (Matrix.diagonal c) X := by
  have h := LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality
    (Matrix.diagonal c) (fun i j => if j = i then b i else 0)
      (fun i j => if j = i then w i else 0)) X
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  unfold torusFirstTreesFastDiagonalGauge
  rw [h]
  congr 2
  ext i j
  by_cases he : i = j
  · subst j
    simp [mul_right_comm (b i) (c i), hw]
  · simp [Matrix.diagonal_apply, he]

private def shiftUV (L : ℝ) (N : ℤ) (χ : ℤ × ℤ → ℂ) :
    Algebra (dimUV L N) →ₐ[ℂ] Algebra (dimUV L N) :=
  let idx (i : Fin (dimUV L N)) := ((irEquiv (gmt20NativeUVRadius N) L).symm i).1.val
  ExteriorAlgebra.map (torusFirstTreesFastDiagonalGauge
    (fun i => χ (idx i)) (fun i => χ (-idx i)))

private theorem shiftField (P : GMT20Parameters) (L : ℝ) (N : ℤ) (χ : ℤ × ℤ → ℂ)
    (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    let B := gmt20NativeUVBareColourMap (dimUV L N)
    let F := if packet7C3UVProfile.cutoff P L N n = 0 then 0 else
      phiMode (gmt20NativeUVRadius N) L p n w
    shiftUV L N χ (B F) = χ (if p then -n else n) • B F := by
  classical
  intro B F
  unfold F
  split
  · simp
  unfold phiMode
  split
  · unfold B shiftUV
    rw [bareColourMap_phi]
    have hb (i : Fin (dimUV L N)) : psiB i = ExteriorAlgebra.ι ℂ (blackVector i) := rfl
    have hw (i : Fin (dimUV L N)) : psiW i = ExteriorAlgebra.ι ℂ (whiteVector i) := rfl
    cases p <;> simp only [Bool.false_eq_true, ite_true, ite_false, hb, hw, ExteriorAlgebra.map_apply_ι,
      torusFirstTrees_fastDiagonalGauge_black, torusFirstTrees_fastDiagonalGauge_white,
      Equiv.symm_apply_apply, map_smul]
  · simp

private theorem shiftVertex (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (χ : ℤ × ℤ → ℂ) (h0 : χ 0 = 1) (ha : ∀ a b, χ a * χ b = χ (a+b)) :
    shiftUV L N χ (vertexUV D L N) = vertexUV D L N := by
  classical
  unfold vertexUV gmt20NativeUVVertex
  simp only [map_smul, map_sum]
  apply congrArg (fun X : Algebra (dimUV L N) => ((1:ℂ) / (L:ℂ)^6) • X)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul]
  have hf := shiftField (packet7C3Parameters D) L N χ
  dsimp only at hf
  rw [hf, hf, hf, hf]
  simp only [Bool.false_eq_true, ite_false, ite_true, smul_mul_smul_comm,
    ha, show -a + d + -k + (a-d+k) = 0 by abel, h0, one_smul]

private theorem shiftSource (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (χ : ℤ × ℤ → ℂ) (ha : ∀ a b, χ a * χ b = χ (a+b)) (w : ℤˣ) (n : ℤ × ℤ) :
    let X := sourceUV D L N (packet8UVPlaneWave L w (packet8UVTransfer D L n))
    shiftUV L N χ X = χ n • X := by
  classical
  intro X
  unfold X sourceUV gmt20NativeProfileInsertion
  simp only [map_smul, map_sum]
  rw [smul_comm (χ n)]
  let P := packet7C3Parameters D
  apply congrArg (fun Y : Algebra (dimUV L N) => (((P.Z : ℂ) * (L : ℂ)^4)⁻¹) • Y)
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun v _ => ?_
  rw [show (packet7C3Parameters D).modeMomentum L d - (packet7C3Parameters D).modeMomentum L a =
    packet8UVTransfer D L (d-a) from packet9_modeMomentum_sub P L a d]
  unfold packet8UVPlaneWave
  split
  · next h =>
    have he := transfer_injective D hL h.2
    rw [smul_comm (χ n)]
    simp only [map_mul]
    have hf := shiftField (packet7C3Parameters D) L N χ
    dsimp only at hf
    rw [hf, hf]
    simp only [Bool.false_eq_true, ite_false, ite_true, smul_mul_smul_comm,
      ha, show -a + d = d - a by abel, he]
  · simp

private theorem shiftMoment (D : AdaptedInfraredCutoffData) (u : ℂ) (L : ℝ)
    (N : ℤ) (χ : ℤ × ℤ → ℂ) (h0 : χ 0 = 1) (ha : ∀ a b, χ a * χ b = χ (a+b))
    (X : Algebra (dimUV L N)) :
    momentsUV D u L N (shiftUV L N χ X) = momentsUV D u L N X := by
  simp only [momentsUV, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mul_apply']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show vertexUV D L N ^ k * shiftUV L N χ X = shiftUV L N χ (vertexUV D L N ^ k * X) by
    rw [map_mul, map_pow, shiftVertex D L N χ h0 ha]]
  dsimp only [shiftUV]
  rw [wickDiag]
  intro i
  rw [ha, add_neg_cancel, h0]

private theorem phaseUV {m : ℕ} (E : Algebra m →ₗ[ℂ] ℂ) (T : Algebra m →ₐ[ℂ] Algebra m)
    (hi : ∀ Z, E (T Z) = E Z) {X Y : Algebra m} {z w : ℂ}
    (hx : T X = z • X) (hy : T Y = w • Y) (hne : z * w ≠ 1) :
    connectedUV E X Y = 0 := by
  have h : connectedUV E (T X) (T Y) = connectedUV E X Y := by
    rw [connectedUV_apply, connectedUV_apply, ← map_mul, hi, hi, hi]
  rw [hx, hy, map_smul (connectedUV E), LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc] at h
  by_contra hn
  exact hne ((mul_eq_right₀ hn).mp h)

private theorem negTransferUV (D : AdaptedInfraredCutoffData) (L : ℝ) (n : ℤ × ℤ) :
    packet8UVTransfer D L (-n) = -packet8UVTransfer D L n := by
  ext <;> simp [packet8UVTransfer, chart] <;> ring

theorem packet8UV_modeConservation (D : AdaptedInfraredCutoffData) (u : ℂ)
    {L : ℝ} (hL : 0 < L) (N : ℤ) (a b : ℤˣ) (p q : ℤ × ℤ) :
    gmt20MixedDerivative (packet8UVScalarN D u
      ![packet8UVPlaneWave L a (packet8UVTransfer D L p),
        packet8UVPlaneWave L b (packet8UVTransfer D L q)] L N) =
      if p + q = 0 then (L : ℂ)^2 * packet8UVTwoDensity D u L N a b q else 0 := by
  have h₂ : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  split
  · next h =>
    rw [eq_neg_of_add_eq_zero_left h, negTransferUV, packet8UVTwoDensity,
      ← mul_assoc, mul_inv_cancel₀ h₂, one_mul]
  · next h =>
    let : Fact (0 < L) := ⟨hL⟩
    have hz (x : ReferenceUVSquareTorus L) : referenceUV_densityPhase L 0 x = 1 := by
      simp [referenceUV_densityPhase]
    obtain ⟨x, hx⟩ : ∃ x, referenceUV_densityPhase L (-(p+q)) x ≠ 1 := by
      by_contra! he
      have heq : referenceUV_densityPhase L (-(p+q)) = referenceUV_densityPhase L 0 :=
        funext fun x => (he x).trans (hz x).symm
      apply h₂
      have hi := referenceUV_densityPhase_integral L (-(p+q))
      simpa only [heq, referenceUV_densityPhase_integral, neg_eq_zero, h, ite_false, ite_true] using hi
    let χ (n : ℤ × ℤ) := referenceUV_densityPhase L (-n) x
    have ha (i j) : χ i * χ j = χ (i+j) := by
      simp only [χ, densityPhase_indexAdd, neg_add]
    have h0 : χ 0 = 1 := by simpa only [χ, neg_zero] using hz x
    have hne : χ p * χ q ≠ 1 := by rw [ha]; exact hx
    simp only [mixedUV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hs := shiftSource D hL N χ ha
    dsimp only at hs
    exact phaseUV (momentsUV D u L N) (shiftUV L N χ)
      (shiftMoment D u L N χ h0 ha) (hs a p) (hs b q) hne

private theorem sumUV {m : ℕ} {ι : Type} (S : Finset ι)
    (K : Algebra m →ₗ[ℂ] Algebra m →ₗ[ℂ] ℂ) (X Y : ι → Algebra m) (f g : ι → ℂ) :
    K (∑ i ∈ S, f i • X i) (∑ j ∈ S, g j • Y j) =
      ∑ j ∈ S, ∑ i ∈ S, f i * (g j * K (X i) (Y j)) := by
  rw [Finset.sum_comm, map_sum K, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul K, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul]

private theorem modesUV (D : AdaptedInfraredCutoffData) (g : ℝ) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (a b : Bool) (J₁ J₂ : Profile) :
    let A := packet8ChiralitySign a
    let B := packet8ChiralitySign b
    let k := packet8UVTransfer D L
    let f w J n := (packet9InitialDensity D g w)⁻¹ * packet8ProfileFourier J (k n) / (L:ℂ)^2
    finite D g (labels a b J₁ J₂) L N =
      ∑ q ∈ packet8UVBox L N, ∑ p ∈ packet8UVBox L N,
        f A J₁ p * (f B J₂ q * (if p+q = 0 then (L:ℂ)^2 *
          packet8UVTwoDensity D g L N A B q else 0)) := by
  intro A B k f
  let H w n := sourceUV D L N (packet8UVPlaneWave L w (k n))
  rw [finite, mixedUV]
  have hs : ∀ w (J : Profile),
      gmt20NativeUVBareColourMap (dimUV L N)
        (∑ n ∈ packet8UVBox L N, f w J n •
          gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
            (packet8UVPlaneWave L w (k n))) =
        ∑ n ∈ packet8UVBox L N, f w J n • H w n := by
    intro w J
    simp only [map_sum, map_smul, H, sourceUV]
  unfold sourceUV
  rw [packet8UVLabelledProfileInsertion_eq_planeWaveSum hL,
    packet8UVLabelledProfileInsertionOne_eq_planeWaveSum hL]
  rw [hs A J₁, hs B J₂, sumUV]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  have h := packet8UV_modeConservation D g hL N A B p q
  simp only [mixedUV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  unfold H k
  rw [h]

private theorem factorUV (x y t v r l : ℂ) (hl : l ≠ 0) :
    x * t / l^2 * (y * v / l^2 * (l^2 * r)) = x * y / l^2 * (t * v * r) := by
  field_simp
  <;> ring

theorem packet8UV_finiteReadout (D : AdaptedInfraredCutoffData) (g r : ℝ) :
    Test r fun a b ψ J₁ J₂ =>
      ∀ L, 8 ≤ packet8UVTorusSize D L → ∀ N,
        packet7InitialRadius D ≤ gmt20NativeUVRadius N →
        finite D g (labels a b J₁ J₂) L N =
          calibration D g a b / (L : ℂ)^2 *
            ∑ n ∈ packet8UVBox L N, (ψ (packet8UVTransfer D L n) : ℂ) *
              packet8UVTwoDensity D (g : ℂ) L N (packet8ChiralitySign a) (packet8ChiralitySign b) n := by
  classical
  intro a b ψ J₁ J₂ ht L hsize N _
  have hs : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hL : 0 < L := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 8).trans_le hsize) hs.le
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [modesUV D g hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hneg : -q ∈ packet8UVBox L N := by
    simp only [packet8UVBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg, Prod.snd_neg] at hq ⊢
    omega
  rw [Finset.sum_eq_single_of_mem (-q) hneg]
  · simp only [neg_add_cancel, ite_true, negTransferUV]
    unfold calibration
    rw [← profileProduct_of_test ht]
    exact factorUV _ _ _ _ _ _ hL'
  · intro p _ hp
    rw [ite_eq_right (mt eq_neg_of_add_eq_zero_left hp)]
    simp

theorem dictionary_of_vacuumDisc {D : AdaptedInfraredCutoffData} {g r δ : ℝ}
    (hv : Packet8UVVacuumZeroFree D δ) (hg : |g| < δ) : Dictionary D g r :=
  dictionary_of_finiteReadout_and_vacuumDisc hv hg (packet8UV_finiteReadout D g r)

open MeasureTheory Filter
open scoped ENNReal

private theorem integrableUV {D g} (d : Disc D g) (a b : Bool) (j : ℕ) :
    Integrable (coeff d a b j) := by
  have hs : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hw (z : Momentum) : 1 ≤ packet8UVPairWeight D d.c' z := by
    unfold packet8UVPairWeight
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hx := mul_nonneg hs.le (planeNorm_nonneg z)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_right hx))
      (Real.one_le_exp (mul_nonneg d.limits.1.le (Real.sqrt_nonneg _)))
  refine ⟨d.limits.2.2.choose_spec.choose_spec.2.1 (packet8ChiralitySign a)
    (packet8ChiralitySign b) j, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (packet8UVYinf_order_global_weight_bound d a b j)
    (by finiteness))
  exact lintegral_mono fun z => le_mul_of_one_le_right bot_le (hw z)

end
end TiltedIsing.Impl.RG.Weak51.UVPairDraft
end
