-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularCumulantTransport
public import TiltedIsing.Impl.Reference.C3AbsorbedAnnularMarks
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge

/-! # Exact projection of the finite UV marked weight onto the retained modes -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Every active canonical mode comes from the native outer-radius
carrier. Modes added by the cofinal top carrier can only be inactive. -/
theorem packet7C3ActiveTopMode_mem_native
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (N : ℤ)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L N n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (n : ℤ × ℤ)
    (hn : nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n ≠ 0) :
    n ∈ irModes (gmt20NativeUVRadius N) L := by
  classical
  let P := packet7C3Parameters G
  have hχ : P.uvCutoff L N n ≠ 0 := by
    exact fun h => hn ((htop n).symm.trans h)
  by_contra hm
  have hp : 0 < gmt20NativeUVRadius N := by unfold gmt20NativeUVRadius; positivity
  have hr := le_planeNorm_of_not_mem_irModes hp hL hm
  apply hχ
  unfold GMT20Parameters.uvCutoff
  rw [P.chartInv_modeMomentum]
  apply P.chi.eq_zero
  rw [zpow_neg, le_inv_mul_iff₀ (by positivity : 0 < (2 : ℝ)^N)]
  unfold gmt20NativeUVRadius at hr
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hr
  simpa only [mul_comm] using hr

/-- Finite transport of an arbitrary integrated polynomial, including all
four unnormalized two-source moments. The external projection postcomposes
the Gaussian integral and removes the nonretained momentum slots. -/
theorem packet7C3_uvProjectedMoment_eq_top_of_dilation
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (X : Alg (irDim (gmt20NativeUVRadius ((M : ℤ)+k+1)) L)) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let e := fun i => referenceDensityTorusFieldModeEquiv T (mul_pos hs hL) (M+1)
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M ((irEquiv b L).symm i))
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let B := fun i j => if e i = j then -a else 0
    let W := fun i j => if e i = j then a else 0
    let F := ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace (irDim b L) →ₗ[ℂ] GeneratorSpace (irDim b L)))
    gmt20NativeRestrictModes b c L (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) X) =
      gmt20NativeRestrictModes b c L (phiEmbed
        (externalCovarianceFunctional (-nativeUVC3TopBandCovariance T (mul_pos hs hL) top 0 M)
          (F (splitAlg X)))) := by
  intro s P N T b c e a B W F
  let C := -nativeUVC3TopBandCovariance T (mul_pos hs hL) top 0 M
  let D := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
  have h := packet7C3_uvJointCumulant_eq_top_of_dilation G L hL k hs hk top M htop
    (fun _ : Fin 1 => splitAlg X)
  have h₁ : gaussianCovarianceJointCumulant C (fun _ : Fin 1 => F (splitAlg X)) =
      externalCovarianceFunctional C (F (splitAlg X)) := by
    change gaussianCovarianceJointCumulant C (fun _ : Fin 1 => F (splitAlg X)) = _
    rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  have h₂ : gaussianCovarianceJointCumulant D (fun _ : Fin 1 => splitAlg X) =
      externalCovarianceFunctional D (splitAlg X) := by
    rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  change gaussianCovarianceJointCumulant C (fun _ : Fin 1 => F (splitAlg X)) =
    gaussianCovarianceJointCumulant D (fun _ : Fin 1 => splitAlg X) at h
  rw [h₁, h₂] at h
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  exact congrArg (fun X => gmt20NativeRestrictModes b c L (phiEmbed X)) h.symm

/-- All four moments of the actual marked weight are signed canonical
band integrals with one external projection. Consequently the connected
subtraction in the finite marked logarithm is also the same after
transport. -/
theorem packet7C3UVMarkedWeight_eq_topMoments
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (w : ℤˣ) (x : ℝ × ℝ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius G
    let e := fun i => referenceDensityTorusFieldModeEquiv T (mul_pos hs hL) (M+1)
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M ((irEquiv b L).symm i))
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let B := fun i j => if e i = j then -a else 0
    let W := fun i j => if e i = j then a else 0
    let F := ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace (irDim b L) →ₗ[ℂ] GeneratorSpace (irDim b L)))
    let E := fun X => gmt20NativeRestrictModes b c L (phiEmbed
      (externalCovarianceFunctional (-nativeUVC3TopBandCovariance T (mul_pos hs hL) top 0 M)
        (F (splitAlg X))))
    let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
    let ρ y := substitute
      (packet7C3PointField G L N true w y * packet7C3PointField G L N false w y)
    packet7C3UVMarkedWeight G g L N w x =
      ⟨E U, E (U * ρ x), E (U * ρ 0), E (U * ρ x * ρ 0)⟩ := by
  intro s P N T b c e a B W F E U ρ
  let D X := gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) X)
  change (⟨D U, D (U * ρ x), D (U * ρ 0), D (U * ρ x * ρ 0)⟩ : Packet7C3MarkedWeight _) = _
  have h (X : Alg (irDim b L)) : D X = E X :=
    packet7C3_uvProjectedMoment_eq_top_of_dilation G L hL k hs hk top M htop X
  simp only [h]

/-- The four signed field factors of the ordered quartic leave the
bare coupling divided by the dispersion determinant. The Fourier
volume power changes from the old period to the transported period. -/
theorem packet7C3_quartic_modeFactor (s L Δroot : ℝ) (hs : 0 < s) (hL : 0 < L)
    (hΔ : 0 < Δroot) (g : ℂ) :
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * Δroot) : ℂ)⁻¹
    g / (L : ℂ)^6 * (a * (-a))^2 = (g / (Δroot : ℂ)^2) / (T : ℂ)^6 := by
  intro T a
  have ha : a*a = ((s : ℂ)^3 * (Δroot : ℂ))⁻¹ := by
    dsimp only [a]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [mul_neg, neg_sq, ha]
  dsimp only [T]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', Complex.ofReal_ne_zero.mpr hL.ne',
    Complex.ofReal_ne_zero.mpr hΔ.ne']

private theorem projected_splitSubstitute_phi {m n : ℕ}
    (e : Fin m → Fin n) (a : ℂ) (p : Bool) (i : Fin m) :
    let B := fun i j => if e i = j then -a else 0
    let W := fun i j => if e i = j then a else 0
    let F := ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m))
    F (splitAlg (substitute (phi p i))) =
      ExteriorAlgebra.ι ℂ
        ((if p then a • whiteVector (e i) else (-a) • blackVector (e i)),
          phiGen (Pi.single (phiIdx i p) 1)) := by
  intro B W F
  simp only [F, substitute, splitAlg, phi, gen, ExteriorAlgebra.map_apply_ι, split_shift_phiIdx,
    LinearMap.prodMap_apply, LinearMap.id_apply]
  cases p <;> simp only [Bool.false_eq_true, ite_true, ite_false,
    firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white,
    B, W, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ]

/-- An actual point field has the transported canonical phase and active
mask, with a signed integrated generator and the original retained
generator in each term. The two labels can use this equality separately
before forming their ordered density factors. -/
theorem packet7C3ProjectedPointField_eq_topFourier
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (p : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let b := gmt20NativeUVRadius N
    let y := s • P.chartTranspose x
    let e := fun i => referenceDensityTorusFieldModeEquiv T (mul_pos hs hL) (M+1)
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M ((irEquiv b L).symm i))
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let B := fun i j => if e i = j then -a else 0
    let W := fun i j => if e i = j then a else 0
    let F := ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace (irDim b L) →ₗ[ℂ] GeneratorSpace (irDim b L)))
    let Z (n : ℤ × ℤ) := if hn : n ∈ irModes b L then
        let i := irEquiv b L (⟨n, hn⟩, w)
        ExteriorAlgebra.ι ℂ
          ((if p then a • whiteVector (e i) else (-a) • blackVector (e i)),
            phiGen (Pi.single (phiIdx i p) 1))
      else 0
    F (splitAlg (substitute (packet7C3PointField G L N p w x))) =
      ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes (gmt20NativeUVRadius (M+1 : ℕ)) T,
        if nativeUVC3TopCutoff T top M n = 0 then 0 else
          Complex.exp (referenceDensityTorusRawFourierPhase T n (if p then -y else y)) • Z n := by
  classical
  intro s P N T b y e a B W F Z
  simp only [packet7C3PointField, map_smul, map_sum]
  congr 1
  let f (n : ℤ × ℤ) :=
    if nativeUVC3TopCutoff T top M n = 0 then 0 else
      Complex.exp (referenceDensityTorusRawFourierPhase T n (if p then -y else y)) • Z n
  have hmem : irModes b L ⊆ irModes (gmt20NativeUVRadius (M+1 : ℕ)) T := by
    intro n hn
    exact (nativeUVC3_mem_retainedModeSet_iff_mem_irModes T (mul_pos hs hL) (M+1) n).mp
      (packet7C3_uvMode_mem_topCarrier s L hs hL k hk M n hn)
  calc
    _ = ∑ n ∈ irModes b L, f n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have ht : (packet7C3Parameters G).uvCutoff L N n = nativeUVC3TopCutoff T top M n := htop n
      rw [packet7C3_uvCutoff_eq G L N n, ht]
      by_cases h : nativeUVC3TopCutoff T top M n = 0
      · simp only [f, h, ite_true, map_zero]
      · have hn' : n ∈ irModes (gmt20NativeUVRadius N) L := hn
        simp only [f, h, ite_false, map_smul, Z, phiMode, dite_eq_left hn, dite_eq_left hn']
        rw [packet7C3_modePhase_dilate P s L hs hL n x p]
        exact congrArg (fun v =>
          Complex.exp (referenceDensityTorusRawFourierPhase T n (if p then -y else y)) • v)
          (projected_splitSubstitute_phi e a p (irEquiv b L (⟨n, hn⟩, w)))
    _ = ∑ n ∈ irModes (gmt20NativeUVRadius (M+1 : ℕ)) T, f n := by
      refine Finset.sum_subset hmem fun n _ hn => ?_
      simp only [f, Z, dite_eq_right hn, smul_zero, ite_self]

private noncomputable def markedInverse {m : ℕ} (X : Alg m) (k : ℕ) : Alg m :=
  (scalarPart X)⁻¹ • ∑ i ∈ Finset.range k, (1 - (scalarPart X)⁻¹ • X)^i

private theorem markedInverse_eq_of_le {m : ℕ} {X : Alg m} (hX : scalarPart X ≠ 0)
    {k : ℕ} (hk : 4*m+1 ≤ k) :
    markedInverse X (4*m+1) = markedInverse X k := by
  have hz : scalarPart (1 - (scalarPart X)⁻¹ • X) = 0 := by
    rw [map_sub, map_smul, scalarPart_one, smul_eq_mul, inv_mul_cancel₀ hX, sub_self]
  unfold markedInverse
  congr 1
  apply Finset.sum_subset (Finset.range_mono hk)
  intro i _ hi
  have h : 4*m+1 ≤ i := Nat.le_of_not_lt (fun h => hi (Finset.mem_range.mpr h))
  exact pow_eq_zero_of_scalarPart_eq_zero_of_le hz h

private theorem markedInverse_map {m n : ℕ} (F : Alg m →ₐ[ℂ] Alg n)
    (hF : ∀ X, scalarPart (F X) = scalarPart X) (X : Alg m)
    (hX : scalarPart X ≠ 0) :
    F (markedInverse X (4*m+1)) = markedInverse (F X) (4*n+1) := by
  let k := max (4*m+1) (4*n+1)
  have hFX : scalarPart (F X) ≠ 0 := by rwa [hF]
  rw [markedInverse_eq_of_le hX (k := k) (le_max_left _ _),
    markedInverse_eq_of_le hFX (k := k) (le_max_right _ _)]
  simp only [markedInverse, map_smul, map_sum, map_pow, map_sub, map_one, hF]

/-- The projected finite logarithm commutes with every scalar-preserving
exterior projection. The mixed coordinate includes the signed product
of the two separately normalized marked weights. -/
theorem Packet7C3MarkedWeight.normalizedMarks_map_of_nonzero {m n : ℕ}
    (F : Alg m →ₐ[ℂ] Alg n) (hF : ∀ X, scalarPart (F X) = scalarPart X)
    (U : Packet7C3MarkedWeight m) (hU : scalarPart U.ordinary ≠ 0) :
    let V : Packet7C3MarkedWeight n := ⟨F U.ordinary, F U.left, F U.right, F U.mixed⟩
    V.normalizedMarks = (F U.normalizedMarks.1, F U.normalizedMarks.2.1, F U.normalizedMarks.2.2) := by
  intro V
  let I := markedInverse U.ordinary (4*m+1)
  let J := markedInverse (F U.ordinary) (4*n+1)
  have hI : F I = J := markedInverse_map F hF U.ordinary hU
  let C X (a b d : Alg m) := X * d - (X * a) * (X * b)
  let D X (a b d : Alg n) := X * d - (X * a) * (X * b)
  let rm (x : Alg m) := x - algebraMap ℂ _ (scalarPart x)
  let rn (x : Alg n) := x - algebraMap ℂ _ (scalarPart x)
  change (rn (J * F U.left), rn (J * F U.right), rn (D J (F U.left) (F U.right) (F U.mixed))) =
    (F (rm (I * U.left)), F (rm (I * U.right)), F (rm (C I U.left U.right U.mixed)))
  have hm (X : Alg m) : rn (F X) = F (rm X) := by
    simp only [rm, rn, map_sub, AlgHom.commutes, hF]
  rw [← hI, ← map_mul, ← map_mul]
  have hd : D (F I) (F U.left) (F U.right) (F U.mixed) = F (C I U.left U.right U.mixed) := by
    simp only [C, D, map_sub, map_mul]
  rw [hd, hm, hm, hm]

end TiltedIsing.Impl.Reference
