-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Parity of the ordinary and two labelled C.3 shell inputs -/

public section

open Filter

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private noncomputable def wardSign (m : ℕ) : Alg m →ₐ[ℂ] Alg m := torus (fun _ => -1)

private theorem wardSign_even_coord {m : ℕ} {X : Alg m} (hX : wardSign m X = X)
    (S : Finset (Fin (4*m))) (hS : ¬ Even S.card) : (basis m).repr X S = 0 := by
  have h := congrArg (fun Y => (basis m).repr Y S) hX
  simp only [wardSign, repr_torus, Finset.prod_const, (Nat.not_even_iff_odd.mp hS).neg_one_pow,
    neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.mp h

private theorem wardSign_map {m n : ℕ} (f : Gen m →ₗ[ℂ] Gen n) (X : Alg m) :
    wardSign n (ExteriorAlgebra.map f X) = ExteriorAlgebra.map f (wardSign m X) := by
  have hDiag (k : ℕ) : diagGen (fun _ : Fin (4*k) => (-1 : ℂ)) =
      (-1 : ℂ) • LinearMap.id := by
    ext x i
    rfl
  simp only [wardSign, torus, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hDiag]
  congr 2
  ext x
  simp

private theorem wardSign_partialWick {m : ℕ} (C : Fin m → ℂ) (X : Alg m) :
    wardSign m (partialWick C X) = partialWick C (wardSign m X) := by
  change ((wardSign m).toLinearMap.comp (partialWick C)) X =
    ((partialWick C).comp (wardSign m).toLinearMap) X
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, wardSign, torus_basis,
    Finset.prod_const, partialWick, Module.Basis.constr_basis, map_smul]
  split_ifs with hs
  · have hcard : (S.filter InPhiBlock).card + (xiSet S).card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) InPhiBlock
    rw [← hcard, pow_add, ((gaussianCovarianceFunctional_xiSet C S).2 hs).neg_one_pow,
      mul_one, map_smul, torus_basis, Finset.prod_const]
    simp only [smul_smul, mul_comm (∏ a ∈ xiPairs S, C a) ((-1 : ℂ) ^ (S.filter InPhiBlock).card)]
  · simp

private theorem wardSign_rescale {m : ℕ} (c : ℂ) (X : Alg m) :
    wardSign m (rescaleEven c X) = rescaleEven c (wardSign m X) := by
  change ((wardSign m).toLinearMap.comp (rescaleEven c)) X =
    ((rescaleEven c).comp (wardSign m).toLinearMap) X
  apply LinearMap.congr_fun
  apply (basis m).ext
  intro S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, wardSign, torus_basis, Finset.prod_const,
    rescaleEven, Module.Basis.constr_basis, map_smul, smul_smul, mul_comm]

private theorem wardSign_phiMode (c L : ℝ) (p : Bool) (n : ℤ × ℤ) (ω : ℤˣ) :
    wardSign _ (phiMode c L p n ω) = -phiMode c L p n ω := by
  classical
  unfold phiMode
  split_ifs
  · simp only [wardSign, phi, torus_gen, neg_one_smul]
  · simp

private theorem wardSign_uvVertex (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (N : ℤ) :
    wardSign _ (gmt20NativeUVVertex P χ v g L N) = gmt20NativeUVVertex P χ v g L N := by
  let b := gmt20NativeUVRadius N
  let f (p : Bool) (n : ℤ × ℤ) (ω : ℤˣ) :=
    if χ.cutoff P L N n = 0 then 0 else phiMode b L p n ω
  have hf (p n ω) : wardSign _ (f p n ω) = -f p n ω := by
    unfold f
    split_ifs <;> simp [wardSign_phiMode]
  change wardSign _ ((g / (L : ℂ)^6) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
    v.fourier (adaptedMode L a - adaptedMode L d) •
      (f true a 1 * f false d 1 * f true k (-1) * f false (a-d+k) (-1))) = _
  change _ = (g / (L : ℂ)^6) • ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
    v.fourier (adaptedMode L a - adaptedMode L d) •
      (f true a 1 * f false d 1 * f true k (-1) * f false (a-d+k) (-1))
  simp only [map_smul, map_sum, map_mul, hf, mul_neg, neg_mul, neg_neg]

private theorem wardSign_density (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) :
    wardSign _ (packet7C3WardTestedDensity G g L N ω a) = packet7C3WardTestedDensity G g L N ω a := by
  unfold packet7C3WardTestedDensity packet7C3WardDensityMode
  simp only [map_smul, map_sum, apply_ite, map_zero, map_mul, wardSign_phiMode, neg_mul_neg]

private theorem wardSign_quadratic (c L : ℝ) (ν : ℤˣ → ℂ) (D : ℤˣ → ℂ × ℂ) :
    wardSign _ (localQuadratic c L ν D) = localQuadratic c L ν D := by
  simp only [localQuadratic, map_sum, map_smul, map_mul, wardSign_phiMode, neg_mul_neg]

private theorem wardSign_exp {m : ℕ} (V : Alg m) (hV : wardSign m V = V) :
    wardSign m (expTrunc (substitute V)) = expTrunc (substitute V) := by
  have h := wardSign_map shiftGen V
  change wardSign m (substitute V) = substitute (wardSign m V) at h
  simp only [expTrunc, map_sum, map_smul, map_pow, h, hV]

private theorem wardSign_log {m : ℕ} (W : Alg m) (hW : wardSign m W = W) :
    wardSign m (logNormalized W) = logNormalized W := by
  simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hW]

private theorem wardSign_uvWeight
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    let m := irDim (packet7InitialRadius G) L
    let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    wardSign m W.ordinary = W.ordinary ∧ wardSign m W.left = W.left ∧
      wardSign m W.right = W.right ∧ wardSign m W.mixed = W.mixed := by
  intro m W
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  let P := packet7C3Parameters G
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let E (X : Alg (irDim b L)) := gmt20NativeRestrictModes b c L (partialWick C X)
  let U := expTrunc (substitute V)
  let d (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) := substitute (packet7C3WardTestedDensity G g L N ω a)
  have hd (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) : wardSign _ (d ω a) = d ω a := by
    have h := wardSign_map shiftGen (packet7C3WardTestedDensity G g L N ω a)
    change wardSign _ (d ω a) = substitute (wardSign _ (packet7C3WardTestedDensity G g L N ω a)) at h
    rw [wardSign_density] at h
    exact h
  have hU : wardSign _ U = U := wardSign_exp _ (wardSign_uvVertex _ _ _ _ _ _)
  have hE (X : Alg (irDim b L)) (hX : wardSign (irDim b L) X = X) :
      wardSign m (E X) = E X := by
    have hf (Y : Alg (irDim b L)) :
        wardSign m (gmt20NativeRestrictModes b c L Y) =
          gmt20NativeRestrictModes b c L (wardSign (irDim b L) Y) := by
      unfold gmt20NativeRestrictModes
      exact wardSign_map _ _
    unfold E
    rw [hf, wardSign_partialWick, hX]
  exact ⟨hE U hU, hE _ (by rw [map_mul, hU, hd]), hE _ (by rw [map_mul, hU, hd]),
    hE (U * d ω₁ a₁ * d ω₂ a₂) (by rw [map_mul, map_mul, hU, hd, hd])⟩

private theorem wardSign_integrateMarks {m : ℕ} (C : Fin m → ℂ) (V : Alg m)
    (A : Alg m × Alg m × Alg m) (hV : wardSign m V = V)
    (h₁ : wardSign m A.1 = A.1) (h₂ : wardSign m A.2.1 = A.2.1)
    (h₁₂ : wardSign m A.2.2 = A.2.2) :
    let W := packet7C3IntegrateMarks C V A
    wardSign m W.ordinary = W.ordinary ∧ wardSign m W.left = W.left ∧
      wardSign m W.right = W.right ∧ wardSign m W.mixed = W.mixed := by
  intro W
  have hsub (X : Alg m) (hX : wardSign m X = X) :
      wardSign m (substitute X) = substitute X := by
    have h := wardSign_map shiftGen X
    change _ = substitute (wardSign m X) at h
    rwa [hX] at h
  simp only [W, packet7C3IntegrateMarks, wardSign_partialWick, map_mul, map_add, wardSign_exp V hV,
    hsub _ h₁, hsub _ h₂, hsub _ h₁₂, and_self]

private theorem wardSign_marks {m : ℕ} (W : Packet7C3MarkedWeight m)
    (h₀ : wardSign m W.ordinary = W.ordinary)
    (h₁ : wardSign m W.left = W.left) (h₂ : wardSign m W.right = W.right)
    (h₁₂ : wardSign m W.mixed = W.mixed) :
    wardSign m W.normalizedMarks.1 = W.normalizedMarks.1 ∧
      wardSign m W.normalizedMarks.2.1 = W.normalizedMarks.2.1 ∧
      wardSign m W.normalizedMarks.2.2 = W.normalizedMarks.2.2 := by
  simp only [Packet7C3MarkedWeight.normalizedMarks, Packet7C3MarkedWeight.mixedLog, gmt20NativeLogInsertion,
    map_smul, map_sum, map_pow, map_one, map_sub, map_mul, AlgHom.commutes, h₀, h₁, h₂, h₁₂, and_self]

private theorem wardSign_limit {m : ℕ} (V : ℤ → Alg m)
    (hV : ∀ N, wardSign m (V N) = V N) :
    wardSign m (packet7C3UVMarkLimit V) = packet7C3UVMarkLimit V := by
  simp only [packet7C3UVMarkLimit, map_sum, map_smul, wardSign, torus_basis, Finset.prod_const]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : Even S.card
  · rw [hs.neg_one_pow, one_smul]
  · have h₀ : (fun N => (basis m).coord S (V N)) = fun _ => 0 :=
      funext (fun N => wardSign_even_coord (hV N) S hs)
    rw [h₀, tendsto_const_nhds.limUnder_eq, zero_smul, zero_smul]

private theorem wardSign_nativeStep (P : GMT20Parameters) (c L : ℝ) (k : ℕ) (q : ℂ)
    (V : Alg (irDim c L)) (A : Alg (irDim c L) × Alg (irDim c L) × Alg (irDim c L))
    (hV : wardSign _ V = V) (h₁ : wardSign _ A.1 = A.1)
    (h₂ : wardSign _ A.2.1 = A.2.1) (h₁₂ : wardSign _ A.2.2 = A.2.2) :
    let m := irDim c L
    let R := rescaleEven (m := m) (1+q)⁻¹
    let W := packet7C3IntegrateMarks (P.shellCovariance c L k q)
      (gmt20NativeShellInput P c L q V) (R A.1, R A.2.1, R A.2.2)
    let u := logNormalized W.ordinary
    let B := W.normalizedMarks
    wardSign m u = u ∧ wardSign m B.1 = B.1 ∧
      wardSign m B.2.1 = B.2.1 ∧ wardSign m B.2.2 = B.2.2 := by
  intro m R W u B
  have hU : wardSign m (gmt20NativeShellInput P c L q V) = gmt20NativeShellInput P c L q V := by
    simp only [m, gmt20NativeShellInput, wardSign_rescale, map_sub, hV, wardSign_quadratic]
  have hR (X : Alg m) (hX : wardSign m X = X) : wardSign m (R X) = R X := by
    change wardSign m (rescaleEven (1+q)⁻¹ X) = rescaleEven (1+q)⁻¹ X
    rw [wardSign_rescale, hX]
  have hW := wardSign_integrateMarks (P.shellCovariance c L k q) (gmt20NativeShellInput P c L q V)
    (R A.1, R A.2.1, R A.2.2) hU (hR _ h₁) (hR _ h₂) (hR _ h₁₂)
  exact ⟨wardSign_log _ hW.1, wardSign_marks W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2⟩

private theorem wardSign_start_of_uvWeight {m : ℕ} (W : ℤ → Packet7C3MarkedWeight m)
    (hW : ∀ N, wardSign m (W N).ordinary = (W N).ordinary ∧
      wardSign m (W N).left = (W N).left ∧ wardSign m (W N).right = (W N).right ∧
      wardSign m (W N).mixed = (W N).mixed)
    (u : Alg m) (B : Alg m × Alg m × Alg m)
    (hu : u = packet7C3UVMarkLimit (fun N => logNormalized (W N).ordinary))
    (hB : B = (packet7C3UVMarkLimit (fun N => (W N).normalizedMarks.1),
      packet7C3UVMarkLimit (fun N => (W N).normalizedMarks.2.1),
      packet7C3UVMarkLimit (fun N => (W N).normalizedMarks.2.2))) :
    wardSign m u = u ∧ wardSign m B.1 = B.1 ∧
      wardSign m B.2.1 = B.2.1 ∧ wardSign m B.2.2 = B.2.2 := by
  have hm (N : ℤ) := wardSign_marks (W N) (hW N).1 (hW N).2.1 (hW N).2.2.1 (hW N).2.2.2
  rw [hu, hB]
  exact ⟨wardSign_limit _ (fun N => wardSign_log _ (hW N).1),
    wardSign_limit _ (fun N => (hm N).1), wardSign_limit _ (fun N => (hm N).2.1),
    wardSign_limit _ (fun N => (hm N).2.2)⟩

private theorem wardSign_restart_eq_uvWeight
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    gmt20NativeUVRestart (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g L =
      packet7C3UVMarkLimit (fun N =>
        logNormalized (packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂).ordinary) := by
  simp only [gmt20NativeUVRestart, packet7C3UVMarkLimit, Module.Basis.coord_apply, packet7C3WardUVWeight]

private theorem wardSign_actualStart
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let m := irDim c L
    let u := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
    let B := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂ 0
    wardSign m u = u ∧ wardSign m B.1 = B.1 ∧
      wardSign m B.2.1 = B.2.1 ∧ wardSign m B.2.2 = B.2.2 := by
  intro P c m u B
  exact wardSign_start_of_uvWeight (fun N => packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂)
    (fun N => wardSign_uvWeight G g L N ω₁ ω₂ a₁ a₂) u B
    (wardSign_restart_eq_uvWeight G g L ω₁ ω₂ a₁ a₂) rfl

private theorem wardSign_actualStep
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (k : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let m := irDim c L
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    wardSign m (V k L) = V k L → wardSign m (A k).1 = (A k).1 →
      wardSign m (A k).2.1 = (A k).2.1 → wardSign m (A k).2.2 = (A k).2.2 →
      wardSign m (V (k+1) L) = V (k+1) L ∧ wardSign m (A (k+1)).1 = (A (k+1)).1 ∧
        wardSign m (A (k+1)).2.1 = (A (k+1)).2.1 ∧ wardSign m (A (k+1)).2.2 = (A (k+1)).2.2 := by
  intro P c m V A hV h₁ h₂ h₁₂
  let q := P.scalarRatio (limitLocalValues c (V k))
  let R := rescaleEven (m := m) (1+q)⁻¹
  let W := packet7C3IntegrateMarks (P.shellCovariance c L k q) (gmt20NativeShellInput P c L q (V k L))
    (R (A k).1, R (A k).2.1, R (A k).2.2)
  let u := logNormalized W.ordinary
  let B := W.normalizedMarks
  have hV₁ : V (k+1) L = u := rfl
  have hA₁ : A (k+1) = B := rfl
  rw [hV₁, hA₁]
  exact wardSign_nativeStep P c L k q (V k L) (A k) hV h₁ h₂ h₁₂

/-- The ordinary input and all three marked inputs on the actual absorbed
history have no odd exterior coordinates at any stop. The two labels can
have either chirality. -/
theorem packet7C3WardEvenIncomings
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    ∀ S : Finset (Fin (4 * irDim c L)), ¬ Even S.card →
      (basis _).repr (V j L - K) S = 0 ∧ (basis _).repr (A j).1 S = 0 ∧
      (basis _).repr (A j).2.1 S = 0 ∧ (basis _).repr (A j).2.2 S = 0 := by
  intro P c V z K A
  let m := irDim c L
  have hNat (k : ℕ) : wardSign m (V k L) = V k L ∧ wardSign m (A k).1 = (A k).1 ∧
      wardSign m (A k).2.1 = (A k).2.1 ∧ wardSign m (A k).2.2 = (A k).2.2 := by
    induction k with
    | zero => exact wardSign_actualStart G g L ω₁ ω₂ a₁ a₂
    | succ k ih => exact wardSign_actualStep G g L ω₁ ω₂ a₁ a₂ k ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  obtain ⟨hV, h₁, h₂, h₁₂⟩ := hNat j
  have hVK : wardSign m (V j L - K) = V j L - K := by
    rw [map_sub, hV]
    exact congrArg (V j L - ·) (wardSign_quadratic _ _ _ _)
  exact fun S hS => ⟨wardSign_even_coord hVK S hS, wardSign_even_coord h₁ S hS,
    wardSign_even_coord h₂ S hS, wardSign_even_coord h₁₂ S hS⟩

end TiltedIsing.Impl.Reference
