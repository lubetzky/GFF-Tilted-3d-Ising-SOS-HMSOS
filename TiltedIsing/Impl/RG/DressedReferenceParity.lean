-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AbsorbedDensity
public import TiltedIsing.Impl.Grassmann.Even
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Evenness of the operations in the absorbed reference recursion -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

open Reference Reference.TwoBlock Reference.GMT20Parameters Grassmann

/-- The evenness test on the two-block algebra, expressed by negating all generators. -/
def Packet9ReferenceEven {m : ℕ} (X : Alg m) : Prop := parityMap (Gen m) X = X

private theorem fixed_commute (n : ℕ) (hn : Even n) :
    ∀ X Y : ExteriorAlgebra ℂ (Fin n → ℂ), parityMap _ X = X → Commute X Y := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul]
  intro X Y hX
  exact ((grassmannEven_iff_parityMap X).mpr hX).commute Y

/-- Even elements commute in the exterior algebra. -/
theorem Packet9ReferenceEven.commute {m : ℕ} {X : Alg m}
    (hX : Packet9ReferenceEven X) (Y : Alg m) : Commute X Y :=
  fixed_commute (4 * m) ((show Even (4 : ℕ) by decide).mul_right m) X Y hX

/-- Products of even exterior elements are even. -/
protected theorem Packet9ReferenceEven.mul {m : ℕ} {X Y : Alg m}
    (hX : Packet9ReferenceEven X) (hY : Packet9ReferenceEven Y) :
    Packet9ReferenceEven (X * Y) := by
  unfold Packet9ReferenceEven at *
  rw [map_mul, hX, hY]

private theorem even_sub {m : ℕ} {X Y : Alg m}
    (hX : Packet9ReferenceEven X) (hY : Packet9ReferenceEven Y) :
    Packet9ReferenceEven (X - Y) := by
  unfold Packet9ReferenceEven at *
  rw [map_sub, hX, hY]

private theorem scalar_even {m : ℕ} (c : ℂ) :
    Packet9ReferenceEven (algebraMap ℂ (Alg m) c) :=
  (parityMap (Gen m)).commutes c

private theorem parity_linear_map {m n : ℕ} (f : Gen m →ₗ[ℂ] Gen n) (X : Alg m) :
    parityMap _ (ExteriorAlgebra.map f X) = ExteriorAlgebra.map f (parityMap _ X) := by
  have h : (parityMap (Gen n)).comp (ExteriorAlgebra.map f) =
      (ExteriorAlgebra.map f).comp (parityMap (Gen m)) := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [parityMap]
  exact DFunLike.congr_fun h X

/-- Field substitution preserves evenness. -/
theorem packet9ReferenceSubstitute_even {m : ℕ} {X : Alg m} (hX : Packet9ReferenceEven X) :
    Packet9ReferenceEven (substitute X) := by
  rw [Packet9ReferenceEven, substitute, parity_linear_map, hX]

private theorem restrict_even {b c L : ℝ} {X : Alg (irDim b L)} (hX : Packet9ReferenceEven X) :
    Packet9ReferenceEven (gmt20NativeRestrictModes b c L X) := by
  rw [Packet9ReferenceEven, gmt20NativeRestrictModes, parity_linear_map, hX]

private theorem parity_basis {m : ℕ} (S : Finset (Fin (4 * m))) :
    parityMap (Gen m) (basis m S) = (-1 : ℂ)^S.card • basis m S := by
  rw [basis_eq_ιMulti_self, parityMap_ιMulti]

private theorem map_preserves_even {m : ℕ} (f : Alg m →ₗ[ℂ] Alg m)
    (hf : ∀ S, parityMap _ (f (basis m S)) = (-1 : ℂ)^S.card • f (basis m S))
    {X : Alg m} (hX : Packet9ReferenceEven X) : Packet9ReferenceEven (f X) := by
  have h : (parityMap (Gen m)).toLinearMap.comp f =
      f.comp (parityMap (Gen m)).toLinearMap := by
    apply (basis m).ext
    intro S
    simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, parity_basis, map_smul] using hf S
  change parityMap _ (f X) = f X
  rw [show parityMap _ (f X) = f (parityMap _ X) from DFunLike.congr_fun h X, hX]

/-- The shell field conversion preserves evenness. -/
theorem packet9ReferenceRescale_even {m : ℕ} (c : ℂ) {X : Alg m} (hX : Packet9ReferenceEven X) :
    Packet9ReferenceEven (rescaleEven c X) := by
  apply map_preserves_even _ _ hX
  intro S
  rw [rescaleEven, Module.Basis.constr_basis, map_smul, parity_basis, smul_comm]

/-- Wick integration deletes complete pairs and preserves evenness. -/
theorem packet9ReferenceWick_even {m : ℕ} (cov : Fin m → ℂ) {X : Alg m}
    (hX : Packet9ReferenceEven X) : Packet9ReferenceEven (partialWick cov X) := by
  apply map_preserves_even _ _ hX
  intro S
  simp only [partialWick, Module.Basis.constr_basis]
  split_ifs with hS
  · have he := (gaussianCovarianceFunctional_xiSet cov S).2 hS
    have hcard : (S.filter InPhiBlock).card + (xiSet S).card = S.card :=
      S.card_filter_add_card_filter_not InPhiBlock
    have hpow : (-1 : ℂ)^S.card = (-1 : ℂ)^(S.filter InPhiBlock).card := by
      rw [← hcard, pow_add, he.neg_one_pow, mul_one]
    rw [hpow, map_smul, parity_basis, smul_comm]
  · simp

private theorem phiMode_odd (b L : ℝ) (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    parityMap _ (phiMode b L p n w) = -phiMode b L p n w := by
  classical
  unfold phiMode
  split_ifs
  · simp [phi, gen, parityMap]
  · simp

private theorem localQuadratic_even (b L : ℝ) (ν : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) :
    Packet9ReferenceEven (localQuadratic b L ν grad) := by
  simp [Packet9ReferenceEven, localQuadratic, phiMode_odd]

private theorem uvVertex_even (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) :
    Packet9ReferenceEven
      (gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N) := by
  simp only [Packet9ReferenceEven, gmt20NativeUVVertex, map_smul, map_sum, map_mul]
  refine congrArg (fun V : Alg (irDim (gmt20NativeUVRadius N) L) =>
    ((g : ℂ) / (L : ℂ)^6) • V) ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp [phiMode_odd]

private theorem pointField_odd (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (p : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    parityMap _ (packet7C3PointField G L N p w x) = -packet7C3PointField G L N p w x := by
  simp only [packet7C3PointField, map_smul, map_sum, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp [phiMode_odd]

/-- The finite exponential of an even action is even. -/
theorem packet9ReferenceExpTrunc_even {m : ℕ} {X : Alg m} (hX : Packet9ReferenceEven X) :
    Packet9ReferenceEven (expTrunc X) := by
  unfold Packet9ReferenceEven at hX ⊢
  simp only [expTrunc, map_sum, map_smul, map_pow, hX]

private theorem normalizedLog_even {m : ℕ} {X : Alg m} (hX : Packet9ReferenceEven X) :
    Packet9ReferenceEven (logNormalized X) := by
  unfold Packet9ReferenceEven at hX ⊢
  simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hX]

/-- The inverse polynomial used in the marked logarithm, in the ordinary exterior algebra. -/
noncomputable def packet9ReferenceOrdinaryInverse {m : ℕ} (W : Alg m) : Alg m :=
  let s := scalarPart W
  s⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), (1 - s⁻¹ • W) ^ k

/-- The ordinary inverse polynomial is even on even weights. -/
theorem packet9ReferenceInverse_even {m : ℕ} {W : Alg m} (hW : Packet9ReferenceEven W) :
    Packet9ReferenceEven (packet9ReferenceOrdinaryInverse W) := by
  unfold Packet9ReferenceEven at hW ⊢
  simp only [packet9ReferenceOrdinaryInverse, map_sum, map_smul, map_pow, map_sub, map_one, hW]

private theorem seriesLimit_even {m : ℕ} (X : ℤ → Alg m)
    (hX : ∀ N, Packet9ReferenceEven (X N)) : Packet9ReferenceEven (packet7C3UVMarkLimit X) := by
  classical
  have repr_parity (S : Finset (Fin (4 * m))) (V : Alg m) :
      (basis m).coord S (parityMap _ V) = (-1 : ℂ)^S.card * (basis m).coord S V := by
    have h : ((basis m).coord S).comp (parityMap (Gen m)).toLinearMap =
        (-1 : ℂ)^S.card • (basis m).coord S := by
      apply (basis m).ext
      intro T
      by_cases hST : S = T
      · subst T
        simp [parity_basis]
      · have hTS : T ≠ S := Ne.symm hST
        simp [parity_basis, Module.Basis.coord_apply, hTS]
    exact DFunLike.congr_fun h V
  change parityMap _ (packet7C3UVMarkLimit X) = _
  simp only [packet7C3UVMarkLimit, map_sum, map_smul, parity_basis]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : Even S.card
  · rw [hs.neg_one_pow, one_smul]
  · have hz (N : ℤ) : (basis m).coord S (X N) = 0 := by
      have h := repr_parity S (X N)
      rw [hX N, (Nat.not_even_iff_odd.mp hs).neg_one_pow, neg_one_mul] at h
      exact (CharZero.eq_neg_self_iff.mp h)
    rw [show (fun N : ℤ => (basis m).coord S (X N)) = fun _ => 0 from funext hz,
      tendsto_const_nhds.limUnder_eq, zero_smul, zero_smul]

private theorem weight_uv_even (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) :
    Packet9ReferenceEven
      (gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g L N) :=
  restrict_even (packet9ReferenceWick_even _ (packet9ReferenceExpTrunc_even (packet9ReferenceSubstitute_even (uvVertex_even G g L N))))

/-- Kinetic subtraction and field rescaling preserve ordinary evenness. -/
theorem packet9ReferenceShellInput_even (G : AdaptedInfraredCutoffData) (L : ℝ) (z : ℂ)
    {V : Alg (irDim (packet7InitialRadius G) L)} (hV : Packet9ReferenceEven V) :
    Packet9ReferenceEven (gmt20NativeShellInput (packet7C3Parameters G)
      (packet7InitialRadius G) L z V) := by
  apply packet9ReferenceRescale_even
  exact even_sub hV (localQuadratic_even _ _ _ _)

/-- The ordinary action of the native run is even at every depth. -/
theorem packet9ReferenceOrdinary_even (G : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) :
    Packet9ReferenceEven (packet7C3Ordinary G g j L) := by
  induction j with
  | zero =>
    unfold packet7C3Ordinary gmt20NativePotential gmt20NativeUVRestart
    exact seriesLimit_even _ fun N => normalizedLog_even (weight_uv_even G g L N)
  | succ j ih =>
    rw [packet7C3Ordinary, gmt20NativePotential]
    exact normalizedLog_even (packet9ReferenceWick_even _ (packet9ReferenceExpTrunc_even
      (packet9ReferenceSubstitute_even (packet9ReferenceShellInput_even G L _ ih))))

/-- The ordinary UV weight and both point-insertion weights are even. -/
theorem packet9ReferenceMarkedUV_even (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ)
    (w : ℤˣ) (x : ℝ × ℝ) :
    let W := packet7C3UVMarkedWeight G g L N w x
    Packet9ReferenceEven W.ordinary ∧ Packet9ReferenceEven W.left ∧ Packet9ReferenceEven W.right := by
  have hr (y : ℝ × ℝ) : Packet9ReferenceEven
      (substitute (packet7C3PointField G L N true w y * packet7C3PointField G L N false w y)) := by
    apply packet9ReferenceSubstitute_even
    simp [Packet9ReferenceEven, pointField_odd]
  have hu := packet9ReferenceExpTrunc_even (packet9ReferenceSubstitute_even (uvVertex_even G g L N))
  exact ⟨weight_uv_even G g L N,
    restrict_even (packet9ReferenceWick_even _ (hu.mul (hr x))),
    restrict_even (packet9ReferenceWick_even _ (hu.mul (hr 0)))⟩

private theorem insertion_even {m : ℕ} {W A : Alg m}
    (hW : Packet9ReferenceEven W) (hA : Packet9ReferenceEven A) :
    Packet9ReferenceEven (gmt20NativeLogInsertion W A) :=
  even_sub ((packet9ReferenceInverse_even hW).mul hA) (scalar_even _)

private theorem normalizedPair_even {m : ℕ} (W : Packet7C3MarkedWeight m)
    (h : Packet9ReferenceEven W.ordinary ∧ Packet9ReferenceEven W.left ∧
      Packet9ReferenceEven W.right) :
    Packet9ReferenceEven W.normalizedMarks.1 ∧ Packet9ReferenceEven W.normalizedMarks.2.1 :=
  ⟨insertion_even h.1 h.2.1, insertion_even h.1 h.2.2⟩

/-- The ordinary and singleton coefficients of one integrated weight are even. -/
theorem packet9ReferenceIntegratePair_even {m : ℕ} (cov : Fin m → ℂ) (V : Alg m)
    (A : Alg m × Alg m × Alg m) (hV : Packet9ReferenceEven V)
    (hA : Packet9ReferenceEven A.1) (hB : Packet9ReferenceEven A.2.1) :
    let W := packet7C3IntegrateMarks cov V A
    Packet9ReferenceEven W.ordinary ∧ Packet9ReferenceEven W.left ∧ Packet9ReferenceEven W.right := by
  have hU := packet9ReferenceExpTrunc_even (packet9ReferenceSubstitute_even hV)
  exact ⟨packet9ReferenceWick_even cov hU,
    packet9ReferenceWick_even cov (hU.mul (packet9ReferenceSubstitute_even hA)),
    packet9ReferenceWick_even cov (hU.mul (packet9ReferenceSubstitute_even hB))⟩

private theorem twoMarks_zero_even (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (w : ℤˣ) (x : ℝ × ℝ) :
    let A := packet7C3AbsorbedMarks G g L w x 0
    Packet9ReferenceEven A.1 ∧ Packet9ReferenceEven A.2.1 := by
  simp only [packet7C3AbsorbedMarks]
  have h (N : ℤ) := normalizedPair_even (packet7C3UVMarkedWeight G g L N w x)
    (packet9ReferenceMarkedUV_even G g L N w x)
  constructor
  · apply seriesLimit_even
    intro N
    exact (h N).1
  · apply seriesLimit_even
    intro N
    exact (h N).2

private theorem absorbedPair_even (G : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L))
    (hl : Packet9ReferenceEven A.1) (hr : Packet9ReferenceEven A.2.1) :
    let W := packet7C3AbsorbedWeight G g L j A
    Packet9ReferenceEven W.ordinary ∧ Packet9ReferenceEven W.left ∧ Packet9ReferenceEven W.right := by
  let c := packet7InitialRadius G
  let P := packet7C3Parameters G
  let z := packet7C3KineticRatio G g j
  let b := rescaleEven (m := irDim c L) (1 + z)⁻¹
  have hV := packet9ReferenceShellInput_even G L z (packet9ReferenceOrdinary_even G g L j)
  exact packet9ReferenceIntegratePair_even (P.shellCovariance c L j z)
    (gmt20NativeShellInput P c L z (packet7C3Ordinary G g j L))
    ⟨b A.1, b A.2.1, b A.2.2⟩ hV
    (packet9ReferenceRescale_even _ hl) (packet9ReferenceRescale_even _ hr)

/-- The two carried singleton coefficients commute after the next field
conversion and substitution. Their parity follows from the actual UV start. -/
theorem packet9ReferenceTwoMarks_even (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (w : ℤˣ) (x : ℝ × ℝ) (j : ℕ) :
    let A := packet7C3AbsorbedMarks G g L w x j
    Packet9ReferenceEven A.1 ∧ Packet9ReferenceEven A.2.1 := by
  induction j with
  | zero => exact twoMarks_zero_even G g L w x
  | succ j ih =>
    rw [packet7C3AbsorbedMarks]
    exact normalizedPair_even _ (absorbedPair_even G g L j _ ih.1 ih.2)

end TiltedIsing.Impl.RG
