-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeEnvelope
import Mathlib.Tactic

/-!
# Unpinned covariant kernels and pinned norms

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Kernels retain all their
positions. Fixing a position is used only when measuring a kernel. In
particular an anchored action on a test is not the carrier below.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Character of a lattice translation, with momentum in physical units. -/
@[expose] noncomputable def renormalizedLatticeCharacter (k : ℝ × ℝ)
    (a : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * (sourceMomentumDot k (rgIntegerDisplacement a) : ℂ))

@[simp] theorem renormalizedLatticeCharacter_norm (k : ℝ × ℝ) (a : ℤ × ℤ) :
    ‖renormalizedLatticeCharacter k a‖ = 1 := by
  simp [renormalizedLatticeCharacter, Complex.norm_exp]

/-- Multiplication adds the total momenta, before any absolute values. -/
theorem renormalizedLatticeCharacter_add_momentum (k l : ℝ × ℝ) (a : ℤ × ℤ) :
    renormalizedLatticeCharacter (k + l) a =
      renormalizedLatticeCharacter k a * renormalizedLatticeCharacter l a := by
  simp only [renormalizedLatticeCharacter, sourceMomentumDot, Prod.fst_add, Prod.snd_add,
    add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Full position kernel with its translation law. There is no distinguished
endpoint, delta at an anchor, or bound among the representation data. -/
structure RenormalizedCovariantKernel (n : ℕ) (momentum : ℝ × ℝ) where
  value : (Fin n → ℤ × ℤ) → ℂ
  translate : ∀ x a, value (fun i => x i + a) =
    value x * renormalizedLatticeCharacter momentum a

/-- The initial physical kernel belongs to the unpinned carrier, by its
already derived Fermi decomposition. No flavor premise is introduced. -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.covariantKernel
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ) (α : Fin n → Fin 4) :
    RenormalizedCovariantKernel n
      (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i)))) where
  value := W.kernel n α
  translate := W.kernel_translate n α

/-- Moduli are invariant although the kernel itself need not be. -/
theorem RenormalizedCovariantKernel.norm_translate {n : ℕ} {k : ℝ × ℝ}
    (K : RenormalizedCovariantKernel n k) (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ) :
    ‖K.value (fun i => x i + a)‖ = ‖K.value x‖ := by
  rw [K.translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]

/-- Constant factors include the normalization ratios and factorials. -/
@[expose] noncomputable def RenormalizedCovariantKernel.const_mul
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel n k) (c : ℂ) :
    RenormalizedCovariantKernel n k where
  value x := c * K.value x
  translate x a := by rw [K.translate]; ring

/-- Kernel products retain the sum of their characters. -/
@[expose] noncomputable def RenormalizedCovariantKernel.mul
    {n : ℕ} {k l : ℝ × ℝ} (K : RenormalizedCovariantKernel n k)
    (L : RenormalizedCovariantKernel n l) : RenormalizedCovariantKernel n (k + l) where
  value x := K.value x * L.value x
  translate x a := by
    rw [K.translate, L.translate, renormalizedLatticeCharacter_add_momentum]
    ring

/-- Slot selection acts on the full kernel and commutes with translation. -/
@[expose] def RenormalizedCovariantKernel.comap
    {n m : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel n k)
    (slots : Fin n → Fin m) : RenormalizedCovariantKernel m k where
  value x := K.value (x ∘ slots)
  translate x a := K.translate (x ∘ slots) a

/-- Pointwise series preserve covariance. Absolute summability is a
separate obligation of the norm certificate, not representation data. -/
@[expose] noncomputable def RenormalizedCovariantKernel.tsum
    {I : Type*} {n : ℕ} {k : ℝ × ℝ} (K : I → RenormalizedCovariantKernel n k) :
    RenormalizedCovariantKernel n k where
  value x := ∑' i, (K i).value x
  translate x a := by simp_rw [(K _).translate]; exact tsum_mul_right

/-- Interpolation integration also acts on unpinned kernels. -/
@[expose] noncomputable def RenormalizedCovariantKernel.integral
    {T : Type*} [MeasurableSpace T] {n : ℕ} {k : ℝ × ℝ}
    (μ : Measure T) (K : T → RenormalizedCovariantKernel n k) :
    RenormalizedCovariantKernel n k where
  value x := ∫ t, (K t).value x ∂μ
  translate x a := by simp_rw [(K _).translate]; exact integral_mul_const _ _

/-- Summation over internal positions preserves covariance by changing
all internal positions by the same translation. This is the algebraic
contraction step; no pin is inserted into its input or its output. -/
@[expose] noncomputable def renormalizedCovariantKernel_contract
    {n m : ℕ} (k : ℝ × ℝ)
    (J : (Fin n → ℤ × ℤ) → (Fin m → ℤ × ℤ) → ℂ)
    (hJ : ∀ x y a, J (fun i => x i + a) (fun i => y i + a) =
      J x y * renormalizedLatticeCharacter k a) : RenormalizedCovariantKernel n k where
  value x := ∑' y, J x y
  translate x a := by
    let e := Equiv.addRight (fun _ : Fin m => a)
    calc
      _ = ∑' y : Fin m → ℤ × ℤ, J (fun i => x i + a) (fun i => y i + a) :=
        (e.tsum_eq _).symm
      _ = _ := by simp_rw [hJ]; exact tsum_mul_right

/-- Weighted relative spatial mass at an arbitrary external position.
The anchor occurs only in the argument of the norm. -/
@[expose] noncomputable def RenormalizedCovariantKernel.anchorMass
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (weight : RGAnchoredPositionTuple n → ℝ) (a : ℤ × ℤ) : ENNReal :=
  ∑' z : RGAnchoredPositionTuple n, ENNReal.ofReal (‖K.value (fun i => z.1 i + a)‖ * weight z)

/-- The pinned norm in eq. (5.13) [`eq:infrared-endpoint-norm`], with any relative spatial weight.
It takes extended nonnegative values, so a divergent spatial sum is never
assigned a finite norm. The envelope below proves finiteness. -/
@[expose] noncomputable def RenormalizedCovariantKernel.pinnedNorm
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (weight : RGAnchoredPositionTuple n → ℝ) : ENNReal := ⨆ a, K.anchorMass weight a

/-- Every anchor gives exactly the same weighted relative mass. -/
theorem RenormalizedCovariantKernel.anchorMass_eq_zero
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (weight : RGAnchoredPositionTuple n → ℝ) (a : ℤ × ℤ) :
    K.anchorMass weight a = K.anchorMass weight 0 := by
  simp only [anchorMass, K.norm_translate, add_zero]

/-- The supremum is attained at every anchor, with no constant loss. -/
theorem RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (weight : RGAnchoredPositionTuple n → ℝ) (a : ℤ × ℤ) :
    K.pinnedNorm weight = K.anchorMass weight a := by
  simp only [pinnedNorm, K.anchorMass_eq_zero, iSup_const]

/-- A certificate bounds the norm of the full covariant kernel. It does
not identify a pinned functional with an unpinned kernel. Summability is
retained explicitly, since a divergent real tsum cannot certify a norm. -/
structure RenormalizedCovariantKernelEnvelope {n : ℕ} {k : ℝ × ℝ}
    (K : RenormalizedCovariantKernel (n + 1) k)
    (weight : RGAnchoredPositionTuple n → ℝ) (mass : ℝ) where
  weight_nonneg : ∀ z, 0 ≤ weight z
  summable : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value z.1‖ * weight z)
  mass_le : (∑' z : RGAnchoredPositionTuple n, ‖K.value z.1‖ * weight z) ≤ mass

/-- A certificate gives both absolute relative convergence at every
anchor and the stated pinned-norm inequality. -/
theorem RenormalizedCovariantKernelEnvelope.bound
    {n : ℕ} {k : ℝ × ℝ} {K : RenormalizedCovariantKernel (n + 1) k}
    {weight : RGAnchoredPositionTuple n → ℝ} {mass : ℝ}
    (h : RenormalizedCovariantKernelEnvelope K weight mass) (a : ℤ × ℤ) :
    Summable (fun z : RGAnchoredPositionTuple n =>
      ‖K.value (fun i => z.1 i + a)‖ * weight z) ∧ K.pinnedNorm weight ≤ ENNReal.ofReal mass := by
  constructor
  · simpa only [K.norm_translate] using h.summable
  · rw [K.pinnedNorm_eq_anchorMass weight 0]
    simp only [RenormalizedCovariantKernel.anchorMass, add_zero]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (norm_nonneg _) (h.weight_nonneg x)) h.summable]
    exact ENNReal.ofReal_le_ofReal h.mass_le

/-- The initial physical kernel has its actual polynomial-moment norm
certificate. The unpinned representation is unchanged by this estimate. -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.covariantKernelEnvelope
    (W : RenormalizedQuasiparticleInteraction) (n r : ℕ)
    (α : Fin (n + 1) → Fin 4) :
    RenormalizedCovariantKernelEnvelope (W.covariantKernel (n + 1) α)
      (fun x => (1 + rgAnchoredTupleLength x) ^ r)
      (∑' x : RGAnchoredPositionTuple n,
        ‖W.lattice.coefficient (n + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ r) where
  weight_nonneg x := by
    have hx : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
    positivity
  summable := W.kernel_moment_summable n α r
  mass_le := by
    simp only [RenormalizedQuasiparticleInteraction.covariantKernel, W.kernel_norm]
    exact le_rfl

/-- The character of a finite tensor product is the product of the child
characters. -/
theorem renormalizedLatticeCharacter_sum {I : Type*} [Fintype I]
    (k : I → ℝ × ℝ) (a : ℤ × ℤ) :
    renormalizedLatticeCharacter (∑ i, k i) a =
      ∏ i, renormalizedLatticeCharacter (k i) a := by
  classical
  have he (s : Finset I) : renormalizedLatticeCharacter (∑ i ∈ s, k i) a =
      ∏ i ∈ s, renormalizedLatticeCharacter (k i) a := by
    induction s using Finset.induction_on with
    | empty => simp [renormalizedLatticeCharacter, sourceMomentumDot]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Finset.prod_insert hi,
        renormalizedLatticeCharacter_add_momentum, ih]
  exact he Finset.univ

/-- Plain tensor multiplication on full position kernels. The maps
select each child's occurrences; no child endpoint is pinned. -/
@[expose] noncomputable def renormalizedCovariantKernel_tensor
    {I : Type*} [Fintype I] {n : ℕ} (degree : I → ℕ) (k : I → ℝ × ℝ)
    (K : (i : I) → RenormalizedCovariantKernel (degree i) (k i))
    (slots : (i : I) → Fin (degree i) → Fin n) :
    RenormalizedCovariantKernel n (∑ i, k i) where
  value x := ∏ i, (K i).value (x ∘ slots i)
  translate x a := by
    simp only [Function.comp_def, (K _).translate,
      Finset.prod_mul_distrib, renormalizedLatticeCharacter_sum]

/-- Parameter derivatives are still unpinned covariant kernels: their
character is independent of the history parameter. -/
theorem renormalizedCovariantKernel_iteratedFDeriv_translate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℝ × ℝ} (K : E → RenormalizedCovariantKernel n k)
    (hs : ∀ x, ContDiff ℝ ∞ (fun z => (K z).value x))
    (d : ℕ) (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ) (z : E) :
    iteratedFDeriv ℝ d (fun z => (K z).value (fun i => x i + a)) z =
      renormalizedLatticeCharacter k a •
        iteratedFDeriv ℝ d (fun z => (K z).value x) z := by
  have he : (fun z => (K z).value (fun i => x i + a)) =
      fun z => renormalizedLatticeCharacter k a • (K z).value x := by
    funext z
    rw [(K z).translate]
    simp [mul_comm]
  rw [he]
  exact iteratedFDeriv_const_smul_apply' ((hs x).of_le (by simp)).contDiffAt

/-- A jet certificate measures full parameter-dependent covariant kernels.
The only spatial sums in its fields are relative sums at zero. -/
structure RenormalizedCovariantKernelJetEnvelope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {k : ℝ × ℝ}
    (K : E → RenormalizedCovariantKernel (n + 1) k)
    (weight : ℕ → RGAnchoredPositionTuple n → ℝ) (mass : ℕ → ℝ) where
  smooth : ∀ x, ContDiff ℝ ∞ (fun z => (K z).value x)
  weight_nonneg : ∀ d x, 0 ≤ weight d x
  summable : ∀ d z, Summable (fun x : RGAnchoredPositionTuple n =>
    ‖iteratedFDeriv ℝ d (fun z => (K z).value x.1) z‖ * weight d x)
  mass_le : ∀ d z, (∑' x : RGAnchoredPositionTuple n,
    ‖iteratedFDeriv ℝ d (fun z => (K z).value x.1) z‖ * weight d x) ≤ mass d

/-- Unit characters preserve all jet moduli, before their relative sum. -/
theorem RenormalizedCovariantKernelJetEnvelope.jet_norm_translate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℝ × ℝ} {K : E → RenormalizedCovariantKernel (n + 1) k}
    {weight : ℕ → RGAnchoredPositionTuple n → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedCovariantKernelJetEnvelope K weight mass)
    (d : ℕ) (x : Fin (n + 1) → ℤ × ℤ) (a : ℤ × ℤ) (z : E) :
    ‖iteratedFDeriv ℝ d (fun z => (K z).value (fun i => x i + a)) z‖ =
      ‖iteratedFDeriv ℝ d (fun z => (K z).value x) z‖ := by
  rw [renormalizedCovariantKernel_iteratedFDeriv_translate K h.smooth,
    norm_smul, renormalizedLatticeCharacter_norm, one_mul]

/-- The jet norm is bounded uniformly in the chosen external anchor.
This is a norm conclusion about unpinned kernels, not a representation
identity for a pinned child action. -/
theorem RenormalizedCovariantKernelJetEnvelope.bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℝ × ℝ} {K : E → RenormalizedCovariantKernel (n + 1) k}
    {weight : ℕ → RGAnchoredPositionTuple n → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedCovariantKernelJetEnvelope K weight mass) (d : ℕ) (z : E) :
    (∀ a : ℤ × ℤ, Summable (fun x : RGAnchoredPositionTuple n =>
      ‖iteratedFDeriv ℝ d (fun z => (K z).value (fun i => x.1 i + a)) z‖ *
        weight d x)) ∧
    (⨆ a : ℤ × ℤ, ∑' x : RGAnchoredPositionTuple n,
      ‖iteratedFDeriv ℝ d (fun z => (K z).value (fun i => x.1 i + a)) z‖ *
        weight d x) ≤ mass d := by
  constructor
  · intro a
    simpa only [h.jet_norm_translate] using h.summable d z
  · simp only [h.jet_norm_translate, ciSup_const]
    exact h.mass_le d z

/-- The actual flavor-diagonal shell contraction is translation invariant
on its complete continuous occurrence tuple. -/
theorem renormalizedVertexCovariance_translate
    (H : RenormalizedPrescribedHistory) (h : ℕ) {q n : ℕ}
    (black white : Fin q → Fin 2) (x : RenormalizedPositions (q + q + n))
    (a : ℝ × ℝ) :
    renormalizedVertexCovariance H h black white (fun i => x i + a) =
      renormalizedVertexCovariance H h black white x := by
  funext i j
  simp only [renormalizedVertexCovariance, add_sub_add_right_eq_sub]

/-- The whole signed Gaussian cumulant inherits translation invariance,
prior to the BBF absolute estimate. -/
theorem renormalizedVertexCumulant_translate
    (H : RenormalizedPrescribedHistory) (h s q n : ℕ)
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (black white : Fin q → Fin 2) (x : RenormalizedPositions (q + q + n))
    (shift : ℝ × ℝ) :
    renormalizedVertexCumulant a
      (renormalizedVertexCovariance H h black white (fun i => x i + shift)) =
    renormalizedVertexCumulant a (renormalizedVertexCovariance H h black white x) := by
  rw [renormalizedVertexCovariance_translate]

set_option pp.fullNames true

end TiltedIsing.Impl.RG
