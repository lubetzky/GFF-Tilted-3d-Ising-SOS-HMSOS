-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredLocalizationClassification
import Mathlib.Tactic

/-!
# Physical quasi-particle kernels and their momentum carrier

§5.4.1 [`sec:infrared-scales`]. A lattice-translation-invariant interaction is first
multiplied by the Fermi phases. Its full position kernel is covariant,
not invariant, under translations. The Fourier transform has the usual
reciprocal-lattice total-momentum constraint. Its reduced coefficient is
a function on that constraint, with each quasi-particle slot restricted
to the prescribed momentum neighborhood. An anchored Fourier coefficient
alone does not include this constraint.

No flavor-conservation condition is imposed on the lattice kernel.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

private theorem pair_eta (α : Fin 2 → Fin 4) : ![α 0, α 1] = α := by
  funext i
  fin_cases i <;> rfl

/-- Flavor of a label in the source pair order (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def infraredLabelFlavor (a : Fin 4) : Fin 2 := ⟨a.val / 2, by omega⟩

/-- Black fields carry the positive Fermi phase, white fields the negative
phase (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def infraredSignedMomentum (a : Fin 4) (k : ℝ × ℝ) : ℝ × ℝ :=
  if a.val % 2 = 0 then k else -k

/-- The actual signed physical momenta after the Fermi decomposition.
The quasi-particle momenta in this definition are unsigned: a white slot
contributes minus its physical momentum (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def infraredPhysicalMomenta {n : ℕ} (p : Fin 2 → ℝ × ℝ)
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) : Fin n → ℝ × ℝ :=
  fun i => infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i)) + q i)

/-- Reciprocal lattice in the source's physical momentum units. -/
@[expose] def InfraredReciprocalMomentum (k : ℝ × ℝ) : Prop :=
  ∃ m n : ℤ, k = (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))

/-- Physical class of effective interactions (§5.4.1 [`sec:infrared-scales`]). The data are
a balanced translation-invariant lattice interaction with summable moments,
and the two separated Fermi neighborhoods. In particular there is no
assumption excluding cross-flavor lattice coefficients. -/
structure RenormalizedQuasiparticleInteraction where
  lattice : RGTranslationInvariantOrderedKernel
  balanced : ∀ n (α : Fin n → Fin 4), ¬ InfraredBalancedLabels α →
    ∀ x, lattice.coefficient n α x = 0
  fermiPoint : Fin 2 → ℝ × ℝ
  radius : ℝ
  radius_pos : 0 < radius
  separated : ∀ ω ω', ω ≠ ω' →
    2 * radius < momentumTorusDistance (fermiPoint ω) (fermiPoint ω')

/-- The full, unanchored Fermi-phase factor (§5.4.1 [`sec:infrared-scales`]).
Keeping the unanchored positions is essential for its translation law. -/
@[expose] noncomputable def infraredFermiPhase {n : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, sourceMomentumDot
    (infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i))))
      (rgIntegerDisplacement (x i))) : ℂ))

/-- Actual position kernel after the Fermi decomposition, without dropping
the center-coordinate phase (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.kernel
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) : ℂ :=
  W.lattice.coefficient n α x * infraredFermiPhase W.fermiPoint α x

/-- Fermi phases have modulus one, on every position tuple. -/
theorem infraredFermiPhase_norm {n : ℕ} (p : Fin 2 → ℝ × ℝ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    ‖infraredFermiPhase p α x‖ = 1 := by
  simp [infraredFermiPhase, Complex.norm_exp]

/-- The decomposition preserves every spatial moment, without a degree
or range constant (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem RenormalizedQuasiparticleInteraction.kernel_norm
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    ‖W.kernel n α x‖ = ‖W.lattice.coefficient n α x‖ := by
  simp [kernel, norm_mul, infraredFermiPhase_norm]

/-- All anchored weighted moments survive the physical decomposition. -/
theorem RenormalizedQuasiparticleInteraction.kernel_moment_summable
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (r : ℕ) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      ‖W.kernel (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ r) := by
  simpa only [W.kernel_norm] using W.lattice.moment_summable k α r

/-- The full phase transforms by the total Fermi momentum character.
In particular the decomposed kernel must not simply be declared
translation invariant in every flavor sector (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredFermiPhase_translate {n : ℕ} (p : Fin 2 → ℝ × ℝ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ) :
    infraredFermiPhase p α (fun i => x i + a) =
      infraredFermiPhase p α x *
        Complex.exp (Complex.I * ((sourceMomentumDot
          (∑ i, infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i))))
          (rgIntegerDisplacement a)) : ℂ)) := by
  have hd (k : ℝ × ℝ) (z : ℤ × ℤ) :
      sourceMomentumDot k (rgIntegerDisplacement (z + a)) =
        sourceMomentumDot k (rgIntegerDisplacement z) +
          sourceMomentumDot k (rgIntegerDisplacement a) := by
    simp [sourceMomentumDot, rgIntegerDisplacement, mul_add]
    ring
  have hs (v : Fin n → ℝ × ℝ) :
      sourceMomentumDot (∑ i, v i) (rgIntegerDisplacement a) =
        ∑ i, sourceMomentumDot (v i) (rgIntegerDisplacement a) := by
    simp [sourceMomentumDot, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul,
      Finset.sum_add_distrib]
  simp only [infraredFermiPhase, hd, Finset.sum_add_distrib, hs,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  push_cast
  rfl

/-- Translation covariance is derived from the actual lattice kernel,
not assumed as a statement about a detached momentum coefficient. -/
theorem RenormalizedQuasiparticleInteraction.kernel_translate
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ) :
    W.kernel n α (fun i => x i + a) = W.kernel n α x *
      Complex.exp (Complex.I * ((sourceMomentumDot
        (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i))))
        (rgIntegerDisplacement a)) : ℂ)) := by
  rw [kernel, W.lattice.translation_invariant, infraredFermiPhase_translate]
  simp only [kernel, mul_assoc]

/-- External momenta of the physical Fourier interaction (§5.4.1 [`sec:infrared-scales`]). Fourier transformation of a translation-invariant interaction
retains total physical momentum modulo the reciprocal lattice. This is
part of the Fourier carrier, not a flavor restriction on the interaction.
Each field slot lies in its quasi-particle neighborhood. -/
structure RenormalizedPhysicalMomenta (W : RenormalizedQuasiparticleInteraction)
    {n : ℕ} (α : Fin n → Fin 4) where
  quasi : Fin n → ℝ × ℝ
  low : ∀ i, momentumNorm (quasi i) ≤ W.radius
  conservation : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta W.fermiPoint α quasi i)

/-- The reduced Fourier amplitude on its physical carrier. The global
conservation factor is represented by the carrier; the absolutely
convergent relative-coordinate sum gives its coefficient (§5.4.1 [`sec:infrared-scales`]).
There is no extension by arbitrary values outside the carrier. -/
@[expose] noncomputable def RenormalizedQuasiparticleInteraction.fourier
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : RenormalizedPhysicalMomenta W α) : ℂ :=
  rgOrderedKernelFourier W.lattice k α (infraredPhysicalMomenta W.fermiPoint α q.quasi)

/-- The physical Fourier coefficient is an absolutely convergent series. -/
theorem RenormalizedQuasiparticleInteraction.fourier_summable
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : RenormalizedPhysicalMomenta W α) :
    Summable (fun x : RGAnchoredPositionTuple k => W.lattice.coefficient (k + 1) α x.1 *
      rgOrderedKernelFourierPhase (infraredPhysicalMomenta W.fermiPoint α q.quasi) x) :=
  rgOrderedKernelFourier_summable W.lattice k α _

/-- The geometric exclusion underlying the empty quadratic sector. -/
theorem infraredSeparated_not_reciprocal
    (p : Fin 2 → ℝ × ℝ) (ρ : ℝ)
    (hsep : ∀ ω ω', ω ≠ ω' → 2 * ρ < momentumTorusDistance (p ω) (p ω'))
    (ω ω' : Fin 2) (hne : ω ≠ ω') (q r : ℝ × ℝ)
    (hq : momentumNorm q ≤ ρ) (hr : momentumNorm r ≤ ρ) :
    ¬ InfraredReciprocalMomentum (p ω - p ω' + q - r) := by
  rintro ⟨m, n, hmn⟩
  have hdist : momentumTorusDistance (p ω) (p ω') ≤ momentumNorm (r - q) := by
    unfold momentumTorusDistance
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro t ⟨i, j, rfl⟩
      exact momentumNorm_nonneg _
    · refine ⟨m, n, ?_⟩
      congr 1
      have hx := congrArg Prod.fst hmn
      have hy := congrArg Prod.snd hmn
      ext <;> dsimp at * <;> linarith
  have hnorm := infraredMomentumNorm_sub_le r q
  have hs := hsep ω ω' hne
  linarith

/-- Every balanced quadratic in the physical class has equal flavors.
This is a theorem about the interaction's actual momentum carrier; no
flavor-conservation property of its lattice coefficients is assumed. -/
theorem RenormalizedPhysicalMomenta.quadratic_sameFlavor
    {W : RenormalizedQuasiparticleInteraction} {α : Fin 2 → Fin 4}
    (q : RenormalizedPhysicalMomenta W α) (hb : InfraredBalancedLabels α) :
    infraredLabelFlavor (α 0) = infraredLabelFlavor (α 1) := by
  have hc := infraredBalancedLabels_quadratic (α 0) (α 1)
    (by simpa only [pair_eta α] using hb)
  have hcons := q.conservation
  have h0 := q.low 0
  have h1 := q.low 1
  generalize ha : α 0 = a at *
  generalize hb' : α 1 = b at *
  fin_cases a <;> fin_cases b <;>
    norm_num [infraredLabelFlavor] at *
  all_goals
    simp only [Fin.sum_univ_two, infraredPhysicalMomenta, ha, hb',
      infraredSignedMomentum, Fin.reduceFinMk, Fin.isValue, Fin.val_zero,
      Fin.val_one, Nat.zero_mod, Nat.one_mod, Nat.reduceMod, reduceIte,
      infraredLabelFlavor] at hcons
    norm_num at hcons
  · apply False.elim
    apply infraredSeparated_not_reciprocal W.fermiPoint W.radius W.separated
      0 1 (by decide) (q.quasi 0) (q.quasi 1) h0 h1
    convert hcons using 1 <;> ext <;> simp <;> ring
  · apply False.elim
    apply infraredSeparated_not_reciprocal W.fermiPoint W.radius W.separated
      1 0 (by decide) (q.quasi 1) (q.quasi 0) h1 h0
    convert hcons using 1 <;> ext <;> simp <;> ring
  · apply False.elim
    apply infraredSeparated_not_reciprocal W.fermiPoint W.radius W.separated
      1 0 (by decide) (q.quasi 0) (q.quasi 1) h0 h1
    convert hcons using 1 <;> ext <;> simp <;> ring
  · apply False.elim
    apply infraredSeparated_not_reciprocal W.fermiPoint W.radius W.separated
      0 1 (by decide) (q.quasi 1) (q.quasi 0) h1 h0
    convert hcons using 1 <;> ext <;> simp <;> ring

/-- The balanced cross-flavor quadratic sector is empty for every physical
interaction, including ones with nonzero cross-flavor lattice coefficients
(§5.4.1 [`sec:infrared-scales`]). Consequently it has no constant or linear local part. -/
theorem RenormalizedQuasiparticleInteraction.crossFlavor_isEmpty
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1)) :
    IsEmpty (RenormalizedPhysicalMomenta W α) :=
  ⟨fun q => hne (q.quadratic_sameFlavor hb)⟩

/-- On the physical carrier the quadratic local exterior word is precisely
a same-flavor density, up to its ordering sign. This connects the physical
interaction to the exterior classification of §5.4.1 [`sec:infrared-scales`]. -/
theorem RenormalizedQuasiparticleInteraction.quadratic_localWord
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α) (q : RenormalizedPhysicalMomenta W α) :
    ∃ (ω : Fin 2) (c : ℂ), infraredLocalWord α = c • Grassmann.pair ω ω := by
  have hf := congrArg Fin.val (q.quadratic_sameFlavor hb)
  have hc := infraredBalancedLabels_quadratic (α 0) (α 1)
    (by simpa only [pair_eta α] using hb)
  simpa only [pair_eta] using
    infraredLocalWord_quadratic_unique (α 0) (α 1) hc hf

end TiltedIsing.Impl.RG
