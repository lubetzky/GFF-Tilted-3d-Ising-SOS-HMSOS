-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormTransport
import Mathlib.Tactic

/-!
# Concrete selected datum norms

 The signed ordered BBF coefficient is the
one used by `JetKernel.oneStepContraction`. Its alternating projection
has no loss in the full jet/position norm.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A nonzero shell pairing has trivial total Fermi character. -/
theorem JetKernelOneStepPairingData.phase {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (t : ℤ × ℤ)
    (l m : JetLeg × (ℤ × ℤ)) (h : g.value l m ≠ 0) :
    renormalizedLatticeCharacter
        (infraredSignedMomentum l.1.1 (p (infraredLabelFlavor l.1.1))) t *
      renormalizedLatticeCharacter
        (infraredSignedMomentum m.1.1 (p (infraredLabelFlavor m.1.1))) t = 1 := by
  rw [← renormalizedLatticeCharacter_add_momentum, g.momentum l m h]
  simp [renormalizedLatticeCharacter, sourceMomentumDot]

/-- Modulus covariance of the actual ordered normalized contraction.
This precedes antisymmetrization and uses only primitive shell laws. -/
theorem JetKernel.oneStepOrderedContraction_norm_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (K : Fin r → JetKernel p)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    ‖jetKernelOneStepNormalizedContraction a g.value
      (fun i => (K i).value (a.words i).length) α (fun i => x i + t)‖ =
    ‖jetKernelOneStepNormalizedContraction a g.value
      (fun i => (K i).value (a.words i).length) α x‖ := by
  let phase : JetLeg → ℂ := fun l => renormalizedLatticeCharacter
    (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t
  have hK (i : Fin r) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :
      (K i).value _ α (fun j => x j + t) =
        (K i).value _ α x * ∏ j, phase (α j) := by
    rw [(K i).translate]
    simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase]
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_translate a heven g.value t phase
    (g.translate t) (g.phase t) _ hK]
  simp only [norm_mul, norm_prod, phase, renormalizedLatticeCharacter_norm,
    Finset.prod_const_one, mul_one]

/-- `a` is one genuine even-word datum with output
degree `n+2`; `K` are concrete carrier inputs; `g` supplies the shell
laws. The actual carrier degree norm is bounded by the actual signed
ordered coefficient mass, with its sole output factorial. No output
bound or norm-identification law is an assumption. -/
theorem JetKernel.oneStepContraction_degreeNorm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length) (K : Fin r → JetKernel p)
    (κ s : ℝ) (hs : 0 ≤ s) :
    (JetKernel.oneStepContraction g a (by omega) heven K).degreeNorm κ s n ≤
      (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        jetKernelOneStepOrderedMass
          (jetKernelOneStepNormalizedContraction a g.value
            (fun i => (K i).value (a.words i).length)) κ s := by
  rw [JetKernel.degreeNorm_eq_orderedMass]
  have hv : (JetKernel.oneStepContraction g a (by omega) heven K).value (n + 2) =
      jetKernelOneStepAlternating
        (jetKernelOneStepNormalizedContraction a g.value
          (fun i => (K i).value (a.words i).length)) := by
    funext α x
    exact JetKernel.oneStepContraction_value g a _ heven K α x
  rw [hv]
  exact mul_le_mul_right
    (jetKernelOneStep_alternating_mass_le _
      (JetKernel.oneStepOrderedContraction_norm_translate g a heven K) κ s hs) _

/-- Invariant jet factors commute with the alternating projection. -/
theorem jetKernelOneStep_alternating_jet_factor {n : ℕ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (c : ℂ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepAlternating (fun a y => c ^ jetWordOrder a * F a y) α x =
      c ^ jetWordOrder α * jetKernelOneStepAlternating F α x := by
  have ho (π : Equiv.Perm (Fin n)) : jetWordOrder (α ∘ π) = jetWordOrder α :=
    Equiv.sum_comp π (fun i => (α i).2.order)
  unfold jetKernelOneStepAlternating
  simp_rw [ho]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- The same signed datum comparison holds in the
actual pre-trimming degree norm, including its `2⁻|m|` factor and
current-scale spatial weight. This is the mixed-scale norm consumed
by the concrete flow interface. -/
theorem JetKernel.oneStepContraction_pretrimDegreeNorm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length) (K : Fin r → JetKernel p)
    (κ s : ℝ) (hs : 0 ≤ s) :
    (JetKernel.oneStepContraction g a (by omega) heven K).pretrimDegreeNorm κ s n ≤
      (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        jetKernelOneStepOrderedMass
          (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α *
            jetKernelOneStepNormalizedContraction a g.value
              (fun i => (K i).value (a.words i).length) α x) κ s := by
  rw [JetKernel.pretrimDegreeNorm_eq_orderedMass]
  have hv : (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α *
      (JetKernel.oneStepContraction g a (by omega) heven K).value (n + 2) α x) =
      jetKernelOneStepAlternating
        (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α *
          jetKernelOneStepNormalizedContraction a g.value
            (fun i => (K i).value (a.words i).length) α x) := by
    funext α x
    rw [jetKernelOneStep_alternating_jet_factor]
    rw [JetKernel.oneStepContraction_value]
    rfl
  rw [hv]
  apply mul_le_mul_right _ _
  apply jetKernelOneStep_alternating_mass_le _ _ κ s hs
  intro α x t
  simp only [norm_mul, JetKernel.oneStepOrderedContraction_norm_translate g a heven K]

/-- The left side is exactly one summand in the
`OneStepNormEstimate`, including `1/r!` and normalization inside the
full pre-trimming norm. The right side is the actual ordered signed
BBF mass, with every engineering/jet/factorial factor retained.
This theorem neither enumerates nor sums the canonical data. -/
theorem JetKernel.oneStepContraction_normalized_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length) (K : Fin r → JetKernel p)
    (ζ : ℂ) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (((JetKernel.oneStepContraction g a (by omega) heven K).smul
      ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        (ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 2) / 2)‖) *
          (ENNReal.ofReal (‖(Nat.factorial r : ℂ)⁻¹‖) *
            ((Nat.factorial (n + 2) : ENNReal)⁻¹ *
              jetKernelOneStepOrderedMass
                (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α *
                  jetKernelOneStepNormalizedContraction a g.value
                    (fun i => (K i).value (a.words i).length) α x) κ s))) := by
  let C := JetKernel.oneStepContraction g a (by omega) heven K
  have hz (k : ℕ) (hk : k ≠ n + 2) (α : Fin k → JetLeg)
      (x : Fin k → ℤ × ℤ) :
      ((C.smul ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).value k α x = 0 := by
    simp only [normalize, smul, C, oneStepContraction, oneStepSector, dite_eq_right hk, mul_zero]
  rw [JetKernel.pretrimNorm_eq_of_singleDegree _ κ ρ s n hz,
    JetKernel.normalize_pretrimDegreeNorm, JetKernel.smul_pretrimDegreeNorm]
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply mul_le_mul_right
  exact JetKernel.oneStepContraction_pretrimDegreeNorm_le g a heven K κ s hs

end TiltedIsing.Impl.RG
