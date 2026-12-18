-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepConcreteDatumNorm
import Mathlib.Tactic

/-!
# Color-restricted selected contractions on the actual carrier

 A color sector restricts input labels and leaves
positions and derivative labels in the sums. The final alternating
projection has the same normalization as the unrestricted contraction.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Restrict a complete input word to a label sector. -/
@[expose] noncomputable def jetKernelOneStepMaskedInput
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (i : Fin r)
    (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ) : ℂ :=
  if mask i α then (K i).value (a.words i).length α x else 0

/-- Masked inputs retain the full translation character of the original
kernel. A label restriction never pins or changes a position. -/
theorem jetKernelOneStepMaskedInput_translate
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (i : Fin r)
    (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ)
    (t : ℤ × ℤ) :
    jetKernelOneStepMaskedInput a mask K i α (fun j => x j + t) =
      jetKernelOneStepMaskedInput a mask K i α x *
        renormalizedLatticeCharacter (jetWordMomentum p α) t := by
  unfold jetKernelOneStepMaskedInput
  split_ifs <;> simp [(K i).translate]

/-- A color-restricted signed contraction is an actual jet kernel.
Its carrier laws follow from the original kernels and primitive pairing
laws; no output norm or preservation property is assumed. -/
@[expose] noncomputable def JetKernel.oneStepMaskedContraction
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) : JetKernel p := by
  let F := jetKernelOneStepAlternatingContraction a g.value
    (jetKernelOneStepMaskedInput a mask K)
  have hall := jetKernelOneStep_algebraic_preservation a heven g.value
    jetKernelOneStepColorCharge
    (fun t l => renormalizedLatticeCharacter
      (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t)
    g.color g.translate (fun t l m hlm => by
      rw [← renormalizedLatticeCharacter_add_momentum, g.momentum l m hlm]
      simp [renormalizedLatticeCharacter, sourceMomentumDot])
    (jetKernelOneStepMaskedInput a mask K)
    (fun i α x h => by
      have hk : (K i).value (a.words i).length α x ≠ 0 := by
        intro hz
        exact h (by simp [jetKernelOneStepMaskedInput, hz])
      apply (jetKernelOneStep_balanced_iff_charge α).mp
      by_contra hb
      exact hk ((K i).support _ α (by tauto) x))
    (fun t i α x => by
      rw [jetKernelOneStepMaskedInput_translate]
      simp only [jetWordMomentum, renormalizedLatticeCharacter_sum])
  exact JetKernel.oneStepSector p n F hall.2.1
    (fun α h x => hall.2.2.1 α x (by
      intro hc
      exact h ⟨hn, hall.1, (jetKernelOneStep_balanced_iff_charge α).mpr hc⟩))
    (fun α x t => by
      simpa only [jetWordMomentum, renormalizedLatticeCharacter_sum] using hall.2.2.2 t α x)

/-- The masked operator uses the actual signed normalized coefficient,
then alternates. This holds on the whole output sector. -/
theorem JetKernel.oneStepMaskedContraction_value
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.oneStepMaskedContraction g a hn heven mask K).value n α x =
      jetKernelOneStepAlternatingContraction a g.value
        (jetKernelOneStepMaskedInput a mask K) α x := by
  simp only [oneStepMaskedContraction, oneStepSector, dite_true]

/-- The ordered masked coefficient retains modulus translation covariance. -/
theorem jetKernelOneStepMaskedContraction_norm_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (t : ℤ × ℤ) :
    ‖jetKernelOneStepNormalizedContraction a g.value
      (jetKernelOneStepMaskedInput a mask K) α (fun i => x i + t)‖ =
      ‖jetKernelOneStepNormalizedContraction a g.value
        (jetKernelOneStepMaskedInput a mask K) α x‖ := by
  let phase : JetLeg → ℂ := fun l => renormalizedLatticeCharacter
    (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t
  have hK (i : Fin r) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :
      jetKernelOneStepMaskedInput a mask K i α (fun j => x j + t) =
        jetKernelOneStepMaskedInput a mask K i α x * ∏ j, phase (α j) := by
    rw [jetKernelOneStepMaskedInput_translate]
    simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase]
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_translate a heven g.value t phase
    (g.translate t) (g.phase t) _ hK]
  simp only [norm_mul, norm_prod, phase, renormalizedLatticeCharacter_norm,
    Finset.prod_const_one, mul_one]

/-- The actual masked datum summand in the concrete
estimate is bounded by its signed ordered coefficient mass. The current
spatial weight, next-scale jet/engineering powers, branching factorial,
and field normalization are all retained exactly. -/
theorem JetKernel.oneStepMaskedContraction_normalized_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (ζ : ℂ) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (((JetKernel.oneStepMaskedContraction g a (by omega) heven mask K).smul
      ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        (ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 2) / 2)‖) *
          (ENNReal.ofReal (‖(Nat.factorial r : ℂ)⁻¹‖) *
            ((Nat.factorial (n + 2) : ENNReal)⁻¹ *
              jetKernelOneStepOrderedMass
                (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α *
                  jetKernelOneStepNormalizedContraction a g.value
                    (jetKernelOneStepMaskedInput a mask K) α x) κ s))) := by
  let C := JetKernel.oneStepMaskedContraction g a (by omega) heven mask K
  have hz (k : ℕ) (hk : k ≠ n + 2) (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ) :
      ((C.smul ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).value k α x = 0 := by
    simp only [normalize, smul, C, oneStepMaskedContraction, oneStepSector,
      dite_eq_right hk, mul_zero]
  rw [JetKernel.pretrimNorm_eq_of_singleDegree _ κ ρ s n hz,
    JetKernel.normalize_pretrimDegreeNorm, JetKernel.smul_pretrimDegreeNorm,
    JetKernel.pretrimDegreeNorm_eq_orderedMass]
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply mul_le_mul_right
  have hv : (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α * C.value (n + 2) α x) =
      jetKernelOneStepAlternating
        (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α *
          jetKernelOneStepNormalizedContraction a g.value
            (jetKernelOneStepMaskedInput a mask K) α x) := by
    funext α x
    rw [jetKernelOneStep_alternating_jet_factor]
    rw [JetKernel.oneStepMaskedContraction_value]
    rfl
  rw [hv]
  apply jetKernelOneStep_alternating_mass_le _ _ κ s hs
  intro α x t
  simp only [norm_mul, jetKernelOneStepMaskedContraction_norm_translate g a heven mask K]

end TiltedIsing.Impl.RG
