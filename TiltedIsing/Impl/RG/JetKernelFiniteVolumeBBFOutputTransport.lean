-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFRescaledOutput
import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Exact signed coefficient transport from the unit Gram chart -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Taking the finite signed contraction in the unit Gram chart and
restoring its field factors returns the physical selected row, with
the external gauge undone and the exact logarithmic factorial. -/
theorem finiteVolumeBBFRescaledOutput_eq_physical
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cΓ * s : ℝ) : ℂ)
    let M := fun i => ((ρ ^ ((a.words i).length) *
      (Real.sqrt s) ^ ((a.words i).length) : ℝ) : ℂ)
    finiteVolumeBBFRescaledOutput Γ twist ρ s cΓ ζ a
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
      (fun i β y => M i * (∏ j, t (β j)) * K i β y) α x =
    (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
      (∏ j, finiteVolumeBBFLegGauge Γ twist (α j.succ).1 (x j))⁻¹ *
      jetKernelOneStepNormalizedContraction a g K α (Fin.cons 0 x) := by
  intro t c M
  have ht (l : JetLeg) : t l ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')
  have hgrad (v : Fin (n + 2) → Q[Γ]) :
      jetKernelOneStepNormalizedContraction a (fun l m => (t l.1)⁻¹ * (t m.1)⁻¹ * g l m)
        (fun i β y => (∏ j, t (β j)) * K i β y) α v =
      (∏ j, t (α j)) * jetKernelOneStepNormalizedContraction a g K α v := by
    unfold jetKernelOneStepNormalizedContraction
    rw [jetKernelOneStepContraction_row_transport a heven g K t ht α v]
    ring
  have hsum : (∑ i, (a.words i).length) = 2 * q + (n + 2) := by
    have h := jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ))
    have hh : (∑ i, (a.words i).length) = q + q + (n + 2) := by
      simpa using h
    rw [hh]
    omega
  have hm : ∏ i, M i = ((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) := by
    dsimp only [M]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum]
  have hM : ∏ i, M i ≠ 0 := by
    rw [hm]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : (s : ℂ) ^ jetWordOrder α ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  unfold finiteVolumeBBFRescaledOutput
  simp_rw [mul_assoc (M _) _ _]
  rw [jetKernelOneStepNormalizedContraction_input_smul,
    jetKernelOneStepNormalizedContraction_pairing_smul a heven, hgrad, ← hm]
  simp only [t, Finset.prod_pow_eq_pow_sum, jetWordOrder]
  let G := (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
    (∏ j, finiteVolumeBBFLegGauge Γ twist (α j.succ).1 (x j))⁻¹
  let A := (∏ i, M i) * c⁻¹ ^ q * (s : ℂ) ^ jetWordOrder α
  let F := jetKernelOneStepNormalizedContraction a g K α (Fin.cons 0 x)
  change G * A⁻¹ * ((∏ i, M i) * (c⁻¹ ^ q * ((s : ℂ) ^ jetWordOrder α * F))) = G * F
  have hne : A ≠ 0 := mul_ne_zero (mul_ne_zero hM (pow_ne_zero q (inv_ne_zero hc))) hp
  rw [show (∏ i, M i) * (c⁻¹ ^ q * ((s : ℂ) ^ jetWordOrder α * F)) = A * F by
    dsimp [A]; ring, mul_assoc G, inv_mul_cancel_left₀ hne]

/-- In the Fourier convention with weight equal to volume over the
ordered-word factorial, the normalized selected chart agrees with the
row read by the finite BBF polynomial. The remaining multipliers are
exactly the logarithmic factorial and the field normalization. -/
theorem finiteVolumeBBFRescaledOutput_eq_selectedRelativeRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cΓ * s : ℝ) : ℂ)
    let M := fun i => ((ρ ^ ((a.words i).length) *
      (Real.sqrt s) ^ ((a.words i).length) : ℝ) : ℂ)
    let weight : ℂ := (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ)
    finiteVolumeBBFRescaledOutput Γ twist ρ s cΓ ζ a
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
      (fun i β y => M i * (∏ j, t (β j)) * K i β y) α x =
    (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
      finiteVolumeBBFSelectedRelativeRow Γ twist weight a g
        (fun i β y => ((a.words i).length.factorial : ℂ)⁻¹ * K i β y) α x := by
  intro t c M weight
  rw [finiteVolumeBBFRescaledOutput_eq_physical Γ twist ρ s cΓ hρ hs hcΓ ζ a heven g K α x]
  unfold finiteVolumeBBFSelectedRelativeRow jetKernelOneStepNormalizedContraction
    jetKernelOneStepDatumNormalization
  rw [jetKernelOneStepContraction_smul_inputs]
  have hvol : (Fintype.card Q[Γ] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfactor (i : Fin (r + 1)) : ((a.words i).length.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have houtput : ((n + 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : (∏ i, ((a.words i).length.factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hfactor i)
  rw [Finset.prod_inv_distrib]
  dsimp only [weight]
  field_simp [hvol, houtput, hprod]
  <;> ring

end TiltedIsing.Impl.RG
