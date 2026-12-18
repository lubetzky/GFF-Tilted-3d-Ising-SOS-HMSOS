-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedColorSum
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOutputTransport
import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Physical readout of an absolute sourced BBF row -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Recover the physical contraction before summing the absolute retained
coordinates. The only remaining scalars come from the logarithm and the
outgoing field rescaling. -/
theorem sourcedBBFRescaledOutput_eq_physical
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cΓ * s : ℝ) : ℂ)
    let M := fun i => ((ρ ^ ((a.words i).length) *
      (Real.sqrt s) ^ ((a.words i).length) : ℝ) : ℂ)
    sourcedBBFRescaledOutput Γ ρ s cΓ ζ a
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
      (fun i β y => M i * (∏ j, t (β j)) * K i β y) α x =
    (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
      jetKernelOneStepNormalizedContraction a g K α x := by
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
  unfold sourcedBBFRescaledOutput
  simp_rw [mul_assoc (M _) _ _]
  rw [jetKernelOneStepNormalizedContraction_input_smul,
    jetKernelOneStepNormalizedContraction_pairing_smul a heven, hgrad, ← hm]
  simp only [t, Finset.prod_pow_eq_pow_sum, jetWordOrder]
  let G := ((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)
  let A := (∏ i, M i) * c⁻¹ ^ q * (s : ℂ) ^ jetWordOrder α
  let F := jetKernelOneStepNormalizedContraction a g K α x
  change G * A⁻¹ * ((∏ i, M i) * (c⁻¹ ^ q * ((s : ℂ) ^ jetWordOrder α * F))) = G * F
  have hne : A ≠ 0 := mul_ne_zero (mul_ne_zero hM (pow_ne_zero q (inv_ne_zero hc))) hp
  rw [show (∏ i, M i) * (c⁻¹ ^ q * ((s : ℂ) ^ jetWordOrder α * F)) = A * F by
    dsimp [A]; ring, mul_assoc G, inv_mul_cancel_left₀ hne]

/-- The decoded absolute chart at the retained degree uses the physical
row coefficient divided by the retained-word factorial. -/
theorem sourcedBBFRescaledDatumChart_decode_div_factorial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg) (ζ : ℂ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cg * s : ℝ) : ℂ)
    let M := fun i => ((ρ ^ ((a.words i).length) *
      (Real.sqrt s) ^ ((a.words i).length) : ℝ) : ℂ)
    let out := sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ (by omega) a
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
      (fun i β y => M i * (∏ j, t (β j)) * K i β y)
    sourcedJetChartDecode Γ e 2 κ ρ (s / 2) out n α x / ((n + 2).factorial : ℂ) =
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        jetKernelOneStepContraction a g
          (fun i β y => ((a.words i).length.factorial : ℂ)⁻¹ * K i β y) α x := by
  intro t c M out
  dsimp only [out, sourcedBBFRescaledDatumChart]
  rw [sourcedJetChartOfDegree_decode]
  simp only [sourcedJetRowsOfDegree, dite_true]
  rw [sourcedBBFRescaledOutput_eq_physical Γ ρ s cg hρ hs hcg ζ a heven g K α x]
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepDatumNormalization
  rw [jetKernelOneStepContraction_smul_inputs, Finset.prod_inv_distrib]
  have hn : ((n + 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn]

/-- Read the finite absolute rows on the given Grassmann generators in
the ordered-word convention. The cap counts degrees starting from two. -/
@[expose] noncomputable def sourcedJetChartPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s : ℝ) (cap : ℕ) (ψ : JetLeg → Q[Γ] → GeneratorSpace d) :
    SourcedJetChart Γ →ₗ[ℂ] Algebra d where
  toFun u := ∑ n : Fin cap, ∑ a : Fin (n.val + 2) → JetLeg, ∑ x : Fin (n.val + 2) → Q[Γ],
    (sourcedJetChartDecode Γ e 2 κ ρ s u n.val a x / ((n.val + 2).factorial : ℂ)) •
      ExteriorAlgebra.ιMulti ℂ (n.val + 2) (fun j => ψ (a j) (x j))
  map_add' u v := by
    simp only [sourcedJetChartDecode, lp.coeFn_add, Pi.add_apply, add_div,
      add_smul, Finset.sum_add_distrib]
  map_smul' z u := by
    simp only [sourcedJetChartDecode, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      mul_div_assoc, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The chart readout is compatible with the scale-halving carry. The
coordinate weights change and the polynomial keeps the same coefficients. -/
theorem sourcedJetChartPolynomial_halfCarry
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (cap : ℕ) (ψ : JetLeg → Q[Γ] → GeneratorSpace d) (u : SourcedJetChart Γ) :
    sourcedJetChartPolynomial Γ e κ ρ (s / 2) cap ψ
      (sourcedJetHalfCarry Γ e 2 κ ρ s hκ hρ hs u) =
      sourcedJetChartPolynomial Γ e κ ρ s cap ψ u := by
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk,
    sourcedJetHalfCarry_decode]

/-- The readout of a selected sourced datum has exactly its retained
degree and is the ordered sum of the signed physical contractions. -/
theorem sourcedBBFRescaledDatumChart_polynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg) (ζ : ℂ)
    {r q n cap : ℕ} (hn : n < cap)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (ψ : JetLeg → Q[Γ] → GeneratorSpace d) :
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cg * s : ℝ) : ℂ)
    let M := fun i => ((ρ ^ ((a.words i).length) *
      (Real.sqrt s) ^ ((a.words i).length) : ℝ) : ℂ)
    let out := sourcedBBFRescaledDatumChart Γ e κ ρ s cg hρ hs ζ (by omega) a
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
      (fun i β y => M i * (∏ j, t (β j)) * K i β y)
    sourcedJetChartPolynomial Γ e κ ρ (s / 2) cap ψ out =
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) •
        ∑ α : Fin (n + 2) → JetLeg, ∑ x : Fin (n + 2) → Q[Γ],
          jetKernelOneStepContraction a g
            (fun i β y => ((a.words i).length.factorial : ℂ)⁻¹ * K i β y) α x •
              ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => ψ (α j) (x j)) := by
  classical
  intro t c M out
  let k : Fin cap := ⟨n, hn⟩
  unfold sourcedJetChartPolynomial
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k]
  · simp only [Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro x _
    refine congrArg (fun z : ℂ => z • _) ?_
    exact sourcedBBFRescaledDatumChart_decode_div_factorial Γ e κ ρ s cg
      hρ hs hcg ζ a heven g K α x
  · intro i _ hi
    have hni : n ≠ i.val := fun h => hi (Fin.ext h.symm)
    dsimp only [out, sourcedBBFRescaledDatumChart]
    rw [sourcedJetChartOfDegree_decode]
    simp [sourcedJetRowsOfDegree, hni]
  · simp

end TiltedIsing.Impl.RG
