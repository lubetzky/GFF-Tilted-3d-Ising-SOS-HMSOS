-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedInput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints

/-! # Periodized sourced children on the selected BBF word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The sourced chart's unit BBF input carries the complete-word engineering
factor and the derivative powers. -/
theorem sourcedBBFRescaledInput_eq_scaled_decode
    (Γ : AddSubgroup (ℤ × ℤ)) {m n : ℕ} (e : Fin m → Q[Γ])
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (v : SourcedJetChart Γ)
    (heven : Even (n + 2)) (b : Fin (n + 2) → Bool)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    sourcedBBFRescaledInput Γ e κ s v n b a x =
      if jetKernelOneStepWordColorMask b a then
        ((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ) *
          (∏ j, (s : ℂ) ^ (a j).2.order) * sourcedJetChartDecode Γ e 2 κ ρ s v n a x
      else 0 := by
  let d := n + 2
  let A := ((ρ ^ d * (Real.sqrt s) ^ d : ℝ) : ℂ) * ∏ j, (s : ℂ) ^ (a j).2.order
  by_cases hb : jetKernelOneStepWordColorMask b a
  · let D := quotientTupleDiameter Γ (Sum.elim e x)
    let E := Real.exp (κ * Real.sqrt (s * D))
    have hw := sourcedJetChartWeight_pos Γ e 2 κ ρ s hρ hs ⟨n, a, x⟩
    have hcoord' : v ⟨n, a, x⟩ = sourcedJetChartDecode Γ e 2 κ ρ s v n a x *
        (sourcedJetChartWeight Γ e 2 κ ρ s ⟨n, a, x⟩ : ℂ) :=
      (div_eq_iff (Complex.ofReal_ne_zero.mpr hw.ne')).mp rfl
    let B := ρ ^ d * (Real.sqrt s) ^ d
    have hpow := jetKernelOneStep_input_engineering d heven ρ s hρ hs
    have hB : ‖(B : ℂ)‖ = B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      dsimp [B]
      positivity
    change (s ^ 2)⁻¹ * ‖(B : ℂ)‖ = _ at hpow
    rw [hB] at hpow
    have hscaleR : (s ^ 2 * d.factorial / E) *
        sourcedJetChartWeight Γ e 2 κ ρ s ⟨n, a, x⟩ = B * s ^ jetWordOrder a := by
      unfold sourcedJetChartWeight
      change (s ^ 2 * d.factorial / E) *
        ((ρ ^ d * s ^ (((n : ℝ) + 2) / 2 - 2) / d.factorial) *
          (s ^ jetWordOrder a * E)) = _
      have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
      have hE : E ≠ 0 := Real.exp_ne_zero _
      have hcast : (d : ℝ) = (n : ℝ) + 2 := by push_cast [d]; rfl
      rw [← hcast, ← hpow]
      field_simp
    have hscale : ((s ^ 2 * d.factorial / E : ℝ) : ℂ) *
        (sourcedJetChartWeight Γ e 2 κ ρ s ⟨n, a, x⟩ : ℂ) = A := by
      unfold A
      rw [Finset.prod_pow_eq_pow_sum]
      change _ = (B : ℂ) * (s : ℂ) ^ jetWordOrder a
      exact_mod_cast hscaleR
    have hvalue : sourcedBBFRescaledInput Γ e κ s v n b a x = A * sourcedJetChartDecode Γ e 2 κ ρ s v n a x := by
      simp only [sourcedBBFRescaledInput, hb, ite_true]
      change ((s ^ 2 * d.factorial / E : ℝ) : ℂ) * v ⟨n, a, x⟩ = _
      rw [hcoord', ← hscale]
      ring
    simpa only [ite_eq_left hb] using hvalue
  · simp only [sourcedBBFRescaledInput, ite_eq_right hb]

/-- A finite planar norm gives the weighted spatial mass of every fixed row. -/
theorem planarSourcedJetWeightedRow_summable_of_norm_lt_top
    {m : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : planarSourcedJetRowNorm e K σ κ ρ s < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun x => Real.exp (κ * Real.sqrt
      (s * planarTupleDiameter (Sum.elim e x))) * ‖K n a x‖) := by
  let c : ℝ := (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - σ) / (n + 2).factorial) *
    s ^ jetWordOrder a
  let W (x : Fin (n + 2) → ℤ × ℤ) := Real.exp (κ * Real.sqrt
    (s * planarTupleDiameter (Sum.elim e x)))
  let T (x : Fin (n + 2) → ℤ × ℤ) := c * W x * ‖K n a x‖
  have hc : 0 < c := by
    dsimp only [c]
    positivity
  have hT (x) : 0 ≤ T x := by
    dsimp only [T, W]
    positivity
  let M (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :=
    ENNReal.ofReal ((ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - σ) / (n + 2).factorial) *
      (s ^ jetWordOrder a * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x)))) *
        ‖K n a x‖)
  have hle : ∑' x, ENNReal.ofReal (T x) ≤ planarSourcedJetRowNorm e K σ κ ρ s := by
    have heq : (fun x => ENNReal.ofReal (T x)) = M n a := by
      funext x
      simp only [T, c, W, M, mul_assoc]
    rw [heq]
    change (∑' x, M n a x) ≤ ∑' n, ∑' a, ∑' x, M n a x
    exact (ENNReal.le_tsum (f := fun a => ∑' x, M n a x) a).trans
      (ENNReal.le_tsum (f := fun n => ∑' a, ∑' x, M n a x) n)
  have hsT : Summable T := by
    have h := NNReal.summable_coe.mpr
      (ENNReal.summable_toNNReal_of_tsum_ne_top (hle.trans_lt hK).ne)
    simpa only [Function.comp_apply, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal (hT _)] using h
  refine (hsT.mul_left c⁻¹).congr (fun x => ?_)
  simp only [T, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rfl

/-- The unweighted absolute lift sum follows from the spatial mass. -/
theorem planarSourcedJetRow_summable_of_norm_lt_top
    {m : ℕ} (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (σ κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : planarSourcedJetRowNorm e K σ κ ρ s < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun x => ‖K n a x‖) := by
  refine (planarSourcedJetWeightedRow_summable_of_norm_lt_top e K σ κ ρ s hρ hs
    hK n a).of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg (s * planarTupleDiameter (Sum.elim e x)))))
    (norm_nonneg (K n a x))

/-- The normalized, phased lattice row of a sourced child in a selected colour sector. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.liftedSourcedInput
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : PlanarSourcedJetRows)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ) (i : Fin r)
    (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → ℤ × ℤ) : ℂ :=
  let a := α ∘ Fin.cast (d.length i).symm
  let y := x ∘ Fin.cast (d.length i).symm
  if jetKernelOneStepWordColorMask (d.color i) a then
    ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ) *
      (∏ j, (s : ℂ) ^ (a j).2.order) * ((∏ j, χ (a j) (y j)) * K (d.degree i) a y)
  else 0

/-- Absolute lift summation for a sourced child in the word order of the
selected contraction. The quotient chart includes the representative phases. -/
theorem JetKernelOneStepColorDatum.sourcedChild_hasSum_of_gaugedPeriodization
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin r)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ}
    (e : Fin m → Q[Γ]) (K : PlanarSourcedJetRows) (v : SourcedJetChart Γ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ a y, ‖χ a y‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hv : sourcedJetChartDecode Γ e 2 κ ρ s v = fun n a x =>
      (∏ j, χ (a j) (infraredTorusImageEquiv Γ (x j, 0))) *
        planarSourcedPeriodization Γ
          (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype) K n a x)
    (α : Fin (d.family.words i).length → JetLeg)
    (x : Fin (d.family.words i).length → Q[Γ])
    (hK : Summable (fun y => ‖K (d.degree i) (α ∘ Fin.cast (d.length i).symm) y‖)) :
    let Y := {y : Fin (d.family.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = x j}
    let F (y : Y) := d.liftedSourcedInput K χ ρ s i α y.val
    Summable (fun y => ‖F y‖) ∧
      HasSum F ((SourcedBBFChild.sourced m e v).kernel τ κ s
        (d.degree i) (d.color i) (d.length i) α x) := by
  intro Y F
  let c := finCongr (d.length i)
  let a := α ∘ c.symm
  let u := x ∘ c.symm
  let Z := {y : Fin (d.degree i + 2) → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j}
  let E : Y ≃ Z :=
    { toFun := fun y => ⟨y.val ∘ c.symm, fun j => y.property (c.symm j)⟩
      invFun := fun z => ⟨z.val ∘ c, fun j => by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply, u] using z.property (c j)⟩
      left_inv := fun y => Subtype.ext (funext (fun j => by simp))
      right_inv := fun z => Subtype.ext (funext (fun j => by simp)) }
  let P := planarSourcedPeriodization Γ
    (fun _ a j => (χ (a j)).compAddMonoidHom Γ.subtype) K
  let A : ℂ := ∏ j, χ (a j) (infraredTorusImageEquiv Γ (u j, 0))
  let B : ℂ := ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ) *
    ∏ j, (s : ℂ) ^ (a j).2.order
  let G (z : Z) := if jetKernelOneStepWordColorMask (d.color i) a then
    B * ((∏ j, χ (a j) (z.val j)) * K (d.degree i) a z.val) else 0
  have hcomp (y : Y) : G (E y) = F y := rfl
  have hbound : Summable (fun z : Z => ‖K (d.degree i) a z.val‖) :=
    hK.comp_injective Subtype.val_injective
  constructor
  · apply ((E.summable_iff (f := fun z => ‖G z‖)).mpr ?_).congr
    · intro y
      exact congrArg norm (hcomp y)
    by_cases h : jetKernelOneStepWordColorMask (d.color i) a
    · simpa only [G, ite_eq_left h, norm_mul, norm_prod, hχ, Finset.prod_const_one, one_mul]
        using hbound.mul_left ‖B‖
    · simpa only [G, ite_eq_right h, norm_zero] using (summable_zero : Summable (fun _ : Z => (0 : ℝ)))
  · have hsum := sourcedRow_gauged_lifts_hasSum Γ (fun j => χ (a j)) (fun j => hχ (a j))
      (K (d.degree i) a) hK u
    change HasSum F (sourcedBBFRescaledInput Γ e κ s v (d.degree i) (d.color i) a u)
    have hcoord := congrFun (congrFun (congrFun hv (d.degree i)) a) u
    change sourcedJetChartDecode Γ e 2 κ ρ s v (d.degree i) a u = A * P (d.degree i) a u at hcoord
    rw [sourcedBBFRescaledInput_eq_scaled_decode Γ e κ ρ s hρ hs v
      (d.even i) (d.color i) a u, hcoord]
    by_cases h : jetKernelOneStepWordColorMask (d.color i) a
    · rw [ite_eq_left h]
      refine (E.hasSum_iff.mpr (hsum.2.mul_left B)).congr_fun (fun y => ?_)
      rw [← hcomp y]
      simp only [Function.comp_apply, G, ite_eq_left h]
    · simp only [ite_eq_right h]
      exact (hasSum_zero : HasSum (fun _ : Y => (0 : ℂ)) 0).congr_fun
        (fun y => by rw [← hcomp]; simp only [G, ite_eq_right h])

end TiltedIsing.Impl.RG
