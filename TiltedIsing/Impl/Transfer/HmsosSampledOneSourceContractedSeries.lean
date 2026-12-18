-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # Differentiation of the signed one-source contraction series -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- A common-radius bound for a family of signed contraction terms.
The base values are summable at each output coefficient. The separate
mass bounds the derivatives on the disc and can carry a fixed mark
across the output positions. -/
structure HmsosSampledSourceDiscMass {I : Type*}
    (R : ℝ) (f df : I → ℂ → ℂ) where
  mass : I → ℝ
  summable : Summable mass
  value_zero : Summable (fun i => ‖f i 0‖)
  derivative : ∀ i t, t ∈ Metric.ball (0 : ℂ) R → HasDerivAt (f i) (df i t) t
  derivative_bound : ∀ i t, t ∈ Metric.ball (0 : ℂ) R → ‖df i t‖ ≤ mass i

/-- The derivative mass is nonnegative on a disc containing zero. -/
theorem HmsosSampledSourceDiscMass.mass_nonneg {I : Type*} {R : ℝ}
    {f df : I → ℂ → ℂ} (H : HmsosSampledSourceDiscMass R f df)
    (hR : 0 < R) (i : I) : 0 ≤ H.mass i :=
  (norm_nonneg _).trans (H.derivative_bound i 0 (Metric.mem_ball_self hR))

/-- The derivative of the sum on the common disc is the sum of the
signed derivative terms. No cancellation is used to justify the swap. -/
theorem HmsosSampledSourceDiscMass.hasDerivAt_tsum {I : Type*} {R : ℝ}
    {f df : I → ℂ → ℂ} (H : HmsosSampledSourceDiscMass R f df)
    (hR : 0 < R) (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun z => ∑' i, f i z) (∑' i, df i t) t :=
  hasDerivAt_tsum_of_isPreconnected H.summable Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected H.derivative H.derivative_bound
    (Metric.mem_ball_self hR) H.value_zero.of_norm ht

/-- Absolute mass over both indices justifies differentiation through
both nested sums. This applies to branching arity and color data, as
well as to a color term with an inner contraction index. -/
theorem HmsosSampledSourceDiscMass.hasDerivAt_tsum_sigma {I : Type*} {J : I → Type*}
    {R : ℝ} {f df : (i : I) → J i → ℂ → ℂ}
    (H : HmsosSampledSourceDiscMass R (fun z : Σ i, J i => f z.1 z.2)
      (fun z : Σ i, J i => df z.1 z.2))
    (hR : 0 < R) (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun z => ∑' i, ∑' j, f i j z) (∑' i, ∑' j, df i j t) t := by
  obtain ⟨hfiber, houter⟩ := (summable_sigma_of_nonneg (H.mass_nonneg hR)).mp H.summable
  obtain ⟨hbase, hbaseOuter⟩ :=
    (summable_sigma_of_nonneg (fun z : Σ i, J i => norm_nonneg (f z.1 z.2 0))).mp H.value_zero
  let hInner (i : I) : HmsosSampledSourceDiscMass R (f i) (df i) :=
    ⟨fun j => H.mass ⟨i, j⟩, hfiber i, hbase i,
      fun j => H.derivative ⟨i, j⟩, fun j => H.derivative_bound ⟨i, j⟩⟩
  have hnorm (i : I) (a : J i → ℂ) (ha : ∀ j, ‖a j‖ ≤ H.mass ⟨i, j⟩) :
      ‖∑' j, a j‖ ≤ ∑' j, H.mass ⟨i, j⟩ := by
    have hs := (hfiber i).of_nonneg_of_le (fun j => norm_nonneg (a j)) ha
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum ha (hfiber i))
  let L : HmsosSampledSourceDiscMass R (fun i z => ∑' j, f i j z)
      (fun i z => ∑' j, df i j z) :=
    { mass := fun i => ∑' j, H.mass ⟨i, j⟩
      summable := houter
      value_zero := hbaseOuter.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun i => norm_tsum_le_tsum_norm (hbase i))
      derivative := fun i z hz => (hInner i).hasDerivAt_tsum hR z hz
      derivative_bound := fun i z hz => hnorm i _ (fun j => H.derivative_bound ⟨i, j⟩ z hz) }
  exact L.hasDerivAt_tsum hR t ht

/-- At a fixed internal configuration the derivative marks one endpoint
of the signed Wick product. The other endpoint values are evaluated at
the same source parameter. The fixed Wick coefficient is carried through
the derivative unchanged (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawWickProduct_hasDerivAt_of_endpoints {r : ℕ}
    (V dV : Fin r → ℂ → ℂ) {t : ℂ} (c : ℂ)
    (hV : ∀ i, HasDerivAt (V i) (dV i t) t) :
    HasDerivAt (fun z => (∏ i, V i z) * c)
      (∑ i, (∏ l, Function.update (fun l => V l t) i (dV i t) l) * c) t := by
  have hprod := (HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := V) (fun i _ => hV i)).mul_const c
  convert hprod using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← Finset.mul_prod_erase (s := Finset.univ)
    (f := Function.update (fun l => V l t) i (dV i t)) (Finset.mem_univ i),
    Function.update_self]
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  exact Function.update_of_ne (Finset.ne_of_mem_erase hl) ..

/-- A common bound on the values and derivatives of all input slots
gives the absolute derivative majorant of a signed Wick term. The
factor of arity counts the possible marked slots, independently of
any cancellation in their signed sum (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawWickProduct_deriv_norm_le_of_endpoints {r : ℕ}
    (V U : Fin r → ℂ) (A : Fin r → ℝ) (c : ℂ)
    (hV : ∀ i, ‖V i‖ ≤ A i) (hU : ∀ i, ‖U i‖ ≤ A i) :
    ‖∑ i, (∏ l, Function.update V i (U i) l) * c‖ ≤ (r : ℝ) * ((∏ l, A l) * ‖c‖) := by
  have hslot (i l : Fin r) : ‖Function.update V i (U i) l‖ ≤ A l := by
    by_cases h : l = i
    · subst l
      simpa only [Function.update_self] using hU i
    · simpa only [Function.update_of_ne h] using hV l
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, (∏ l, A l) * ‖c‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_prod]
      exact mul_le_mul_of_nonneg_right
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hslot i l))
        (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Common-disc majorants for the signed self and branching terms of a
fixed raw contraction row. The branching factorial belongs to the
coefficient before taking its absolute mass (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] def HmsosSampledSourceContractedDiscMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V U : ℂ → SourceRGRawKernel) (R : ℝ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : Prop :=
    let self (z : JetKernelOneStepCanonicalSelfIndex) (t : ℂ) :=
      sourceRGRawColorContraction g 1 z.datum (fun _ => V t) n α x
    let self' (z : JetKernelOneStepCanonicalSelfIndex) (t : ℂ) :=
      sourceRGRawColorContraction g 1 z.datum (fun _ => U t) n α x
    let branch (z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)) (t : ℂ) :=
      (Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
        sourceRGRawColorContraction g (z.1 + 2) z.2 (fun _ => V t) n α x
    let branch' (z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)) (t : ℂ) :=
      (Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ∑ i : Fin (z.1 + 2),
        sourceRGRawColorContraction g (z.1 + 2) z.2
          (Function.update (fun _ => V t) i (U t)) n α x
    Nonempty (HmsosSampledSourceDiscMass R self self') ∧
      Nonempty (HmsosSampledSourceDiscMass R branch branch')

/-- The actual self and branching series can be differentiated once
their signed terms have common-disc majorants. The output is the
marked contraction used by the physical carrier
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawContractedStep_hasDerivAt_of_discMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V U : ℂ → SourceRGRawKernel) {R : ℝ} (hR : 0 < R)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : HmsosSampledSourceContractedDiscMass g V U R n α x) :
    ∀ t ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (fun z => sourceRGRawContractedStep g (V z) n α x)
        (sourceRGRawMarkedContraction g (V t) (U t) n α x) t := by
  intro t ht
  obtain ⟨⟨hself⟩, ⟨hbranch⟩⟩ := h
  have hb := HmsosSampledSourceDiscMass.hasDerivAt_tsum_sigma
    (f := fun (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) z =>
      (Nat.factorial (r + 2) : ℂ)⁻¹ *
        sourceRGRawColorContraction g (r + 2) d (fun _ => V z) n α x)
    (df := fun (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) z =>
      (Nat.factorial (r + 2) : ℂ)⁻¹ * ∑ i : Fin (r + 2),
        sourceRGRawColorContraction g (r + 2) d
          (Function.update (fun _ => V z) i (U z)) n α x) hbranch hR t ht
  exact (hself.hasDerivAt_tsum hR t ht).add hb

/-- Common-disc absolute estimates establish the exact contracted
derivative field on the physical recursion. For each row the disc is
chosen before its contraction indices. The zero-source base value
is forced by the actual recursion (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceContractedDerivative_of_discMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j : ℕ) (h₀ : δ₀ 0 = fun _ _ _ => 0) :
    let δ := sourceRGSourceFieldDifference D shells H V₀ δ₀ j
    let V := (sourceRGSourceFreeInput D shells H V₀ j).value
    let G (t : ℂ) := sourceRGRawAdd V (δ (t • a))
    let U (t : ℂ) : SourceRGRawKernel := fun n α x => deriv (fun z => G z n α x) t
    (∀ n α x, ∃ R > 0, HmsosSampledSourceContractedDiscMass
      (sourceRGPairing D shells j) G U R n α x) →
    CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j := by
  intro δ V G U h
  have hG₀ : G 0 = V := by
    funext n α x
    simp only [G, zero_smul, δ, sourceRGSourceFieldDifference_zero D shells H V₀ δ₀ h₀ j,
      sourceRGRawAdd, add_zero]
  have hU₀ : U 0 = sourceRGRawOneSource δ a := by
    funext n α x
    change deriv (fun t : ℂ => V n α x + δ (t • a) n α x) 0 = _
    exact deriv_const_add _
  intro n α x
  obtain ⟨R, hR, hmass⟩ := h n α x
  have hd := sourceRGRawContractedStep_hasDerivAt_of_discMass (sourceRGPairing D shells j)
    G U hR n α x hmass 0 (Metric.mem_ball_self hR)
  rwa [hG₀, hU₀] at hd

end TiltedIsing.Impl.RG
