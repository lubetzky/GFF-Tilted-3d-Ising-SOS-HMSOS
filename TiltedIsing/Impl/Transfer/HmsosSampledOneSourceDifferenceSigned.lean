-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceDatum
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceColorCount
import Mathlib.Tactic

/-! # The exact signed derivative controlled by rescaled endpoint rows -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- Differentiate a canonical color contraction at zero using a
marked difference envelope and a pinned ordinary value envelope.
The positive row sum bounds the difference before differentiation,
and the derivative is the sum of the actual signed marked terms
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_atZero_of_rescaledEndpointRows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} [Nonempty (Fin r)] (d : JetKernelOneStepColorDatum r)
    (V : ℂ → SourceRGRawKernel) (U A B : SourceRGRawKernel)
    {R : ℝ} (hR : 0 < R)
    (hV : ∀ n, 2 ≤ n → ∀ α x t, t ∈ Metric.ball (0 : ℂ) R → ‖V t n α x‖ ≤ ‖B n α x‖)
    (hΔ : ∀ n α x t, t ∈ Metric.ball (0 : ℂ) R →
      ‖V t n α x - V 0 n α x‖ ≤ ‖A n α x‖ * ‖t‖)
    (hU : ∀ n α x, ‖U n α x‖ ≤ ‖A n α x‖)
    (hD : ∀ n α x, HasDerivAt (fun t => V t n α x) (U n α x) 0)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let g' := sourceRGRescaledPairing g s
    let S (W : Fin r → SourceRGRawKernel) i (β : Fin (d.family.words i).length → JetLeg) y :=
      (s : ℂ) ^ jetWordOrder β * sourceRGRawMaskedInput d.family d.mask W i β y
    let C z := jetKernelOneStepCovariance g'.value z
    let P (β : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ)
        (W : Fin r → SourceRGRawKernel) (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepInputProduct d.family (S W) (jetKernelOneStepOccurrences z β y) *
        renormalizedVertexCumulant d.family (C z)
    (∀ π : Equiv.Perm (Fin d.external), Summable (fun z => ‖P (α ∘ π) (x ∘ π) (fun _ => V 0) z‖)) →
    (∀ (π : Equiv.Perm (Fin d.external)) (i : Fin r),
      Summable (jetKernelOneStepKernelMajorant d.family g'.value (S (Function.update (fun _ => B) i A))
        (Real.sqrt (cΓ * s)) (α ∘ π) (x ∘ π))) →
    let F (t : ℂ) := sourceRGRawColorContraction g r d (fun _ => V t) d.external α x
    HasDerivAt F (∑ i : Fin r, sourceRGRawColorContraction g r d
      (Function.update (fun _ => V 0) i U) d.external α x) 0 ∧
    (∀ t, t ∈ Metric.ball (0 : ℂ) R →
      s ^ jetWordOrder α * ‖F t - F 0‖ ≤
        (∑ i : Fin r, sourceRGRescaledColorRowMass g s cΓ d
          (Function.update (fun _ => B) i A) α x) * ‖t‖) := by
  intro g' S C P hbase hmass F
  let J (W : SourceRGRawKernel) n (β : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :=
    (s : ℂ) ^ jetWordOrder β * W n β y
  have hS (W : Fin r → SourceRGRawKernel) :
      sourceRGRawMaskedInput d.family d.mask (fun i => J (W i)) = S W := by
    funext i β y
    by_cases h : d.mask i β <;> simp [S, J, sourceRGRawMaskedInput, h]
  have hupdate (K L : SourceRGRawKernel) (i : Fin r) :
      S (Function.update (fun _ => K) i L) =
        Function.update (S (fun _ => K)) i (S (fun _ => L) i) := by
    funext j β y
    by_cases h : j = i
    · subst j
      simp [S, sourceRGRawMaskedInput]
    · simp [S, sourceRGRawMaskedInput, Function.update_of_ne h]
  have hv (i : Fin r) β y t (ht : t ∈ Metric.ball (0 : ℂ) R) :
      ‖S (fun _ => V t) i β y‖ ≤ ‖S (fun _ => B) i β y‖ := by
    by_cases h : d.mask i β
    · simp only [S, sourceRGRawMaskedInput, h, ite_true, norm_mul]
      exact mul_le_mul_of_nonneg_left (hV _ (by rw [d.length]; omega) _ _ _ ht) (norm_nonneg _)
    · simp [S, sourceRGRawMaskedInput, h]
  have hδ (i : Fin r) β y t (ht : t ∈ Metric.ball (0 : ℂ) R) :
      ‖S (fun _ => V t) i β y - S (fun _ => V 0) i β y‖ ≤
        ‖S (fun _ => A) i β y‖ * ‖t‖ := by
    by_cases h : d.mask i β
    · simp only [S, sourceRGRawMaskedInput, h, ite_true, ← mul_sub, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hΔ _ _ _ _ ht) (norm_nonneg _)
    · simp [S, sourceRGRawMaskedInput, h]
  have hu (i : Fin r) β y : ‖S (fun _ => U) i β y‖ ≤ ‖S (fun _ => A) i β y‖ := by
    by_cases h : d.mask i β
    · simp only [S, sourceRGRawMaskedInput, h, ite_true, norm_mul]
      exact mul_le_mul_of_nonneg_left (hU _ _ _) (norm_nonneg _)
    · simp [S, sourceRGRawMaskedInput, h]
  have hd (i : Fin r) β y : HasDerivAt (fun t => S (fun _ => V t) i β y) (S (fun _ => U) i β y) 0 := by
    by_cases h : d.mask i β
    · simpa only [S, sourceRGRawMaskedInput, h, ite_true] using
        (hD _ β y).const_mul ((s : ℂ) ^ jetWordOrder β)
    · simpa only [S, sourceRGRawMaskedInput, h, ite_false, mul_zero] using
        hasDerivAt_const (0 : ℂ) (0 : ℂ)
  let K (π : Equiv.Perm (Fin d.external)) :=
    sourceRGWickInternalDifferenceMass_of_endpointBounds (q := d.pairs) (n := d.external)
      d.family g'.value
      (Real.sqrt (cΓ * s)) (fun t => S (fun _ => V t)) (S (fun _ => U))
      (S (fun _ => A)) (S (fun _ => B)) hR hv hδ hu hd
      (sourceRGRescaledPairing_cumulant_le_WickMajorant (q := d.pairs) (n := d.external) G
        d.family (fun i => (d.length i).symm ▸ d.even i))
      (α ∘ π) (x ∘ π) (fun i => by
        change Summable (jetKernelOneStepKernelMajorant d.family g'.value
          (Function.update (S (fun _ => B)) i (S (fun _ => A) i)) _ _ _)
        rw [← hupdate]
        exact hmass π i) (hbase π)
  let P' (π : Equiv.Perm (Fin d.external)) (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ))
      (W : Fin r → SourceRGRawKernel) :=
    jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask W)
      (jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)) * renormalizedVertexCumulant d.family (C z)
  have hJ (W : Fin r → SourceRGRawKernel) (i : Fin r) (Y : SourceRGRawKernel) :
      Function.update (fun j => J (W j)) i (J Y) = (fun j => J (Function.update W i Y j)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne h]
  have hP (π : Equiv.Perm (Fin d.external))
      (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) (W : Fin r → SourceRGRawKernel) :
      P' π z (fun i => J (W i)) = P (α ∘ π) (x ∘ π) W z := by
    dsimp only [P', P]
    rw [hS]
  let hK (π : Equiv.Perm (Fin d.external)) :
      HmsosSampledSourceDifferenceMass R (fun z t => P' π z (fun _ => J (V t)))
        (fun z => ∑ i, P' π z (Function.update (fun _ => J (V 0)) i (J U))) := by
    let E := (K π).val
    exact ⟨E.mass, E.nonneg, E.summable,
      by simpa only [hP, P, C] using E.base,
      by simpa only [hP, P, C] using E.difference_bound,
      by simpa only [hJ, hP, P, hupdate, C] using E.derivative⟩
  have hMarked (π : Equiv.Perm (Fin d.external)) (i : Fin r) :
      Summable (fun z => P' π z (Function.update (fun _ => J (V 0)) i (J U))) := by
    simp only [hJ, hP]
    simpa only [P, hupdate, C] using (K π).property.2 i
  let KS (π : Equiv.Perm (Fin d.external)) := (K π).val.mass
  have hSub (π : Equiv.Perm (Fin d.external)) : (hK π).mass = KS π := rfl
  have hj := sourceRGRawColorContraction_atZero_of_internalDifferenceMass g' d (fun t => J (V t)) (J U)
    hR α x hK hMarked
  let c := (s : ℂ) ^ jetWordOrder α
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast G.scale_pos.ne')
  have hn : ‖c‖ = s ^ jetWordOrder α := by
    simp only [c, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos]
  have he (W : Fin r → SourceRGRawKernel) :
      sourceRGRawColorContraction g' r d (fun i => J (W i)) d.external α x =
        c * sourceRGRawColorContraction g r d W d.external α x :=
    sourceRGRawColorContraction_rescaleJets g d W G.scale_pos _ _ _
  constructor
  · have hh := hj.1.const_mul c⁻¹
    simp only [hJ, he, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hh
    exact hh
  · intro t ht
    have hh := hj.2 t ht
    simp only [he, ← mul_sub, norm_mul, hn, hSub] at hh
    refine hh.trans_eq ?_
    congr 1
    have hsign (π : Equiv.Perm (Fin d.external)) : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]
    have hT (π : Equiv.Perm (Fin d.external)) :
        (∑' z, KS π z) = ∑ i, ∑' z, jetKernelOneStepKernelMajorant d.family g'.value
          (S (Function.update (fun _ => B) i A)) (Real.sqrt (cΓ * s)) (α ∘ π) (x ∘ π) z := by
      simp_rw [KS, (K π).property.1, ← hupdate]
      exact Summable.tsum_finsetSum fun i _ => hmass π i
    simp only [norm_inv, Complex.norm_natCast, hsign, one_mul, hT,
      sourceRGRescaledColorRowMass, sourceRGAlternatingMarkedRowMass, S]
    simp only [← Finset.mul_sum]
    rw [mul_left_comm ((d.external.factorial : ℝ)⁻¹), Finset.sum_comm]
    rfl

end TiltedIsing.Impl.RG
