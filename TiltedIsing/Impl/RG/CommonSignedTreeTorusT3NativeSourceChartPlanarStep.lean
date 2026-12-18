-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAllocations

/-! # The carry and connected terms of the literal planar source step -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The allocation identity for a raw color datum, including its
original sector and mask. -/
theorem sourceRGRawColorContraction_centered_eq_allocations_of_summable
    {p : Fin 2 → ℝ × ℝ} {k : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum k) (B S : SourceRGRawKernel)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let input (m : Fin k → Bool) (i : Fin k) := if m i then S else B
    (∀ (m : Fin k → Bool) (π : Equiv.Perm (Fin d.external))
      (α : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ),
        Summable (fun z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ) =>
          jetKernelOneStepInputProduct d.family (sourceRGRawMaskedInput d.family d.mask (input m))
            (jetKernelOneStepOccurrences z (α ∘ π) (y ∘ π)) *
            renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z))) →
    sourceRGRawColorContraction g k d (fun _ => sourceRGRawAdd B S) n a x -
      sourceRGRawColorContraction g k d (fun _ => B) n a x =
      ∑ m ∈ Finset.univ.erase (fun _ => false), sourceRGRawColorContraction g k d (input m) n a x := by
  intro input hsum
  by_cases hn : n = d.external
  · subst n
    let bulk := sourceRGRawMaskedInput d.family d.mask (fun _ => B)
    let source := sourceRGRawMaskedInput d.family d.mask (fun _ => S)
    have hadd : sourceRGRawMaskedInput d.family d.mask (fun _ => sourceRGRawAdd B S) =
        fun i => bulk i + source i := by
      funext i α y
      simp only [bulk, source, sourceRGRawMaskedInput, sourceRGRawAdd, Pi.add_apply]
      split_ifs <;> simp
    have hinput (m : Fin k → Bool) :
        sourceRGRawMaskedInput d.family d.mask (input m) =
          fun i => if m i then source i else bulk i := by
      funext i α y
      cases hm : m i <;> simp [input, hm, bulk, source, sourceRGRawMaskedInput]
    have hc (K : Fin k → SourceRGRawKernel) :
        sourceRGRawColorContraction g k d K d.external a x =
          jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
            d.family g.value (sourceRGRawMaskedInput d.family d.mask K) a x := by
      change (if h : d.external = d.external then _ else 0) = _
      rw [dif_pos rfl]
      rfl
    simp only [hc, hadd, hinput]
    exact jetKernelOneStepAlternatingContraction_centered_eq_allocations_of_summable
      (q := d.pairs) (n := d.external) d.family g.value bulk source a x
      (fun m π => by
        let K := fun i => if m i then source i else bulk i
        change Summable (fun z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ) =>
          jetKernelOneStepInputProduct d.family K (jetKernelOneStepOccurrences z (a ∘ π) (x ∘ π)) *
            renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z))
        have hm : sourceRGRawMaskedInput d.family d.mask (input m) = K := hinput m
        rw [← hm]
        exact hsum m π a x)
  · have hz (K : Fin k → SourceRGRawKernel) :
        sourceRGRawColorContraction g k d K n a x = 0 := by
      change (if h : n = d.external then _ else 0) = 0
      rw [dite_eq_right hn]
    simp only [hz, sub_self, Finset.sum_const_zero]

/-- The uncontracted term of the literal source recursion contributes the
incoming source field once. The remaining centered coefficients are sums of
the contracted unary and branching differences. -/
theorem sourceRGSourceFieldDifference_succ_eq_carry_add_contractions_of_summable
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p) {E : Finset CoefficientRgEdge}
    (δ₀ : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (j : ℕ) (A : CoefficientRgFiniteSource E)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let g := sourceRGPairing D shells j
    let B := (sourceRGSourceFreeInput D shells H V₀ j).value
    let S := sourceRGSourceFieldDifference D shells H V₀ δ₀ j A
    let unary (K : SourceRGRawKernel) (z : JetKernelOneStepCanonicalSelfIndex) :=
      sourceRGRawColorContraction g 1 z.datum (fun _ => K) n a x
    let branch (K : SourceRGRawKernel) (r : ℕ) :=
      ∑' d : JetKernelOneStepColorDatum (r + 2),
        (Nat.factorial (r + 2) : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) d (fun _ => K) n a x
    Summable (unary (sourceRGRawAdd B S)) → Summable (unary B) →
    Summable (branch (sourceRGRawAdd B S)) → Summable (branch B) →
    sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1) A n a x =
      (H.normalization j)⁻¹ ^ (n / 2) *
        (S n a x + (∑' z, (unary (sourceRGRawAdd B S) z - unary B z)) +
          ∑' r, (branch (sourceRGRawAdd B S) r - branch B r)) := by
  intro g B S unary branch h₁ h₀ h₂ hB
  change (H.normalization j)⁻¹ ^ (n / 2) *
    (((B n a x + S n a x) + (∑' z, unary (sourceRGRawAdd B S) z) +
        ∑' r, branch (sourceRGRawAdd B S) r) -
      (B n a x + (∑' z, unary B z) + ∑' r, branch B r)) = _
  rw [h₁.tsum_sub h₀, h₂.tsum_sub hB]
  congr 1
  abel

end TiltedIsing.Impl.RG
