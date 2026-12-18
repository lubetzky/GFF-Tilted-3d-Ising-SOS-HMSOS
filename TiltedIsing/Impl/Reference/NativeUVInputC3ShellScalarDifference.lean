-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellDifferenceIncrementNorm

/-! # Signed scalar cutoff differences of the transported C.3 shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The scalar increment comparison of the transported C.3 shells, in common
scale-`h` units with the scale-`h` scalar fugacity. -/
theorem nativeUVC3TopScalarShell_difference_summedVariation_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hA : 0 < A)
    (hreserve : A/Real.sqrt 2 + 4*Real.sqrt (1000*(2 : ℝ)^h) ≤ A)
    (hsmall : (A/Real.sqrt 2)/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hlinear : ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2) ≤ 1/32)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ B : ℝ≥0∞) (q₀ : ℕ) (j₀ : Fin q₀) :
    let eta := ENNReal.ofReal (μ/(1000*(2 : ℝ)^h))
    let N (t : NativeUVC3TopDilation) (cut : ℕ) := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * nativeUVC3TopSteinerInputMass L width hL hw t cut h δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f
    eta*B ≤ 1 → N top' M' ≤ B → N top M ≤ B →
    (∑' r, γ^r * ζ^q₀ * ∑ χ : Fin q₀ → Bool,
      ∑ α : Fin 0 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        ((nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (.inr j₀) -
          nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr j₀)) -
         (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j₀) -
          nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j₀))).variation) ≤
      ((1/32 : ℝ≥0∞) + eta*B)*D := by
  classical
  intro eta N D hB hn hn'
  let d (_ _ : ℕ) := 0
  let u₀ : Finset (Fin (2*0)) := ∅
  let U (_ q : ℕ) : Finset (Finset (Fin (2*d 0 q))) := if q = q₀ then {u₀} else ∅
  have hq (r q : ℕ) (u : U r q) : q = q₀ := by
    by_contra hn
    have he : U r q = ∅ := by simp [U, hn]
    have hz : u.val ∈ (∅ : Finset _) := by rw [← he]; exact u.property
    exact Finset.notMem_empty _ hz
  have hmember (r q : ℕ) (u : U r q) : u.val = u₀ := by
    have he : U r q = {u₀} := by simp [U, hq r q u]
    have hz : u.val ∈ ({u₀} : Finset _) := by rw [← he]; exact u.property
    exact Finset.mem_singleton.mp hz
  have hU (r q : ℕ) : Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))) := by
    intro a ha b hb _
    exact (hmember r q ⟨a,ha⟩).trans (hmember r q ⟨b,hb⟩).symm
  let j (r q : ℕ) (u : U r q) : Fin u.val.card ⊕ Fin q :=
    .inr (Fin.cast (hq r q u).symm j₀)
  let a := A/Real.sqrt 2
  have ha : 0 ≤ a := by unfold a; positivity
  let I (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j r q u) -
      nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j r q u)) -
      (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j r q u) -
      nativeUVC3TopCoefficient L width hL hw top h M r χ α (j r q u)))
  have hi := nativeUVC3TopShellIncrement_difference_summedNorm_le L width hL hw hL₁
    top top' M M' h hh hM hcut hv δ μ a A
    hδ hμ ha hA hreserve hsmall hμbound γ ζ B d U hU j (fun _ _ => True)
    (fun _ _ _ hf => False.elim (hf trivial)) hB hn hn'
  simp only [ite_true] at hi
  have hzero (r q : ℕ) (hn : q ≠ q₀) : I r q = 0 := by
    have emptySelection : IsEmpty (U r q) := ⟨fun u => hn (hq r q u)⟩
    unfold I referenceUV_torusSelectedSteinerMass
    exact Fintype.sum_empty _
  have hdiag (r : ℕ) : I r q₀ =
      ∑ χ : Fin q₀ → Bool, ∑ α : Fin 0 → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        ((nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (.inr j₀) -
          nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr j₀)) -
         (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (.inr j₀) -
          nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr j₀))).variation := by
    let u : U r q₀ := ⟨u₀, by simp [U]⟩
    letI singleSelection : Unique (U r q₀) := ⟨⟨u⟩, fun k => Subtype.ext (hmember r q₀ k)⟩
    unfold I referenceUV_torusSelectedSteinerMass
    rw [Fintype.sum_unique]
    change ENNReal.ofReal (a^(0 : ℕ)) * _ = _
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    have hj : j r q₀ u = Sum.inr j₀ := by simp [j]
    change (∑ χ : Fin q₀ → Bool, ∑ α : Fin 0 → Bool × Bool, ∫⁻ x,
      referenceUV_torusSteinerWeight L δ x ∂
        ((nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j r q₀ u) -
          nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j r q₀ u)) -
         (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j r q₀ u) -
          nativeUVC3TopCoefficient L width hL hw top h M r χ α (j r q₀ u))).variation) = _
    rw [hj]
    rfl
  have hI : (∑' r, ∑' q, γ^r * ζ^q * I r q) ≤
      ENNReal.ofReal (25*(Real.sqrt (1000*(2 : ℝ)^h)/A)^2)*D + eta*B*D := hi
  have hs (r : ℕ) : (∑' q, γ^r * ζ^q * I r q) = γ^r * ζ^q₀ * I r q₀ :=
    tsum_eq_single q₀ (fun q hn => by rw [hzero r q hn, mul_zero])
  simp_rw [hs, hdiag] at hI
  rw [add_mul]
  exact hI.trans (add_le_add_left (mul_le_mul' hlinear le_rfl) _)

end TiltedIsing.Impl.Reference
