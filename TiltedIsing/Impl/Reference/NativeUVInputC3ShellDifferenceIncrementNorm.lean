-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnaryDifferenceNorm
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellNonlinearDifference
import Mathlib.Tactic

/-! # Cutoff differences of the transported C.3 shell increments -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem c3SelectedIncrementDifference_point
    {r q d : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hA : 0 < A)
    (hsmall : a/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → Prop) [DecidablePred allowed]
    (hReach : ∀ f, ¬allowed f → ∀ u : U, f-u.val.card < 2) :
    let v := nativeUVTorusPotential L width hL hw
    let C := ENNReal.ofReal (25 * (Real.sqrt (1000 * (2 : ℝ)^h)/A)^2)
    let W (f : ℕ) := if allowed f then nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f else 0
    referenceUV_torusSelectedSteinerMass L δ a U
      (fun u χ α => (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j u) -
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j u)) - (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j u) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (j u))) ≤
      C * (∑' f, W f) + referenceUV_torusSelectedSteinerMass L δ a U
        (fun u χ α => nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top' M' h v χ u.val α (j u) -
        nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top M h v χ u.val α (j u)) := by
  classical
  intro v C W
  by_cases hp : 0 < r+q
  · haveI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
    let V (t : NativeUVC3TopDilation) (cut : ℕ) (l : ℤ) (u : U)
        (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      nativeUVC3TopShellArityCoefficient (r := r) L hL t cut l h 1 v χ u.val α (j u)
    let nonlinear (t : NativeUVC3TopDilation) (cut : ℕ) (u : U)
        (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      nativeUVC3TopNonlinearShellCoefficient (r := r) L hL t cut h v χ u.val α (j u)
    let K (u : U) χ α := (V top' M' ((h : ℤ)-1) u χ α - V top M ((h : ℤ)-1) u χ α) -
      (V top' M' h u χ α - V top M h u χ α)
    let F (u : U) χ α := nonlinear top' M' u χ α - nonlinear top M u χ α
    have hk (u : U) χ α :
        (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j u) -
          nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j u)) -
        (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j u) -
          nativeUVC3TopCoefficient L width hL hw top h M r χ α (j u)) =
          K u χ α + F u χ α := by
      rw [nativeUVC3TopCoefficient_shellIncrement_eq L width hL hw hL₁ top' M' h hh
        (hM.trans hcut) hv χ u.val α (j u),
        nativeUVC3TopCoefficient_shellIncrement_eq L width hL hw hL₁ top M h hh hM hv χ u.val α (j u)]
      change (V top' M' ((h : ℤ)-1) u χ α - V top' M' h u χ α + nonlinear top' M' u χ α) -
        (V top M ((h : ℤ)-1) u χ α - V top M h u χ α + nonlinear top M u χ α) = _
      dsimp only [K, F]
      abel
    have he :
        (fun (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) =>
          (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j u) -
            nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j u)) - (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j u) -
            nativeUVC3TopCoefficient L width hL hw top h M r χ α (j u))) =
        (fun u χ α => K u χ α + F u χ α) := funext fun u => funext fun χ => funext (hk u χ)
    rw [he]
    have hS := nativeUVC3TopShellSingleArity_cutoffDifference_steinerNorm_le (r := r) L width hL hw hL₁
      top top' M M' h hM hcut hv δ hδ (ENNReal.ofReal μ) hμbound a A ha hA hsmall (U) (hU)
      j allowed hReach
    change referenceUV_torusSelectedSteinerMass L δ a (U) K ≤ C * (∑' f, W f) at hS
    change _ ≤ _ + referenceUV_torusSelectedSteinerMass L δ a (U) F
    have htri := referenceUV_torusSelectedSteinerMass_add_le (q := q) (d := d) L δ a U K F
    refine le_trans htri ?_
    exact add_le_add_left hS (referenceUV_torusSelectedSteinerMass L δ a U F)
  · have hr : r = 0 := by omega
    have hq : q = 0 := by omega
    subst r q
    unfold referenceUV_torusSelectedSteinerMass
    simp [nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources]

/-- The actual normalized pinned increment consists of the
single-input self-contraction and the nonlinear shell terms.
The reachable single-input degrees may be restricted in the incoming
linear norm, as needed for the irrelevant-sector estimate. -/
theorem nativeUVC3TopShellIncrement_difference_summedNorm_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hA : 0 < A)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hsmall : a/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ B₀ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → ℕ → Prop) [∀ q, DecidablePred (allowed q)]
    (hReach : ∀ r q f, ¬allowed q f → ∀ u : U r q, f-u.val.card < 2) :
    let Γ := 1000 * (2 : ℝ)^h
    let eta := ENNReal.ofReal (μ/Γ)
    let N (t : NativeUVC3TopDilation) (cut : ℕ) := ∑' r, ∑' q, ∑' f,
      γ^r * ζ^q * nativeUVC3TopSteinerInputMass L width hL hw t cut h δ A r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f
    let N₁ := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if allowed q f then
      nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f else 0)
    eta*B₀ ≤ 1 → N top' M' ≤ B₀ → N top M ≤ B₀ →
    (∑' r, ∑' q, γ^r * ζ^q * referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j r q u) -
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j r q u)) - (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j r q u) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (j r q u)))) ≤
      ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2) * N₁ + eta*B₀*D := by
  classical
  intro Γ eta N D N₁ hB hn hn'
  let v := nativeUVTorusPotential L width hL hw
  let C := ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2)
  let W (r q f : ℕ) := if allowed q f then nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A r q f else 0
  let B (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top' M' h v χ u.val α (j r q u) -
        nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top M h v χ u.val α (j r q u))
  have hpoint (r q : ℕ) : referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => (nativeUVC3TopCoefficient L width hL hw top' (h-1) M' r χ α (j r q u) -
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (j r q u)) - (nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j r q u) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (j r q u))) ≤
      C * (∑' f, W r q f) + B r q :=
    c3SelectedIncrementDifference_point (r := r) L width hL hw hL₁ top top' M M' h hh hM hcut hv δ μ a A
      hδ ha hA hsmall hμbound (U r q) (hU r q) (j r q) (allowed q) (hReach r q)
  have hb : (∑' r, ∑' q, γ^r * ζ^q * B r q) ≤ eta*B₀*D :=
    nativeUVC3TopNonlinearShell_difference_summedNorm_le L width hL hw hL₁ top top' M M' h hM hcut hv δ μ a A
      hδ hμ ha hreserve hμbound γ ζ d U hU j B₀ hB hn hn'
  calc
    _ ≤ ∑' r, ∑' q, γ^r * ζ^q * (C * (∑' f, W r q f) + B r q) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hpoint r q)
    _ = C*N₁ + ∑' r, ∑' q, γ^r * ζ^q * B r q := by
      simp_rw [mul_add, ENNReal.tsum_add]
      unfold N₁
      congr 1
      simp_rw [ENNReal.tsum_mul_left]
      calc
        _ = ∑' r, ∑' q, C * (γ^r * ζ^q * ∑' f, W r q f) :=
          tsum_congr fun r => tsum_congr fun q => by ac_rfl
        _ = _ := by simp_rw [ENNReal.tsum_mul_left, W]
    _ ≤ _ := add_le_add_right hb _

end TiltedIsing.Impl.Reference
