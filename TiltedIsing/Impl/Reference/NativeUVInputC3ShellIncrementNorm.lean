-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrement
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity

/-! # Weighted C.3 shell increment after summing both bare orders -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The field coefficient is supported on degrees permitted by the
balanced selections of the bare coupling and the marked sources. -/
theorem nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt
    {r q f : ℕ} (hf : 4*r+2*q < f)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw top h M r χ α j = 0 := by
  let v := nativeUVTorusPotential L width hL hw
  have : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} := by
    constructor
    intro s
    have hcount := referenceUV_bareSelectedCoefficient_count L v χ s j
    omega
  simp [nativeUVC3TopCoefficient, referenceUV_symmetrizeCoefficient, nativeUVC3TopOrderedCoefficient]

/-- With no coupling or source labels a nonempty retained coefficient
vanishes before applying the one-shell bound. -/
theorem nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources
    {f : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin 0 → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
    nativeUVC3TopCoefficient L width hL hw top h M 0 χ α j = 0 := by
  have hf : 0 < f := by
    rcases j with i | i
    · exact (Nat.zero_le i.val).trans_lt i.isLt
    · exact Fin.elim0 i
  exact nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt (by simpa using hf)
    L width hL hw top h M χ α j

private theorem c3SelectedIncrement_point
    {r q d : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hA : 0 < A)
    (hsmall : a/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → Prop) [DecidablePred allowed]
    (hReach : ∀ f, ¬allowed f → ∀ u : U, f-u.val.card < 2) :
    let C := ENNReal.ofReal (25 * (Real.sqrt (1000 * (2 : ℝ)^h)/A)^2)
    let W (f : ℕ) := if allowed f then nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f else 0
    referenceUV_torusSelectedSteinerMass L δ a U
      (fun u χ α => nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j u) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (j u)) ≤
      C * (∑' f, W f) + referenceUV_torusSelectedSteinerMass L δ a U
        (fun u χ α => nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top M h (nativeUVTorusPotential L width hL hw) χ u.val α (j u)) := by
  classical
  intro C W
  by_cases hp : 0 < r+q
  · haveI : Nonempty (Fin (r+q)) := ⟨⟨0,hp⟩⟩
    let K (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h 1 (nativeUVTorusPotential L width hL hw) χ u.val α (j u) -
        nativeUVC3TopShellArityCoefficient (r := r) L hL top M h h 1 (nativeUVTorusPotential L width hL hw) χ u.val α (j u)
    let F (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
      nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top M h (nativeUVTorusPotential L width hL hw) χ u.val α (j u)
    have hk (u : U) χ α : nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j u) -
      nativeUVC3TopCoefficient L width hL hw top h M r χ α (j u) = K u χ α + F u χ α :=
      nativeUVC3TopCoefficient_shellIncrement_eq L width hL hw hL₁ top M h hh hM hv χ u.val α (j u) (r := r)
    have he :
        (fun (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) =>
          nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j u) -
            nativeUVC3TopCoefficient L width hL hw top h M r χ α (j u)) =
        (fun u χ α => K u χ α + F u χ α) := funext fun u => funext fun χ => funext (hk u χ)
    rw [he]
    have hS := nativeUVC3TopShellSingleArity_steinerNorm_le (r := r) L width hL hw hL₁
      top M h hM hv δ hδ (ENNReal.ofReal μ) hμbound a A ha hA hsmall (U) (hU)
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
theorem nativeUVC3TopShellIncrement_summedNorm_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hA : 0 < A)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hsmall : a/A + Real.sqrt (1000 * (2 : ℝ)^h)/A ≤ 4/5)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → ℕ → Prop) [∀ q, DecidablePred (allowed q)]
    (hReach : ∀ r q f, ¬allowed q f → ∀ u : U r q, f-u.val.card < 2) :
    let Γ := 1000 * (2 : ℝ)^h
    let eta := ENNReal.ofReal (μ/Γ)
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f
    let N₁ := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * (if allowed q f then
      nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f else 0)
    eta*N ≤ 1 →
    (∑' r, ∑' q, γ^r * ζ^q * referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j r q u) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (j r q u))) ≤
      ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2) * N₁ + eta*N^2/2 := by
  classical
  intro Γ eta N N₁ hN
  let C := ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2)
  let W (r q f : ℕ) := if allowed q f then nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f else 0
  let B (r q : ℕ) := referenceUV_torusSelectedSteinerMass L δ a (U r q)
    (fun u χ α => nativeUVC3TopNonlinearShellCoefficient (r := r) L hL top M h (nativeUVTorusPotential L width hL hw) χ u.val α (j r q u))
  have hpoint (r q : ℕ) : referenceUV_torusSelectedSteinerMass L δ a (U r q)
      (fun u χ α => nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α (j r q u) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (j r q u)) ≤
      C * (∑' f, W r q f) + B r q :=
    c3SelectedIncrement_point (r := r) L width hL hw hL₁ top M h hh hM hv δ μ a A
      hδ ha hA hsmall hμbound (U r q) (hU r q) (j r q) (allowed q) (hReach r q)
  have hb : (∑' r, ∑' q, γ^r * ζ^q * B r q) ≤ eta*N^2/2 :=
    nativeUVC3TopNonlinearShell_summedNorm_le L width hL hw hL₁ top M h hM hv δ μ a A
      hδ hμ ha hreserve hμbound γ ζ d U hU j hN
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
