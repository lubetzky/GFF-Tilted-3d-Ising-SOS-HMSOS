-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.Reference.LatticeMixedRoot
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

/-! # Summing signed connected families in the square chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Split the one-changed-vertex majorant with the source in slot zero.
The remaining terms keep their ordinary labels. -/
theorem nativeSquareRooted_telescope_split {n : ℕ}
    (e Δ : Fin n → ℝ≥0∞) (b Δb : ℝ≥0∞) :
    (∑ l : Fin (n+1), ∏ k, if k = l then Fin.cons Δb Δ k else Fin.cons b e k) =
      b * (∑ l : Fin n, ∏ k, if k = l then Δ k else e k) + Δb * ∏ k, e k := by
  classical
  rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
  simp only [ite_true, Fin.cons_zero, Fin.succ_ne_zero, ite_false, Fin.cons_succ]
  have hSlot (l : Fin n) :
      (∏ k : Fin (n+1), if k = l.succ then Fin.cons Δb Δ k else Fin.cons b e k) =
        b * ∏ k : Fin n, if k = l then Δ k else e k := by
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_inj, Ne.symm (Fin.succ_ne_zero l)]
  simp only [hSlot, ← Finset.mul_sum, add_comm]

/-- The source slot can range over an entire labelled family. Sum its
unvaried and varied masses independently, preserving the triangular
ordinary-to-source bound. -/
theorem nativeSquareRootedConnected_mass_le_of_tupleRows
    {I H : Type*} (e Δ : I → ℝ≥0∞) (b Δb : H → ℝ≥0∞)
    (θ C : ℝ≥0∞) (hsmall : θ * (∑' i, e i) ≤ 1/2)
    (mass diff : (n : ℕ) → H → (Fin (n+1) → I) → ℝ≥0∞)
    (hMass : ∀ n h p, mass n h p ≤
      4 * (C * b h) * θ^(n+1) * ∏ k, e (p k))
    (hDiff : ∀ n h p, diff n h p ≤
      4 * (C * b h) * θ^(n+1) *
        (∑ l : Fin (n+1), ∏ k, if k = l then Δ (p k) else e (p k)) +
      4 * (C * Δb h) * θ^(n+1) * ∏ k, e (p k)) :
    let E := ∑' i, e i
    let D := ∑' i, Δ i
    let B := ∑' h, b h
    let ΔB := ∑' h, Δb h
    (∑' n, ∑' h, ∑' p, mass n h p) ≤ C * (8 * θ * B * E) ∧
    (∑' n, ∑' h, ∑' p, diff n h p) ≤ C * (32 * θ * B * D + 8 * θ * E * ΔB) := by
  classical
  intro E D B ΔB
  let a (n : ℕ) (p : Fin (n+1) → I) := θ^(n+1) * ∏ k, e (p k)
  let da (n : ℕ) (p : Fin (n+1) → I) := θ^(n+1) *
    ∑ l : Fin (n+1), ∏ k, if k = l then Δ (p k) else e (p k)
  let M n p := ∑' h, mass n h p
  let F n p := ∑' h, diff n h p
  have hM (n : ℕ) (p : Fin (n+1) → I) : M n p ≤ 4 * (C*B) * a n p := by
    calc
      _ ≤ ∑' h, (4*C*a n p) * b h := ENNReal.tsum_le_tsum fun h =>
        (hMass n h p).trans_eq (by dsimp [a]; ac_rfl)
      _ = _ := by rw [ENNReal.tsum_mul_left]; dsimp [B]; ac_rfl
  have hF (n : ℕ) (p : Fin (n+1) → I) :
      F n p ≤ 4*(C*B)*da n p + 4*(C*ΔB)*a n p := by
    calc
      _ ≤ ∑' h, ((4*C*da n p)*b h + (4*C*a n p)*Δb h) :=
        ENNReal.tsum_le_tsum fun h =>
          (hDiff n h p).trans_eq (by dsimp [a, da]; congr 1 <;> ac_rfl)
      _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        dsimp [B, ΔB]
        congr 1 <;> ac_rfl
  let M' n p := 4*(C*ΔB)*a n p
  let F' n p := 4*(C*B)*da n p
  have hM' := (nativeJetFixedSource_sum_le_of_rootedRows e Δ θ (C*ΔB) hsmall
    M' (fun _ _ => 0) (fun _ _ => le_of_eq (by dsimp [M', a]; ac_rfl)) (fun _ _ => zero_le)).1
  have ⟨hTotal, hVariation⟩ := nativeJetFixedSource_sum_le_of_rootedRows e Δ θ (C*B) hsmall
    M F' (fun n p => (hM n p).trans_eq (by dsimp [a]; ac_rfl))
    (fun _ _ => le_of_eq (by dsimp [F', da]; ac_rfl))
  constructor
  · have hSwap (n : ℕ) : (∑' h, ∑' p, mass n h p) = ∑' p, M n p := ENNReal.tsum_comm
    simp_rw [hSwap]
    exact hTotal.trans_eq (by dsimp [E]; ac_rfl)
  · have hSwap (n : ℕ) : (∑' h, ∑' p, diff n h p) = ∑' p, F n p := ENNReal.tsum_comm
    simp_rw [hSwap]
    calc
      _ ≤ ∑' n, ∑' p, (F' n p + M' n p) := ENNReal.tsum_le_tsum fun n =>
        ENNReal.tsum_le_tsum (hF n)
      _ ≤ _ := by
        simp_rw [ENNReal.tsum_add]
        exact (add_le_add hVariation hM').trans_eq (by simp only [mul_add, E, D]; congr 1 <;> ac_rfl)

private theorem hasSum_doubleSigma {P : ℕ → Type*} {J : ∀ n, P n → Type*}
    (row : (Σ n, Σ p : P n, J n p) → ℂ) (hS : Summable row)
    (value : ∀ n, P n → ℂ)
    (hTuple : ∀ n p, HasSum (fun k : J n p => row ⟨n,p,k⟩) (value n p)) :
    HasSum row (∑' n, ∑' p : P n, value n p) := by
  have hOrder (n : ℕ) : HasSum (fun l : Σ p : P n, J n p => row ⟨n,l⟩)
      (∑' p : P n, value n p) := by
    have hs : Summable (fun l : Σ p : P n, J n p => row ⟨n,l⟩) := hS.sigma_factor n
    have ht := hs.hasSum.sigma (hTuple n)
    rw [ht.tsum_eq]
    exact hs.hasSum
  have ht := hS.hasSum.sigma hOrder
  rw [ht.tsum_eq]
  exact hS.hasSum

/-- Group all post-trim reads by their tuple, then by their order. The
mass bound supplies absolute convergence on the common signed label
set and the tuple identities keep the finite contacts in the sum. -/
theorem nativeSquareConnected_hasSum_of_tupleReads
    {P : ℕ → Type*} {J : ∀ n, P n → Type*} {m : ℕ}
    (c L T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hr : 0 < r)
    (j : ℕ) (a : ℂ) (u : Finset (Fin (4 * irDim c L))) (hu : u.Nonempty)
    (f : (Σ n, Σ p : P n, J n p) → ℕ)
    (β : ∀ k, Fin (f k) → Bool × Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (hdirs : ∀ k l, (dirs k l).length ≤ 2)
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation]
    (hMass : (∑' n, ∑' p : P n, ∑' k : J n p, nativeJetMass T κ ρ r r
      (dirs ⟨n,p,k⟩) (U ⟨n,p,k⟩)) < ⊤) :
    let Q := nativeReceivingLowModeProjection c L j
    let read := (basis _).coord u
    let row k := read (Q (nativeSuccessorPairedJetWord c L T a (β k) (dirs k) (U k)))
    (∀ Y, read (Q Y) = read Y) →
    ∀ (raw contact : ∀ n, P n → ℂ),
      (∀ n p, HasSum (fun k : J n p => row ⟨n,p,k⟩) (raw n p - contact n p)) →
      HasSum row (∑' n, ∑' p : P n, (raw n p - contact n p)) := by
  intro Q read row hMask raw contact hTuple
  have hFinite : nativeJetFamilyMass f T κ ρ r r dirs U < ⊤ := by
    unfold nativeJetFamilyMass
    simp_rw [ENNReal.tsum_sigma']
    exact hMass
  have hAbs := summable_norm_nativeSuccessorPairedJetCoord_of_mass f c L T κ ρ r r
    hκ hρ hr a u hu β dirs hdirs U hFinite
  have hRow (k : Σ n, Σ p : P n, J n p) :
      row k = nativeSuccessorPairedJetCoord c L T a u (β k) (dirs k) (U k) := by
    unfold row
    rw [hMask]
    exact coord_nativeSuccessorPairedJetWord ..
  have hS : Summable row := (funext hRow).symm ▸ hAbs.of_norm
  exact hasSum_doubleSigma row hS (fun n p => raw n p - contact n p) hTuple

end TiltedIsing.Impl.Reference.Packet7R1
