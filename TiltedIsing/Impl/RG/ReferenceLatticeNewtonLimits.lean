-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceTraceLimit
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-! # Convergence of elementary symmetric functions from power traces -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- For finite families whose positive power sums converge, each elementary
symmetric function converges. The finite index type may vary with the cutoff. -/
theorem referenceLattice_elementarySymmetric_tendsto_of_traces
    (σ : ℕ → Type) [∀ N, Fintype (σ N)] (f : ∀ N, σ N → ℂ)
    (h : ∀ k : ℕ, 0 < k → ∃ c : ℂ,
      Tendsto (fun N => ∑ i, f N i ^ k) atTop (𝓝 c)) :
    ∀ k : ℕ, ∃ c : ℂ, Tendsto (fun N =>
      MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ k)) atTop (𝓝 c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨1, by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))⟩
    · have hp : 0 < k := Nat.pos_of_ne_zero hk
      let I := (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k)
      have he : ∀ a ∈ I, ∃ c : ℂ, Tendsto (fun N =>
          MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ a.1)) atTop (𝓝 c) := by
        intro a ha
        exact ih a.1 (Finset.mem_filter.mp ha).2
      have ht : ∀ a ∈ I, ∃ c : ℂ, Tendsto (fun N => ∑ i, f N i ^ a.2) atTop (𝓝 c) := by
        intro a ha
        apply h
        have ha' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        have ha'' := (Finset.mem_filter.mp ha).2
        omega
      have heall : ∀ a, ∃ c : ℂ, a ∈ I → Tendsto (fun N =>
          MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ a.1)) atTop (𝓝 c) := by
        intro a
        by_cases ha : a ∈ I
        · obtain ⟨c, hc⟩ := he a ha
          exact ⟨c, fun _ => hc⟩
        · exact ⟨0, fun hc => False.elim (ha hc)⟩
      have htall : ∀ a, ∃ c : ℂ, a ∈ I → Tendsto (fun N =>
          ∑ i, f N i ^ a.2) atTop (𝓝 c) := by
        intro a
        by_cases ha : a ∈ I
        · obtain ⟨c, hc⟩ := ht a ha
          exact ⟨c, fun _ => hc⟩
        · exact ⟨0, fun hc => False.elim (ha hc)⟩
      choose e he' using heall
      choose t ht' using htall
      let L : ℂ := (-1) ^ (k + 1) * ∑ a ∈ I, (-1) ^ a.1 * e a * t a
      have hlim : Tendsto (fun N => (-1 : ℂ) ^ (k + 1) * ∑ a ∈ I,
          (-1 : ℂ) ^ a.1 * MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ a.1) *
            ∑ i, f N i ^ a.2) atTop (𝓝 L) := by
        apply Tendsto.const_mul
        apply tendsto_finset_sum
        intro a ha
        exact ((he' a ha).const_mul _).mul (ht' a ha)
      have hidentity (N : ℕ) : (k : ℂ) *
          MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ k) =
          (-1 : ℂ) ^ (k + 1) * ∑ a ∈ I,
            (-1 : ℂ) ^ a.1 * MvPolynomial.aeval (f N) (MvPolynomial.esymm (σ N) ℂ a.1) *
              ∑ i, f N i ^ a.2 := by
        have hh := congrArg (MvPolynomial.aeval (f N))
          (MvPolynomial.mul_esymm_eq_sum (σ N) ℂ k)
        simpa [I, MvPolynomial.psum] using hh
      refine ⟨L / k, ?_⟩
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hh := hlim.div_const (k : ℂ)
      convert hh using 1
      funext N
      rw [← hidentity N]
      field_simp

end TiltedIsing.Impl.RG
