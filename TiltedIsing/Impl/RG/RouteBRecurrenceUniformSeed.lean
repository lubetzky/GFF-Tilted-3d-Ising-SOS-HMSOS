-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSeed
public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformReserves
public import TiltedIsing.Impl.RG.SampledSourceMass

/-! # The observation seed at the common two-cap reserves -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The caps selected by the triangular fee inequalities also pay
the genuine observation seed, uniformly over the annular test class. -/
theorem packet9_twoCapReserves_with_sampledSeed
    {G : KernelChart} {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ δ Q θ α a₀ L₀ L₁ : ℝ}
    {E ET S ST : ℕ → ℝ} (m : ℕ) (e R : ℝ) (T : ℕ × ℕ → ℝ)
    (hCommon : ∀ q, Item5PrescribedExpansion.Item5CommonPredecessorBounds
      G κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ q (E q) (ET q) (S q) (ST q))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (hE : ∀ q, 0 ≤ E q) (hS : ∀ q, 0 ≤ S q) (hα : α < decay (1/4))
    (untouched : ℕ → ℝ → ℝ) (inherited fresh : ℕ → ℝ → ℝ → ℝ) :
    ∃ side cap lower : ℕ → ℝ,
      (∀ q, 1 ≤ lower q ∧ 0 ≤ side q ∧ side q ≤ cap q ∧
        (∀ p < q, cap p ≤ lower q ∧ side p + L₀ ≤ lower q ∧ 18*a₀*side p + L₁ ≤ lower q) ∧
        untouched q (lower q) ≤ (decay (1/4)-α)/8 * side q ∧
        inherited q (lower q) (side q) ≤ (decay (1/4)-α)/8 * cap q ∧
        fresh q (lower q) (side q) ≤ (decay (1/4)-α)/8 * cap q) ∧
      ∀ (P Y : Item5PrescribedExpansion G) {J : ℕ}, 0 < J →
      P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 J →
      Y.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 J →
      P.DifferenceBudget Y κWide (2*b) ρ c₁ cΓ M 0 Q (fun t => Q * decay (1/32)^t) J →
      ∀ a : Fin (m+1) → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles e R T a →
      ∀ k : ℕ+, 1 ≤ (k : ℝ) * infraredScale G.shell J →
        (k : ℝ) * infraredScale G.shell J < 2 →
      ∀ F (i : Σ q : ℕ, Fin (q+1) ↪o Fin (m+1)) t,
        packet9RouteBTailIncomingMass Y P (packet9LatticeProfiles a k ∘ i.2)
          F κ b τ (J+0) t ≤
          ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J i.1 t *
            (if t.isNone then cap i.1 else side i.1) * decay (1/4)^(0:ℕ)) := by
  obtain ⟨B, hB, hSample⟩ := packet9LatticeProfiles_sampledMass_and_pointwise (m := m+1) e R T
  let C q := 2 * B ^ (q + 1) * E q *
    (Q * (1 + (1 - decay (3/4) / decay (1/32))⁻¹) * 2 ^ (1/32 : ℝ))
  let seedSide q := 2 * B ^ (q+1) * S q * G.shell.dStar.val ^ (2 * θ * (q : ℝ))
  let seedMarked q := C q * G.shell.dStar.val ^ (2 * θ * (q : ℝ))
  obtain ⟨side, cap, lower, hChoice⟩ := packet9_twoCapReserves (a₀ := a₀) (L₀ := L₀) (L₁ := L₁)
    hα seedSide seedMarked untouched inherited fresh
  refine ⟨side, cap, lower, ?_, ?_⟩
  · intro q
    obtain ⟨hK, hs, hsc, _, _, hPrev, hu, hi, hf⟩ := hChoice q
    exact ⟨hK, hs, hsc, hPrev, hu, hi, hf⟩
  · intro P Y J hJ hP hY hD a ha k hObs hObs'
    exact packet9RouteB_twoCapSeed_of_commonPredecessors
      (κ := fun _ => κ) (τ := fun _ => τ) (C := C) hCommon hδ hδε hQ hb hB hθ hE hS
      (fun _ => le_rfl) (fun q => (hChoice q).2.2.2.1) (fun q => (hChoice q).2.2.2.2.1)
      P Y hJ hP hY hD a k (fun i => (hSample a ha k i).1) (fun i => (hSample a ha k i).2)
      hObs hObs'

end TiltedIsing.Impl.RG.Weak51
end
