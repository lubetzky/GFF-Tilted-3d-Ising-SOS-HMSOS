-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthCenteredSymbol
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- A centered sampled marginal in lattice field order gives the unsigned
native carry symbol with the outgoing field divisor applied. -/
theorem shortLag_signedReceivingSymbol_of_centered
    {p : Fin 2 → ℝ × ℝ} (J K N : JetKernel p) (ζ : ℂ)
    (hRaw : ∀ k (α : Fin (2*k+2) → Fin 4) (q : Fin (2*k+2) → ℝ × ℝ),
      K.symbol (2*k+1) α q = ((N.smul (-1)).normalize ζ).symbol (2*k+1) α q)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ)
    (hTrim : J.symbol (n+1) α q = K.symbol (n+1) α q -
      if n = 0 then K.symbol (n+1) α 0 else 0) :
    (J.smul (-1)).symbol (n+1) α q = ζ⁻¹ ^ ((n+2)/2) *
      (N.symbol (n+1) α q - if n = 0 then N.symbol (n+1) α 0 else 0) := by
  have hNorm (u : Fin (n+2) → ℝ × ℝ) :
      K.symbol (n+1) α u = ζ⁻¹ ^ ((n+2)/2) * -(N.symbol (n+1) α u) := by
    by_cases hEven : Even (n+2)
    · obtain ⟨r, hr⟩ := hEven
      have hn : n = 2*(r-1) := by omega
      subst n
      rw [hRaw, JetKernel.symbol_normalize, JetKernel.symbol_smul, neg_one_mul]
    · rw [K.symbol_eq_zero_of_not_supported (n+1) α u (fun h => hEven h.2.1),
        N.symbol_eq_zero_of_not_supported (n+1) α u (fun h => hEven h.2.1), neg_zero, mul_zero]
  rw [JetKernel.symbol_smul, hTrim, hNorm q, hNorm 0]
  split_ifs <;> ring

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
