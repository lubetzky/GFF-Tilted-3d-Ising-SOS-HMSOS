-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumGuard
import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourceVacuum
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen

/-! # A common finite-cutoff Ward vacuum disc for the C.3 charts -/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- All C.3 charts use the same normalized profile in the canonical
zero-stop vacuum. The radius precedes the chart and period. -/
theorem packet7C3WardZeroStop_vacuum_eventually_ne_zero_on_family_disc
    (G₀ : AdaptedInfraredCutoffData)
    (hχ₀ : ∀ q, G₀.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    ∃ ε > (0 : ℝ), ∀ (G : AdaptedInfraredCutoffData),
      (∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q)) → ∀ L : ℝ, 1 ≤ L →
      ∀ᶠ N : ℕ in atTop,
        ∀ (g : ℂ), ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ ε →
          ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
            let W := packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂
            scalarPart W.1.ordinary ≠ 0 → scalarPart W.2.ordinary ≠ 0 := by
  let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {S}
  have hvol : ∀ B ∈ K, referenceLatticeVolume B = 1 := by
    intro B hB
    rw [show B = S from hB]
    simp [S, referenceLatticeVolume]
  have hV : ReferenceLatticeWardHasGaussianWidth V 1 :=
    referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one
  obtain ⟨ε,hε,H⟩ := referenceLatticeWardVacuum_unitCarrier_eventually_norm_ge_of_gaussianWidth
    V hV zero_lt_one le_rfl G₀.shell.referenceLatticeProfile K isCompact_singleton hvol
  refine ⟨ε,hε,?_⟩
  intro G hχ L hL'
  have hProfile : G₀.shell.referenceLatticeProfile = G.shell.referenceLatticeProfile := by
    have heq : G₀.shell.referenceLatticeProfile.chi = G.shell.referenceLatticeProfile.chi :=
      funext fun q => (hχ₀ q).trans (hχ q).symm
    generalize G₀.shell.referenceLatticeProfile = A at heq ⊢
    generalize G.shell.referenceLatticeProfile = B at heq ⊢
    cases A
    cases B
    cases heq
    rfl
  have hL : 0 < L := zero_lt_one.trans_le hL'
  have hB := referenceLattice_smul_one_det_ne_zero hL.ne'
  have hlimit (g : ℂ) (s : ℝ) (hs : (s • S).det ≠ 0) (N : ℕ)
      (heq : s = L) :
      referenceLatticeTorusPartition G.shell.referenceLatticeProfile (s • S) hs N
        (g / ((packet7C3Parameters G).discriminant : ℂ))
        (fun k => V.adaptedPotentialFourier (referenceLatticePeriodicMomentum (s • S) k)) ∅ =
      referenceLatticeTorusPartition G.shell.referenceLatticeProfile (L • 1) hB N
        (g / ((packet7C3Parameters G).discriminant : ℂ))
        (gmt20NativeUVTransfer packet7Gaussian L) ∅ := by
    subst s
    have hv : (fun k => V.adaptedPotentialFourier (referenceLatticePeriodicMomentum (L • S) k)) =
        gmt20NativeUVTransfer packet7Gaussian L := by
      funext k
      exact packet7C3WardGaussian_eq_native P 1 zero_lt_one L hL k
    rw [hv]
  obtain ⟨d,hd,hdN⟩ := H S (by rfl) (L ^ 2) (one_le_pow₀ hL')
    (referenceLattice_smul_one_det_ne_zero (Real.sqrt_pos.mpr (pow_pos hL 2)).ne')
  filter_upwards [hdN] with N hN
  intro g hg ω₁ ω₂ Jhat₁ Jhat₂ W hW
  have hbound := hN (g / ((packet7C3Parameters G).discriminant : ℂ)) hg
  rw [hProfile, hlimit g _ _ _ (Real.sqrt_sq hL.le)] at hbound
  rw [packet7C3WardZeroStop_vacuum_eq_div_of_uvGuard G hχ g L hL hB N ω₁ ω₂ Jhat₁ Jhat₂ hW]
  exact div_ne_zero (norm_pos_iff.mp (hd.trans_le hbound)) hW

end TiltedIsing.Impl.Reference
