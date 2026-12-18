-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardNormalizedMarksCompact
public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.RG.WardRowFamilyStemContinuity
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG.Weak51

noncomputable local instance wardProfileLimitFinite (m : ℕ) :
    FiniteDimensional ℂ (Alg m) := Module.Finite.of_basis (basis m)

noncomputable local instance wardProfileLimitRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance wardProfileLimitAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance wardProfileLimitAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance wardProfileLimitSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) := by
  let scalarBound : IsBoundedSMul ℂ (Alg m) :=
    IsBoundedSMul.of_norm_smul_le NormedAlgebra.norm_smul_le
  exact IsBoundedSMul.continuousSMul

/-- Coordinate convergence in the finite exterior basis gives convergence
to the coordinatewise ultraviolet mark limit. -/
theorem wardUVMarkLimit_tendsto_of_coordinateLimits {m : ℕ} (V : ℤ → Alg m)
    (hV : ∀ S, ∃ c, Tendsto (fun N => (basis m).coord S (V N)) atTop (𝓝 c)) :
    Tendsto V atTop (𝓝 (packet7C3UVMarkLimit V)) := by
  have h (S : Finset (Fin (4*m))) : Tendsto (fun N => (basis m).coord S (V N)) atTop
      (𝓝 (limUnder atTop (fun N => (basis m).coord S (V N)))) := by
    obtain ⟨c, hc⟩ := hV S
    simpa only [hc.limUnder_eq] using hc
  simpa only [packet7C3UVMarkLimit, Module.Basis.coord_apply, Module.Basis.sum_repr] using
    (tendsto_finsetSum Finset.univ (fun S _ =>
      (h S).smul (tendsto_const_nhds (x := basis m S))))

/-- The tested mixed Ward marks converge in the full exterior algebra on
the compact chart, not only coordinate by coordinate. -/
theorem packet8WardUV_normalizedMixed_tendstoAlg_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Set.Icc lo hi →
      d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ᶠ L : ℝ in atTop,
          Tendsto
            (fun N : ℤ => (packet7C3WardUVWeight D (g : ℂ) L N
              (packet8ChiralitySign a) (packet8ChiralitySign b)
              (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
              (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))).normalizedMarks.2.2)
            atTop
            (𝓝 (packet7C3UVMarkLimit (fun N : ℤ =>
              (packet7C3WardUVWeight D (g : ℂ) L N
                (packet8ChiralitySign a) (packet8ChiralitySign b)
                (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
                (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))).normalizedMarks.2.2))) := by
  obtain ⟨R, hR, H⟩ := packet8WardUV_normalizedMixed_tendsto_on_compact
    (hi := hi) hlo hd₀ ε hε hsmall
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc g r hg a b ψ J₁ J₂ hTests
  let c := packet7InitialRadius D
  filter_upwards [H D hWidth hDisc g r hg a b ψ J₁ J₂ hTests] with L hCoords
  dsimp only at hCoords
  let a₁ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
  let a₂ := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
  let W (N : ℤ) := packet7C3WardUVWeight D (g : ℂ) L N
    (packet8ChiralitySign a) (packet8ChiralitySign b) a₁ a₂
  have hScalar (N : ℤ) : scalarPart (W N).normalizedMarks.2.2 = 0 := by
    change scalarPart ((W N).mixedLog -
      algebraMap ℂ (Alg (irDim c L)) (scalarPart (W N).mixedLog)) = 0
    rw [map_sub, scalarPart_algebraMap, sub_self]
  have hCoord : ∀ S : Finset (Fin (4 * irDim c L)),
      ∃ d, Tendsto (fun N : ℤ => (basis _).coord S (W N).normalizedMarks.2.2)
        atTop (𝓝 d) := by
    intro S
    by_cases hS : S.Nonempty
    · exact hCoords S hS
    · have hS' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      refine ⟨0, ?_⟩
      have hCoordZero (N : ℤ) : (basis _).coord ∅ (W N).normalizedMarks.2.2 = 0 := by
        change scalarPart (W N).normalizedMarks.2.2 = 0
        exact hScalar N
      exact tendsto_const_nhds.congr'
        (Eventually.of_forall fun N => (hCoordZero N).symm)
  simpa only [a₁, a₂, W] using
    wardUVMarkLimit_tendsto_of_coordinateLimits (fun N => (W N).normalizedMarks.2.2) hCoord

end TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open Filter
open scoped NNReal SchwartzMap
open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

noncomputable local instance stemLimitFinite (D : AdaptedInfraredCutoffData) (L : ℝ) :
    FiniteDimensional ℂ (Field D L) := Module.Finite.of_basis (basis _)

noncomputable local instance stemLimitRing (D : AdaptedInfraredCutoffData) (L : ℝ) :
    NormedRing (Field D L) :=
  TiltedIsing.Impl.RG.firstSourceFiniteAlgebraNormedRing (Field D L)

noncomputable local instance stemLimitAlgebra (D : AdaptedInfraredCutoffData) (L : ℝ) :
    NormedAlgebra ℂ (Field D L) :=
  TiltedIsing.Impl.RG.firstSourceFiniteAlgebraNormedAlgebra (Field D L)

local instance stemLimitTopologicalAddGroup (D : AdaptedInfraredCutoffData) (L : ℝ) :
    IsTopologicalAddGroup (Field D L) := SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance stemLimitContinuousSMul (D : AdaptedInfraredCutoffData) (L : ℝ) :
    ContinuousSMul ℂ (Field D L) :=
  (IsBoundedSMul.of_norm_smul_le
    (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Field D L))).continuousSMul

/-- Every fixed propagated incoming readout inherits the compact tested UV
limit of the mixed mark. This identifies its cutoff limit before any norm
estimate is applied. -/
theorem packet8WardUV_stem_tendsto_on_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Set.Icc lo hi →
      d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (g r : ℝ), ‖(g : ℂ)‖₊ < R →
      ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ)
        (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        ∀ (depth : ℕ) (retained : Bool), ∀ᶠ L : ℝ in atTop,
          Tendsto
            (fun N : ℤ => stem D g L retained depth 0
              ((packet7C3WardUVWeight D (g : ℂ) L N
                (packet8ChiralitySign a) (packet8ChiralitySign b)
                (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
                (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))).normalizedMarks.2.2))
            atTop
            (𝓝 (stem D g L retained depth 0
              (packet7C3UVMarkLimit (fun N : ℤ =>
                (packet7C3WardUVWeight D (g : ℂ) L N
                  (packet8ChiralitySign a) (packet8ChiralitySign b)
                  (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
                  (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))).normalizedMarks.2.2)))) := by
  obtain ⟨R, hR, H⟩ := packet8WardUV_normalizedMixed_tendstoAlg_on_compact
    (hi := hi) hlo hd₀ ε hε hsmall
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc g r hg a b ψ J₁ J₂ hTests depth retained
  filter_upwards [H D hWidth hDisc g r hg a b ψ J₁ J₂ hTests] with L hMark
  exact (continuous_stem D g L retained depth 0).tendsto _ |>.comp hMark

end TiltedIsing.Impl.RG.Weak51.WardMerger

end
