-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardGuardedPrefix
public import TiltedIsing.Impl.Reference.C3WardSelectedZeroStop
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm

/-! # The tested fixed-period passage at the native C.3 stop

Remove the UV cutoff on the retained carrier before telescoping the
absorbed shells. The two marks use independent chirality and Fourier
profiles throughout.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock

noncomputable local instance wardFixedFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance wardFixedRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance wardFixedAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance wardFixedAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance wardFixedMul (m : ℕ) : ContinuousMul (Alg m) :=
  NonUnitalSeminormedRing.toContinuousMul

local instance wardFixedSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) := by
  let scalarBound : IsBoundedSMul ℂ (Alg m) :=
    IsBoundedSMul.of_norm_smul_le NormedAlgebra.norm_smul_le
  exact IsBoundedSMul.continuousSMul

private theorem tendsto_wardUVMarkLimit {m : ℕ} (V : ℤ → Alg m)
    (hv : ∀ S, ∃ c, Tendsto (fun N => (basis m).coord S (V N)) atTop (𝓝 c)) :
    Tendsto V atTop (𝓝 (packet7C3UVMarkLimit V)) := by
  have h (S : Finset (Fin (4*m))) : Tendsto (fun N => (basis m).coord S (V N)) atTop
      (𝓝 (limUnder atTop (fun N => (basis m).coord S (V N)))) := by
    obtain ⟨c, hc⟩ := hv S
    simpa only [hc.limUnder_eq] using hc
  simpa only [packet7C3UVMarkLimit, Module.Basis.coord_apply, Module.Basis.sum_repr] using
    (tendsto_finsetSum Finset.univ (fun S _ => (h S).smul (tendsto_const_nhds (x := basis m S))))

private theorem wardMixedScalar_tendsto {m : ℕ} (W : ℤ → Packet7C3MarkedWeight m)
    (w : Packet7C3MarkedWeight m) (hg : scalarPart w.ordinary ≠ 0)
    (h₀ : Tendsto (fun N => scalarPart (W N).ordinary) atTop (𝓝 (scalarPart w.ordinary)))
    (h₁ : Tendsto (fun N => scalarPart (W N).left) atTop (𝓝 (scalarPart w.left)))
    (h₂ : Tendsto (fun N => scalarPart (W N).right) atTop (𝓝 (scalarPart w.right)))
    (h₁₂ : Tendsto (fun N => scalarPart (W N).mixed) atTop (𝓝 (scalarPart w.mixed))) :
    Tendsto (fun N => scalarPart (W N).mixedLog) atTop (𝓝 (scalarPart w.mixedLog)) := by
  rw [Packet7C3MarkedWeight.scalarPart_mixedLog w hg]
  refine ((h₁₂.div h₀ hg).sub ((h₁.div h₀ hg).mul (h₂.div h₀ hg))).congr' ?_
  filter_upwards [h₀.eventually_ne hg] with N hN
  exact (Packet7C3MarkedWeight.scalarPart_mixedLog (W N) hN).symm

private theorem wardTerminalReadout_tendsto {m : ℕ} (C : Fin m → ℂ)
    (V A B D : ℤ → Alg m) (v a b d : Alg m)
    (hv : Tendsto V atTop (𝓝 v)) (ha : Tendsto A atTop (𝓝 a))
    (hb : Tendsto B atTop (𝓝 b)) (hd : Tendsto D atTop (𝓝 d))
    (hg : scalarPart (packet7C3IntegrateMarks C v (a,b,d)).ordinary ≠ 0) :
    Tendsto (fun N => scalarPart (packet7C3IntegrateMarks C (V N) (A N,B N,D N)).mixedLog)
      atTop (𝓝 (scalarPart (packet7C3IntegrateMarks C v (a,b,d)).mixedLog)) := by
  let E (X : Alg m) := expTrunc (substitute X)
  have hE : Continuous E := by
    unfold E expTrunc
    exact continuous_finsetSum _ fun n _ => (continuous_const (y := ((n.factorial : ℂ)⁻¹))).smul
      ((substitute (m := m)).toLinearMap.continuous_of_finiteDimensional.pow n)
  have hSub (X : ℤ → Alg m) (x : Alg m) (hX : Tendsto X atTop (𝓝 x)) :
      Tendsto (fun N => substitute (X N)) atTop (𝓝 (substitute x)) :=
    ((substitute (m := m)).toLinearMap.continuous_of_finiteDimensional.tendsto x).comp hX
  have hRead (X : ℤ → Alg m) (x : Alg m) (hX : Tendsto X atTop (𝓝 x)) :
      Tendsto (fun N => scalarPart (partialWick C (X N))) atTop (𝓝 (scalarPart (partialWick C x))) :=
    (((scalarPart (m := m)).comp (partialWick C)).continuous_of_finiteDimensional.tendsto x).comp hX
  have h := (hE.tendsto v).comp hv
  apply wardMixedScalar_tendsto _ _ hg
  · exact hRead _ _ h
  · exact hRead _ _ (h.mul (hSub A a ha))
  · exact hRead _ _ (h.mul (hSub B b hb))
  · exact hRead _ _ (h.mul ((hSub D d hd).add ((hSub A a ha).mul (hSub B b hb))))

/-- The actual retained Gaussian readout at zero stop is continuous in
the normalized ordinary and two-labelled marked actions on the fixed
carrier, under the limiting vacuum guard. -/
theorem packet7C3WardZeroStop_terminal_tendsto_of_coordinateLimits
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) :
    let a₁ := packet7C3WardPeriodizedFourier G L Jhat₁
    let a₂ := packet7C3WardPeriodizedFourier G L Jhat₂
    let W N := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let W' N := packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂
    let V := gmt20NativePotential (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) packet7Gaussian g 0 L
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂ 0
    let T := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L 0) V A
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (logNormalized (W N).ordinary)) atTop (𝓝 c)) →
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.1) atTop (𝓝 c)) →
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.2.1) atTop (𝓝 c)) →
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.2.2) atTop (𝓝 c)) →
    scalarPart T.ordinary ≠ 0 →
    Tendsto (fun N => scalarPart (W' N).2.mixedLog) atTop
      (𝓝 (packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ 0)) := by
  intro a₁ a₂ W W' V A T hv ha hb hd hT
  have h := wardTerminalReadout_tendsto (packet7C3RetainedCovariance G L 0)
    (fun N => logNormalized (W N).ordinary) (fun N => (W N).normalizedMarks.1)
    (fun N => (W N).normalizedMarks.2.1) (fun N => (W N).normalizedMarks.2.2)
    (packet7C3UVMarkLimit (fun N => logNormalized (W N).ordinary))
    (packet7C3UVMarkLimit (fun N => (W N).normalizedMarks.1))
    (packet7C3UVMarkLimit (fun N => (W N).normalizedMarks.2.1))
    (packet7C3UVMarkLimit (fun N => (W N).normalizedMarks.2.2))
    (tendsto_wardUVMarkLimit _ hv) (tendsto_wardUVMarkLimit _ ha)
    (tendsto_wardUVMarkLimit _ hb) (tendsto_wardUVMarkLimit _ hd) hT
  exact h.comp (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℤ)) atTop atTop)

/-- The normalized UV coordinate limits yield the terminal scalar of the
actual absorbed history at zero stop. The surviving UV scalar is kept as
its own cutoff limit, including the contact term. -/
theorem packet7C3WardZeroStop_eq_uv_add_terminal_of_coordinateLimits
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) (v : ℂ) :
    let a₁ := packet7C3WardPeriodizedFourier G L Jhat₁
    let a₂ := packet7C3WardPeriodizedFourier G L Jhat₂
    let W N := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let W' N := packet7C3WardZeroStopWeights G g L N ω₁ ω₂ Jhat₁ Jhat₂
    let V := gmt20NativePotential (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) packet7Gaussian g 0 L
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂ 0
    let T := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L 0) V A
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (logNormalized (W N).ordinary)) atTop (𝓝 c)) →
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.1) atTop (𝓝 c)) →
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.2.1) atTop (𝓝 c)) →
    (∀ S, ∃ c, Tendsto (fun N => (basis _).coord S (W N).normalizedMarks.2.2) atTop (𝓝 c)) →
    scalarPart T.ordinary ≠ 0 →
    Tendsto (fun N => scalarPart (W' N).1.mixedLog) atTop (𝓝 v) →
    Tendsto (fun N => scalarPart (W' N).1.mixedLog + scalarPart (W' N).2.mixedLog) atTop
      (𝓝 (v + packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ 0)) := by
  intro a₁ a₂ W W' V A T hv ha hb hd hT huv
  exact huv.add (packet7C3WardZeroStop_terminal_tendsto_of_coordinateLimits
    G g L ω₁ ω₂ Jhat₁ Jhat₂ hv ha hb hd hT)

end TiltedIsing.Impl.Reference
