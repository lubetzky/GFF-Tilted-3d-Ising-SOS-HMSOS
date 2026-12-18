-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GMT20FiniteWardObservables
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Two-bilinear observables in the GMT20 reference model

GMT20 (4.3), (4.7), (4.9)–(4.12) and (4.15)–(4.16).
The finite-volume covariance, Fourier measure, chart and quartic
normalization are inherited from the native Ward observables.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG
open Grassmann

/-- The ordered bilinear of GMT20 (4.10). The two labels agree for a
density and are opposite for a mass insertion. -/
@[expose] noncomputable def referenceTwoEdgeBilinear
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (mass chirality : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  gmt20WardField P L hL N true chirality x *
    gmt20WardField P L hL N false (if mass then !chirality else chirality) x

/-- The connected logarithmic coefficient for two separately marked
sources in (4.15). The product subtraction uses the same finite
partition function as the two-source expectation. -/
@[expose] noncomputable def referenceTwoEdgeCovariance
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (mass chirality otherChirality : Bool) (x : ℝ × ℝ) : ℂ :=
  let A := referenceTwoEdgeBilinear P L hL N mass chirality x
  let B := referenceTwoEdgeBilinear P L hL N mass otherChirality 0
  let W := gmt20WardInsertion P L hL N
  W (A * B) / W 1 - W A * W B / (W 1) ^ 2

/-- The separated-point interpretation of (4.16). The UV limit is
taken at fixed volume and within the nonzero partition domain. -/
@[expose] def ReferenceTwoEdgeCutoffLimit (P : GMT20WardTorusParameters)
    (mass chirality otherChirality : Bool) (x : ℝ × ℝ) (S : ℂ) : Prop :=
  ∃ U : Set.Ici (1 : ℝ) → ℂ,
    (∀ᶠ L : Set.Ici (1 : ℝ) in atTop, ∃ hL : 0 < (L : ℝ),
      (∀ᶠ N in atTop, gmt20WardInsertion P L hL N 1 ≠ 0) ∧
      Tendsto (fun N => referenceTwoEdgeCovariance P L hL N mass chirality otherChirality x)
        atTop (𝓝 (U L))) ∧ Tendsto U atTop (𝓝 S)

/-- A separated-point observable has at most one iterated limit with
the finite covariance and partition prescription above. -/
theorem referenceTwoEdgeCutoffLimit_unique
    {P : GMT20WardTorusParameters} {mass chirality otherChirality : Bool}
    {x : ℝ × ℝ} {S T : ℂ}
    (hS : ReferenceTwoEdgeCutoffLimit P mass chirality otherChirality x S)
    (hT : ReferenceTwoEdgeCutoffLimit P mass chirality otherChirality x T) :
    S = T := by
  obtain ⟨U, hU, hUlim⟩ := hS
  obtain ⟨V, hV, hVlim⟩ := hT
  have heq : U =ᶠ[atTop] V := by
    filter_upwards [hU, hV] with L hUL hVL
    obtain ⟨_, _, hUL⟩ := hUL
    obtain ⟨_, _, hVL⟩ := hVL
    exact tendsto_nhds_unique hUL hVL
  exact tendsto_nhds_unique (hUlim.congr' heq) hVlim

/-- The physical Dirac symbol in (4.3)–(4.4), read using the
determinant-one chart and the covariance factor √Δ. -/
@[expose] noncomputable def referenceTwoEdgePhysicalDispersion
    (P : GMT20WardTorusParameters) (chirality : Bool) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt P.discriminant.val : ℂ) *
    referenceDensityDiracDispersion chirality
      (((P.momentumChart.symm p).1 : ℂ) + Complex.I * ((P.momentumChart.symm p).2 : ℂ))

/-- The coordinate `ω(β̄_ω x₁ − ᾱ_ω x₂)` under (4.17). -/
@[expose] noncomputable def referenceTwoEdgePhi
    (P : GMT20WardTorusParameters) (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  (if chirality then 1 else -1) *
    (referenceTwoEdgePhysicalDispersion P chirality (0, 1) * (x.1 : ℂ) -
      referenceTwoEdgePhysicalDispersion P chirality (1, 0) * (x.2 : ℂ))

/-- The anomaly parameter in GMT20 (4.18). The quartic coefficient
here is the bare parameter of the continuum model, called λ∞ there. -/
@[expose] noncomputable def referenceTwoEdgeTau (P : GMT20WardTorusParameters) : ℝ :=
  -P.bareQuartic / (4 * P.discriminant.val * Real.pi)

/-- The mass exponent of GMT20 (4.20). -/
@[expose] noncomputable def referenceTwoEdgeNu (P : GMT20WardTorusParameters) : ℝ :=
  (1 - referenceTwoEdgeTau P) / (1 + referenceTwoEdgeTau P)

/-- The density source in the two-bilinear observable is the same
ordered pair used in the native density Ward observable. -/
theorem referenceTwoEdgeBilinear_density
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (chirality : Bool) (x : ℝ × ℝ) :
    referenceTwoEdgeBilinear P L hL N false chirality x =
      gmt20WardField P L hL N true chirality x * gmt20WardField P L hL N false chirality x :=
  rfl

/-- The native mode covariance written in physical momentum is exactly
GMT20 (4.3); the same equality reads (4.6) in adapted coordinates. -/
theorem referenceTwoEdge_modeCovariance_eq_physical
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (i : ReferenceDensityTorusFieldMode L hL N) :
    gmt20WardModeCovariance P L hL N i =
      ((L ^ 2 / P.wavefunction.val : ℝ) : ℂ) *
        (referenceDensityCutoffMultiplier L N i.2.val : ℂ) /
        referenceTwoEdgePhysicalDispersion P i.1
          (P.momentumChart (referenceDensityPhysicalModeMomentum L i.2.val)) := by
  rw [referenceTwoEdgePhysicalDispersion, P.momentumChart.symm_apply_apply]
  simp only [gmt20WardModeCovariance, referenceDensityPropagatorMultiplier,
    referenceDensityTorusMomentum_eq_physicalModeMomentum, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, div_mul_eq_mul_div, mul_div_assoc]
  ring

end TiltedIsing.Impl.RG
