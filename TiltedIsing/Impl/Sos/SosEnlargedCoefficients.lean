-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosWitnessTorus
public import TiltedIsing.Impl.Sos.HistoryScales
public import TiltedIsing.Impl.Tetris.Sorting
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open SimpleGraph

noncomputable section

local instance sosEnlargedTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The absolute constants fixed by the periodic witness theorem. -/
noncomputable def sosWitnessTorusRadiusConstant : ℝ :=
  Classical.choose sosWitnessTorusGlobalCoverData

noncomputable def sosWitnessTorusSystoleConstant : ℝ :=
  Classical.choose (Classical.choose_spec sosWitnessTorusGlobalCoverData)

theorem sosWitnessTorusConstantProperties :
    0 < sosWitnessTorusRadiusConstant ∧
      0 < sosWitnessTorusSystoleConstant ∧ PeriodicWitnessEnumeration ∧
      PeriodicWitnessCover sosWitnessTorusRadiusConstant sosWitnessTorusSystoleConstant 75 :=
  Classical.choose_spec (Classical.choose_spec sosWitnessTorusGlobalCoverData)

/-- The mixed-expansion regime: `B = √β`, with `R`, `L`, and `dβ` from `eq:history-scales`,
plus the periodic small-radius condition needed by the torus branch of `prop:sos-witness`
(eq. (3.7) [`eq:history-scales`]; §3.2.5 [`sec:sos-mixed-coefficients`]; Proposition 3.21 [`prop:sos-witness`]). -/
structure SosEnlargedCoefficientScales (n Θ₁ Θ₂ : ℕ+) (β : ℝ) where
  betaPositive : 0 < β
  radiusLower : 2 ≤ historyRadius β
  lengthBound : sosWitnessTorusRadiusConstant * historyRadius β ^ 2 ≤ historyLength β
  budgetBound : sosWitnessTorusRadiusConstant * historyLength β ≤ Real.sqrt β
  torusRadiusBound : historyRadius β ≤
    sosWitnessTorusSystoleConstant * flatTorusSystole n Θ₁ Θ₂

/-- The budget scale is positive whenever the inverse temperature is positive. -/
theorem historyBudget_pos {β : ℝ} (hβ : 0 < β) : 0 < historyBudget β := by
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hceil : (0 : ℝ) < (⌈Real.sqrt β⌉₊ : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr hsqrt)
  simpa [historyBudget] using hceil

/-- A low-excess component has enough tiles to apply the torus witness theorem. -/
private theorem sosEnlargedComponent_mass_of_lowExcess
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hlow : sosComponentTotalExcess h C <
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β) :
    Real.sqrt β * sosComponentTotalExcess h C ≤
      (sosStackCoverComponentPeriodicTiles h C).card := by
  have hBpos : 0 < Real.sqrt β := Real.sqrt_pos.mpr S.betaPositive
  have hmul := (lt_div_iff₀ hBpos).mp hlow
  have hmul' : Real.sqrt β * sosComponentTotalExcess h C <
      (sosStackCoverComponentPeriodicTiles h C).card := by
    nlinarith [hmul]
  exact le_of_lt hmul'

/-- The deterministic periodic witness attached to a low-excess component at the fixed
`eq:history-scales` parameters. -/
theorem sosEnlargedComponent_witness
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hlow : sosComponentTotalExcess h C <
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β) :
    ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
      PeriodicStackWitnessConclusion n Θ₁ Θ₂ sosWitnessTorusRadiusConstant
        sosWitnessTorusSystoleConstant (historyRadius β) (historyLength β)
        (Real.sqrt β) (surfacePlaquetteImage φ.1)
        (sosStackCoverComponentPeriodicTiles h C) W
        (sosStackCoverComponentPeriodicPieces h C) := by
  have hmass := sosEnlargedComponent_mass_of_lowExcess S h C hlow
  exact sosWitness_torus_apply_of_periodicCover sosWitnessTorusConstantProperties.2.2.2 h C
    (historyRadius β) (historyLength β) (Real.sqrt β)
    S.radiusLower S.lengthBound S.budgetBound S.torusRadiusBound hmass

/-- The source pattern `Q(C)`: high-excess components keep their footprint, and low-excess
components use the deterministic torus witness. The input scales are exactly those fixed by
`eq:history-scales` plus its torus radius condition (§3.2.5 [`sec:sos-mixed-coefficients`]). -/
noncomputable def sosEnlargedComponentPattern
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Finset (PeriodicTile n Θ₁ Θ₂) := by
  classical
  if hhigh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) /
      Real.sqrt β ≤ sosComponentTotalExcess h C then
    exact sosStackCoverComponentPeriodicTiles h C
  else
    exact Classical.choose (sosEnlargedComponent_witness S h C (lt_of_not_ge hhigh))

/-- In the low-excess branch, `Q(C)` is the deterministic witness from the torus proposition;
its `construction` field identifies it with `periodicStackEnlargement`. -/
theorem sosEnlargedComponentPattern_isWitness_of_lowExcess
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (hlow : sosComponentTotalExcess h C <
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β) :
    PeriodicStackWitnessConclusion n Θ₁ Θ₂ sosWitnessTorusRadiusConstant
      sosWitnessTorusSystoleConstant (historyRadius β) (historyLength β)
      (Real.sqrt β) (surfacePlaquetteImage φ.1)
      (sosStackCoverComponentPeriodicTiles h C)
      (sosEnlargedComponentPattern S h C)
      (sosStackCoverComponentPeriodicPieces h C) := by
  classical
  unfold sosEnlargedComponentPattern
  rw [dif_neg (not_le_of_gt hlow)]
  exact Classical.choose_spec (sosEnlargedComponent_witness S h C hlow)

/-- Enlarged base components are adjacent exactly when their `Q(C)` patterns share a lozenge
(§3.2.5 [`sec:sos-mixed-coefficients`]). -/
def sosEnlargedOverlapGraph
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    SimpleGraph ((Interface.historyOverlapGraph h).ConnectedComponent) where
  Adj C D := C ≠ D ∧
    (sosEnlargedComponentPattern S h C ∩ sosEnlargedComponentPattern S h D).Nonempty
  symm := ⟨by
    intro C D hCD
    exact ⟨hCD.1.symm, by simpa [Finset.inter_comm] using hCD.2⟩
  ⟩
  loopless := ⟨fun C hCC => hCC.1 rfl⟩

/-- The pattern retained by an enlarged history component is the union of its `Q(C)` patterns. -/
def sosEnlargedComponentUnion
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (A : (sosEnlargedOverlapGraph S h).ConnectedComponent) :
    Set (PeriodicTile n Θ₁ Θ₂) :=
  ⋃ C ∈ A.supp, (sosEnlargedComponentPattern S h C : Set (PeriodicTile n Θ₁ Θ₂))

/-- The union of all enlarged base-component patterns in one history. -/
def sosEnlargedHistoryUnion
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : Set (PeriodicTile n Θ₁ Θ₂) :=
  ⋃ C, (sosEnlargedComponentPattern S h C : Set (PeriodicTile n Θ₁ Θ₂))

/-- Nonempty connectedness, matching the usual geometric meaning of a connected history
component even though `SimpleGraph.Connected` is vacuous on an empty vertex type. -/
def SosEnlargedGraphConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ G.Connected

/-- §3.2.5 [`sec:sos-mixed-coefficients`] on a fixed torus reference. `Q(C)` is the high/low pattern
selection above; the enlarged graph joins base components whose selected patterns overlap; and
the coefficient sums the Boltzmann weights of nonempty histories whose enlarged graph is
connected and whose union is exactly `P` (§3.2.5 [`sec:sos-mixed-coefficients`]). -/
noncomputable def sosEnlargedCoefficients
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal := by
  classical
  exact ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
    if SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
        sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂)) then
      ENNReal.ofReal (Real.exp (-β * h.excess))
    else 0

/-!
## `sosEnlargedCoefficients` (§3.2.5 [`sec:sos-mixed-coefficients`])

Lean declaration, verbatim:

```lean
noncomputable def sosEnlargedCoefficients
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal
```

* The scale record `S` carries `β>0` and the inequalities on `R=⌈β^(1/100)⌉`,
  `L=⌈β^(1/10)⌉`, and the exact mixed-expansion threshold `B=√β` (§3.2.5 [`sec:sos-mixed-coefficients`]; the geometric
  parameters and `dβ=β^(-1/10)` come from eq. (3.7) [`eq:history-scales`]). `S.torusRadiusBound` is the required
  periodic condition from Proposition 3.21 [`prop:sos-witness`].
* `P` is the pattern argument, ranging over every finite periodic lozenge pattern in the fixed
  reference carrier (§3.2.5 [`sec:sos-mixed-coefficients`]).
* For each base history component `C`, `sosEnlargedComponentPattern S h C` equals `P_C` when
  `E(C) ≥ |P_C|/B`, and equals its deterministic witness `W_C` when `E(C) < |P_C|/B`
  (§3.2.5 [`sec:sos-mixed-coefficients`]); `sosEnlargedComponentPattern_isWitness_of_lowExcess` proves the low branch.
* `sosEnlargedOverlapGraph S h` joins distinct base components exactly when their `Q(C)` patterns
  share a lozenge (§3.2.5 [`sec:sos-mixed-coefficients`]).
* Each connected component of that graph retains its actual base components in `.supp`; each
  retained base component still contains its original defect support. `sosEnlargedComponentUnion`
  is the union of their `Q(C)` patterns, as in §3.2.5 [`sec:sos-mixed-coefficients`].
* `sosEnlargedHistoryUnion S h` is the union of the history's selected patterns. The coefficient
  tsum ranges over histories above the fixed `φ`; the summand is included exactly when their
  enlarged graph is nonempty-connected and its union equals `P` (§3.2.5 [`sec:sos-mixed-coefficients`]).
* `ENNReal.ofReal (Real.exp (-β * h.excess))` is the source weight `e^{-β(E₁+E₂)}`. The full
  history remains the summation index because its defects determine `Q(C)` (§3.2.5 [`sec:sos-mixed-coefficients`]).

-/

end

end TiltedIsing.Impl.Sos

end
