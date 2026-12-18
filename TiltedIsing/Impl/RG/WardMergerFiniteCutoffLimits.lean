-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVStemMeasuredIdentity
public import TiltedIsing.Impl.RG.WardRowFamilyUVProfileLimit
public import TiltedIsing.Impl.RG.WardRowFamilyUVLimit
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped SchwartzMap Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable local instance limitFinite (m : ℕ) :
    FiniteDimensional ℂ (Alg m) := Module.Finite.of_basis (basis _)

noncomputable local instance limitRing (m : ℕ) :
    NormedRing (Alg m) := firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance limitAlgebra (m : ℕ) :
    NormedAlgebra ℂ (Alg m) := firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance limitAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance limitContinuousSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) := by
  let scalarBound : IsBoundedSMul ℂ (Alg m) :=
    IsBoundedSMul.of_norm_smul_le NormedAlgebra.norm_smul_le
  exact IsBoundedSMul.continuousSMul

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- A bounded sequence of bilinear merger readouts remains bounded at its
coordinatewise ultraviolet limit. -/
theorem packet8Ward_pairMerger_norm_le_of_cutoff_bound {p : ℕ}
    (E : Alg p →ₗ[ℂ] Alg p →ₗ[ℂ] ℂ) (X Y : ℤ → Alg p) (B : ℝ)
    (hX : ∀ u, ∃ c, Tendsto (fun N => (basis p).coord u (X N)) atTop (𝓝 c))
    (hY : ∀ u, ∃ c, Tendsto (fun N => (basis p).coord u (Y N)) atTop (𝓝 c))
    (hBound : ∀ᶠ N : ℤ in atTop, ‖E (X N) (Y N)‖ ≤ B) :
    ‖E (packet7C3UVMarkLimit X) (packet7C3UVMarkLimit Y)‖ ≤ B := by
  exact le_of_tendsto (pair_tendsto_of_coords E X Y hX hY).norm hBound

/-- The empty exterior coordinate of either singleton normalized mark
vanishes, so convergence on nonempty coordinates gives the full coordinate
input for a bilinear response. -/
theorem packet8Ward_singletonCoord_limits_of_nonempty {m : ℕ}
    (W : ℤ → Packet7C3MarkedWeight m)
    (hLimit : ∀ (i : Fin 2) (S : Finset (Fin (4*m))), S.Nonempty →
      ∃ c, Tendsto (fun N : ℤ => (basis m).coord S
        (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1))
        atTop (𝓝 c)) :
    ∀ (i : Fin 2) (S : Finset (Fin (4*m))),
      ∃ c, Tendsto (fun N : ℤ => (basis m).coord S
        (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1))
        atTop (𝓝 c) := by
  intro i S
  by_cases hS : S.Nonempty
  · exact hLimit i S hS
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    refine ⟨0, ?_⟩
    have hCoord (N : ℤ) : (basis m).coord ∅
        (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1) = 0 := by
      change scalarPart
        (if i = 0 then (W N).normalizedMarks.1 else (W N).normalizedMarks.2.1) = 0
      fin_cases i <;> simp [Packet7C3MarkedWeight.normalizedMarks,
        TiltedIsing.Impl.Reference.Packet7R1.scalarPart_gmt20NativeLogInsertion]
    exact tendsto_const_nhds.congr'
      (Eventually.of_forall fun N => (hCoord N).symm)

/-- Finite-cutoff UV, JOIN and NOW response bounds pass through the tested
mark limits and give the fixed-merger input to the terminal estimate. The
three cutoff bounds are the spatial response estimates still to be proved. -/
theorem packet8Ward_terminal_of_cutoffResponseBounds
    (D : AdaptedInfraredCutoffData) (g : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : Set.Ici (1 : ℝ) → (ℤ × ℤ) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hMixedLimit : ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      Tendsto
        (fun N : ℤ => (packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
          (a₁ L) (a₂ L)).normalizedMarks.2.2)
        atTop
        (𝓝 (packet7C3UVMarkLimit (fun N : ℤ =>
          (packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
            (a₁ L) (a₂ L)).normalizedMarks.2.2))))
    (hSingletonLimit : ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ (i : Fin 2) (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L.val))),
        S.Nonempty →
        ∃ c, Tendsto (fun N : ℤ => (basis _).coord S
          (if i = 0 then
            (packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
              (a₁ L) (a₂ L)).normalizedMarks.1
          else
            (packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
              (a₁ L) (a₂ L)).normalizedMarks.2.1)) atTop (𝓝 c))
    (hUVCutoff : ∀ H : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ᶠ N : ℤ in atTop,
        ‖stem D g L.val true H 0
          (packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
            (a₁ L) (a₂ L)).normalizedMarks.2.2‖ ≤ B * q ^ H)
    (hJoinCutoff : ∀ j n : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ᶠ N : ℤ in atTop,
        ‖merger D g L.val j (some n)
          ((packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
            (a₁ L) (a₂ L)).normalizedMarks.1)
          ((packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
            (a₁ L) (a₂ L)).normalizedMarks.2.1)‖ ≤ B * q ^ (2 * j) * q ^ n)
    (hNowCutoff : ∀ H : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ᶠ N : ℤ in atTop,
        ‖merger D g L.val H none
          ((packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
            (a₁ L) (a₂ L)).normalizedMarks.1)
          ((packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂
            (a₁ L) (a₂ L)).normalizedMarks.2.1)‖ ≤ B * q ^ (2 * H)) :
    ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ H : ℕ,
      ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
        ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val ω₁ ω₂
          (a₁ L) (a₂ L) H‖ ≤ C * r ^ H := by
  let W (L : Set.Ici (1 : ℝ)) (N : ℤ) :=
    packet7C3WardUVWeight D (g : ℂ) L.val N ω₁ ω₂ (a₁ L) (a₂ L)
  let A (L : Set.Ici (1 : ℝ)) :=
    packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L)
  have hUV : ∀ H : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ‖stem D g L.val true H 0 (A L 0).2.2‖ ≤ B * q ^ H := by
    intro H
    filter_upwards [hMixedLimit, hUVCutoff H] with L hLim hCutoff
    exact norm_stem_uvLimit_of_eventually_finiteCutoffBound D g L.val ω₁ ω₂
      (a₁ L) (a₂ L) true H (B * q ^ H) hLim
      (continuous_stem D g L.val true H 0) hCutoff
  have hJoin : ∀ j n : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ‖stem D g L.val true n (j + 1)
        (advance D g L.val j (A L j).1 (A L j).2.1 0)‖ ≤ B * q ^ (2 * j) * q ^ n := by
    intro j n
    filter_upwards [hSingletonLimit, hJoinCutoff j n] with L hLim hCutoff
    have hCoords : ∀ i : Fin 2, ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius D) L.val)),
        ∃ c, Tendsto (fun N : ℤ => (basis _).coord S
          (if i = 0 then (W L N).normalizedMarks.1 else (W L N).normalizedMarks.2.1))
          atTop (𝓝 c) := by
      apply packet8Ward_singletonCoord_limits_of_nonempty
      intro i S hS
      simpa only [W] using hLim i S hS
    have hPair := packet8Ward_pairMerger_norm_le_of_cutoff_bound
      (merger D g L.val j (some n))
      (fun N => (W L N).normalizedMarks.1)
      (fun N => (W L N).normalizedMarks.2.1)
      (B * q ^ (2 * j) * q ^ n)
      (fun u => by
        simpa only [if_true] using hCoords 0 u)
      (fun u => by
        simpa only [if_neg (by decide : ¬ ((1 : Fin 2) = 0))] using hCoords 1 u)
      hCutoff
    have hPair' : ‖merger D g L.val j (some n)
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).1
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).2.1‖ ≤
          B * q ^ (2 * j) * q ^ n := by
      simpa only [W, packet7C3WardAbsorbedMarks] using hPair
    have hEq := (merger_eq D g L.val ω₁ ω₂ (a₁ L) (a₂ L) j n).2
    change merger D g L.val j (some n)
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).1
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).2.1 =
      stem D g L.val true n (j + 1)
        (advance D g L.val j
          (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) j).1
          (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) j).2.1 0) at hEq
    rw [← hEq]
    exact hPair'
  have hNow : ∀ H : ℕ, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ‖scalarPart (read D g L.val true H (A L H).1 (A L H).2.1 0)‖ ≤ B * q ^ (2 * H) := by
    intro H
    filter_upwards [hSingletonLimit, hNowCutoff H] with L hLim hCutoff
    have hCoords : ∀ i : Fin 2, ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius D) L.val)),
        ∃ c, Tendsto (fun N : ℤ => (basis _).coord S
          (if i = 0 then (W L N).normalizedMarks.1 else (W L N).normalizedMarks.2.1))
          atTop (𝓝 c) := by
      apply packet8Ward_singletonCoord_limits_of_nonempty
      intro i S hS
      simpa only [W] using hLim i S hS
    have hPair := packet8Ward_pairMerger_norm_le_of_cutoff_bound
      (merger D g L.val H none)
      (fun N => (W L N).normalizedMarks.1)
      (fun N => (W L N).normalizedMarks.2.1)
      (B * q ^ (2 * H))
      (fun u => by
        simpa only [if_true] using hCoords 0 u)
      (fun u => by
        simpa only [if_neg (by decide : ¬ ((1 : Fin 2) = 0))] using hCoords 1 u)
      hCutoff
    have hEq := (merger_eq D g L.val ω₁ ω₂ (a₁ L) (a₂ L) H 0).1
    change merger D g L.val H none
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).1
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).2.1 =
      scalarPart (read D g L.val true H
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) H).1
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) H).2.1 0) at hEq
    have hPair' : ‖merger D g L.val H none
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).1
        (packet7C3WardAbsorbedMarks D (g : ℂ) L.val ω₁ ω₂ (a₁ L) (a₂ L) 0).2.1‖ ≤
          B * q ^ (2 * H) := by
      simpa only [W, packet7C3WardAbsorbedMarks] using hPair
    rw [← hEq]
    exact hPair'
  have hJoinAtStop (H : ℕ) : ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ j n, j + 1 + n = H →
        ‖stem D g L.val true n (j + 1)
          (advance D g L.val j (A L j).1 (A L j).2.1 0)‖ ≤ B * q ^ (2 * j) * q ^ n := by
    let P : Finset (ℕ × ℕ) := Finset.range H ×ˢ Finset.range H
    have hEach : ∀ p ∈ P, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
        ‖stem D g L.val true p.2 (p.1 + 1)
          (advance D g L.val p.1 (A L p.1).1 (A L p.1).2.1 0)‖ ≤
            B * q ^ (2 * p.1) * q ^ p.2 := by
      intro p hp
      exact hJoin p.1 p.2
    filter_upwards [(Filter.eventually_all_finset P).2 hEach] with L hL
    intro j n hstop
    have hj : j < H := by omega
    have hn : n < H := by omega
    exact hL (j,n) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hn⟩)
  exact terminal_of_fixedMergers D g ω₁ ω₂ a₁ a₂ B hB
    (fun H => by
      filter_upwards [hUV H, hJoinAtStop H, hNow H] with L hLUV hLJoin hLNow
      exact ⟨hLUV, hLJoin, hLNow⟩)

end TiltedIsing.Impl.RG.Weak51.WardMerger

end
