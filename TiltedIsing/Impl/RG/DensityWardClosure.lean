-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeClosing

/-! # Signed plane columns and Ward continuation for reference density -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset MeasureTheory Metric
open TiltedIsing.Impl.RG
open scoped ContDiff Topology

/-- Pass the signed scalar identity and the two path bounds through the
same large-volume limit. The density in the limit multiplies each unit
birth column at its own birth shell. -/
theorem scalarColumns_of_signedVolumeLimits
    {q : ℕ → ℂ} {S initial : ℕ → (ℝ × ℝ) → ℂ}
    {column : ℕ → ℕ → (ℝ × ℝ) → ℂ} {R B : ℝ} (hB : 0 ≤ B)
    (qL : ℝ → ℕ → ℂ) (SL initialL : ℝ → ℕ → (ℝ × ℝ) → ℂ)
    (columnL : ℝ → ℕ → ℕ → (ℝ × ℝ) → ℂ)
    (hDensity : ∀ t, Tendsto (fun L => qL L t) atTop (𝓝 (q t)))
    (hShell : ∀ j p, p ∈ ball 0 R → Tendsto (fun L => SL L j p) atTop (𝓝 (S j p)))
    (hInitial : ∀ j p, p ∈ ball 0 R →
      Tendsto (fun L => initialL L j p) atTop (𝓝 (initial j p)))
    (hColumn : ∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R →
      Tendsto (fun L => columnL L j t p) atTop (𝓝 (column j t p)))
    (hSigned : ∀ j p, p ∈ ball 0 R → ∀ᶠ L in atTop,
      SL L j p = initialL L j p + ∑ t ∈ range (j+1), qL L t * columnL L j t p)
    (hInitialBound : ∀ j p, p ∈ ball 0 R → ∀ᶠ L in atTop,
      ‖initialL L j p‖ ≤ B * decay (1 / 4) ^ j)
    (hColumnBound : ∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R → ∀ᶠ L in atTop,
      ‖columnL L j t p‖ ≤ B * decay (1 / 4) ^ (j-t)) :
    Nonempty (Packet7R1ScalarColumns q S R) :=
  ⟨{
    initial := initial
    localColumn := column
    budget := B
    budget_nonneg := hB
    signed_sum j p hp := by
      have hSum := tendsto_finsetSum (range (j+1)) (fun t ht =>
        (hDensity t).mul (hColumn j t (Nat.le_of_lt_succ (mem_range.mp ht)) p hp))
      exact tendsto_nhds_unique (hShell j p hp)
        (((hInitial j p hp).add hSum).congr' ((hSigned j p hp).mono fun _ he => he.symm))
    initial_bound j p hp :=
      le_of_tendsto (hInitial j p hp).norm (hInitialBound j p hp)
    local_bound j t ht p hp :=
      le_of_tendsto (hColumn j t ht p hp).norm (hColumnBound j t ht p hp) }⟩

/-- Restrict the selected one-source estimate to the common Ward disc
with the same multiplier and finite-density calibration. -/
theorem packet7C3NativeOneSourceComplexDisc_restrict
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {r rNative : ℝ}
    {rho : ι → ℤˣ → ℂ → ℂ}
    (h : Packet7C3NativeOneSourceComplexDisc D rNative rho)
    (hr : 0 < r) (hle : r ≤ rNative) :
    Packet7C3NativeOneSourceComplexDisc D r rho := by
  obtain ⟨_, ⟨C, hC, hRate⟩, hInit, hField⟩ := h
  have hSub := ball_subset_ball (x := (0 : ℂ)) hle
  refine ⟨hr, ⟨C, hC, ?_⟩, fun i w g hg => hInit i w g (hSub hg),
    fun i g hg => hField i g (hg.trans_le hle)⟩
  intro i
  obtain ⟨hAnalytic, hReal, hNormalized, hBound⟩ := hRate i
  exact ⟨hAnalytic.mono hSub, fun g hg => hReal g (hSub hg),
    fun j => (hNormalized j).mono hSub, fun g hg => hBound g (hSub hg)⟩

/-- Close the exponent on the native complex disc from the marked shell majorant
and the real Ward identity for the same signed shells. The holomorphic data include the
actual sum of the tested shells at each coupling in the disc. -/
theorem packet7C3_rho_eq_one_of_majorant_and_realWard
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {r rNative s R : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hr : 0 < r) (hle : r ≤ rNative) {rho : ι → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc D rNative rho)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hUV : ∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R))
    (hShell : ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R))
    (hA : ∀ i w g, g ∈ ball (0 : ℂ) r →
      ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0)
    (hMark : ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j p, p ∈ ball 0 R → ‖S i w g j p‖ ≤
        B * (decay (1 / 4) ^ j +
          ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * ‖rho i w g‖ ^ t))
    (hHol : ∀ i w (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      let χ : ℝ := ((w : ℤˣ) : ℤ)
      ∃ total : ℂ → ℂ, AnalyticOnNhd ℂ total (ball 0 r) ∧
        (∀ g ∈ ball (0 : ℂ) r, HasSum (fun j => ∫ p, φ p • S i w g j p)
          (total g - ∫ p, φ p • uv i w g p)) ∧
        AnalyticOnNhd ℂ (fun g => ∫ p, φ p •
          (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p)))
          (ball 0 r))
    (hReal : ∀ i w (g : ℝ), |g| < s →
      TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g)) :
    ∀ i w, Set.EqOn (rho i w) (fun _ => 1) (ball 0 r) := by
  apply p8Rho_eq_one_of_majorant_and_testedWard hR
    (packet7C3NativeOneSourceComplexDisc_restrict hR1 hr hle) uv A S hUV hShell hMark
  intro i w g hg
  refine ⟨(hA i w g hg).1, (hA i w g hg).2, ?_⟩
  refine testedShellWardIdentity_of_real_overlap hr hs ?_ (hReal i w) g hg
  intro φ hφ hCompact hSupport
  obtain ⟨total, hTotal, hSum, hRhs⟩ := hHol i w φ hφ hCompact hSupport
  refine ⟨hTotal.congr isOpen_ball (fun z hz => ?_), hRhs⟩
  rw [(hSum z hz).tsum_eq]
  abel

/-- Close the exponent on the native complex disc using the real Ward
identity for the same signed shells. The holomorphic data include the
actual sum of the tested shells at each coupling in the disc. -/
theorem packet7C3_rho_eq_one_of_scalar_columns_and_realWard
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {r rNative s R : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hr : 0 < r) (hle : r ≤ rNative) {rho : ι → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc D rNative rho)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hUV : ∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R))
    (hShell : ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R))
    (hA : ∀ i w g, g ∈ ball (0 : ℂ) r →
      ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0)
    (hColumns : ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
      Nonempty (Packet7R1ScalarColumns (fun j => packet7C3ComplexDensity (D i) g j w)
        (S i w g) R))
    (hHol : ∀ i w (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      let χ : ℝ := ((w : ℤˣ) : ℤ)
      ∃ total : ℂ → ℂ, AnalyticOnNhd ℂ total (ball 0 r) ∧
        (∀ g ∈ ball (0 : ℂ) r, HasSum (fun j => ∫ p, φ p • S i w g j p)
          (total g - ∫ p, φ p • uv i w g p)) ∧
        AnalyticOnNhd ℂ (fun g => ∫ p, φ p •
          (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p)))
          (ball 0 r))
    (hReal : ∀ i w (g : ℝ), |g| < s →
      TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g)) :
    ∀ i w, Set.EqOn (rho i w) (fun _ => 1) (ball 0 r) := by
  apply packet7C3_rho_eq_one_of_majorant_and_realWard
    hR hs hr hle hR1 uv A S hUV hShell hA ?_ hHol hReal
  obtain ⟨_, ⟨_, hC, hsource⟩, _, _⟩ := packet7C3NativeOneSourceComplexDisc_restrict hR1 hr hle
  intro i w g hg hlt
  obtain ⟨M⟩ := hColumns i w g hg hlt
  exact M.marked_estimate hsource hC.le (i,w) hg

end TiltedIsing.Impl.Reference.Packet7R1
