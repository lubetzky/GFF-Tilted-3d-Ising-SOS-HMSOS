-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeCutoffScalar
public import TiltedIsing.Impl.RG.ReferenceUVShellGram
import Mathlib.Tactic

/-! # Canonical Appendix C.3 UV shell Gram bound

The shell is the difference of the same radial multiplier at two successive
cutoffs. The shifted-grid count and the normalized Fourier Gram construction
apply directly to its active annulus (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]).
-/

@[expose] public section

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The canonical cumulative cutoff on an antiperiodic Fourier mode. -/
noncomputable def nativeUVC3ScaleCutoff (L : ℝ) (h : ℤ) (n : ℤ × ℤ) : ℝ :=
  GMT17Native.chartProfile ((2 : ℝ)^(-h) * momentumNorm (referenceDensityShellMomentum L n))

/-- The consecutive Appendix C.3 UV multipliers. -/
noncomputable def nativeUVC3ShellCutoff (L : ℝ) (h : ℤ) (n : ℤ × ℤ) : ℝ :=
  nativeUVC3ScaleCutoff L h n - nativeUVC3ScaleCutoff L (h-1) n

/-- The shell vanishes below the previous plateau and beyond the upper support. -/
theorem nativeUVC3ShellCutoff_support (L : ℝ) (h : ℤ) (n : ℤ × ℤ)
    (hn : nativeUVC3ShellCutoff L h n ≠ 0) :
    (2 : ℝ)^(h-1) < momentumNorm (referenceDensityShellMomentum L n) ∧
      momentumNorm (referenceDensityShellMomentum L n) < 2*(2 : ℝ)^h := by
  let r := momentumNorm (referenceDensityShellMomentum L n)
  have hs : 0 < (2 : ℝ)^h := by positivity
  have hp : 0 < (2 : ℝ)^(h-1) := by positivity
  have hd : (2 : ℝ)^h = 2*(2 : ℝ)^(h-1) := by
    calc
      (2 : ℝ)^h = (2 : ℝ)^((h-1)+1) := by congr 1 <;> omega
      _ = _ := by rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  constructor
  · by_contra! hlow
    change r ≤ (2 : ℝ)^(h-1) at hlow
    have hlarge : r ≤ (2 : ℝ)^h := hlow.trans (by linarith only [hd, hp])
    apply hn
    unfold nativeUVC3ShellCutoff nativeUVC3ScaleCutoff
    have h₁ : (2 : ℝ)^(-h)*r ≤ 1 := by
      rw [zpow_neg, inv_mul_le_iff₀ hs, mul_one]
      exact hlarge
    have h₂ : (2 : ℝ)^(-(h-1))*r ≤ 1 := by
      rw [zpow_neg, inv_mul_le_iff₀ hp, mul_one]
      exact hlow
    rw [GMT17Native.chartProfile.eq_one _ h₁, GMT17Native.chartProfile.eq_one _ h₂, sub_self]
  · by_contra! hhigh
    change 2*(2 : ℝ)^h ≤ r at hhigh
    have hprev : 2*(2 : ℝ)^(h-1) ≤ r := by linarith only [hd, hs, hhigh]
    apply hn
    unfold nativeUVC3ShellCutoff nativeUVC3ScaleCutoff
    have h₁ : 2 ≤ (2 : ℝ)^(-h)*r := by
      rw [zpow_neg, le_inv_mul_iff₀ hs, mul_comm]
      exact hhigh
    have h₂ : 2 ≤ (2 : ℝ)^(-(h-1))*r := by
      rw [zpow_neg, le_inv_mul_iff₀ hp, mul_comm]
      exact hprev
    rw [GMT17Native.chartProfile.eq_zero _ h₁, GMT17Native.chartProfile.eq_zero _ h₂, sub_self]

/-- The normalized C.3 shell multiplier divided by the canonical chiral symbol. -/
noncomputable def nativeUVC3ShellPropagator (h : ℤ) (ω : Bool) (q : ℝ × ℝ) : ℂ :=
  ((GMT17Native.chartProfile ((2 : ℝ)^(-h) * momentumNorm q) -
    GMT17Native.chartProfile ((2 : ℝ)^(-(h-1)) * momentumNorm q) : ℝ) : ℂ) /
      referenceDensityShellDispersion ω q

/-- The active modes of this shell on a common upper carrier. -/
noncomputable def nativeUVC3ShellActive (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) :
    Finset (ReferenceDensityRetainedMode L hL M) :=
  Finset.univ.filter (fun k => nativeUVC3ShellCutoff L h k.1 ≠ 0)

/-- The signed finite torus covariance of the individual C.3 shell. -/
noncomputable def nativeUVC3FiniteShellKernel (L : ℝ) (hL : 0 < L) (M : ℕ)
    (h : ℤ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ k ∈ nativeUVC3ShellActive L hL M h,
    nativeUVC3ShellPropagator h ω (referenceDensityShellMomentum L k.1) *
      Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x)

/-- The Gram vectors for the Appendix C.3 shell on the actual shifted grid.
The squared norms have the UV scaling in the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. -/
theorem nativeUVC3FiniteShell_gram (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (ω : Bool) :
    let μ := infraredDiscreteMomentumMeasure (nativeUVC3ShellActive L hL M h)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, nativeUVC3FiniteShellKernel L hL M h ω (x-y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖^2 ≤ 1000*(2 : ℝ)^h) ∧
      (∀ y, ‖B y‖^2 ≤ 1000*(2 : ℝ)^h) := by
  dsimp only
  let S := nativeUVC3ShellActive L hL M h
  let p := fun k : ReferenceDensityRetainedMode L hL M => referenceDensityShellMomentum L k.1
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) hh
  have hactive {k} (hk : k ∈ S) := (Finset.mem_filter.mp hk).2
  have hcap : ∀ k ∈ S, ‖nativeUVC3ShellPropagator h ω (p k)‖ ≤ 2/s := by
    intro k hk
    have ha := nativeUVC3ShellCutoff_support L h k.1 (hactive hk)
    have hspec : ‖referenceDensityShellDispersion ω (p k)‖ = momentumNorm (p k) :=
      referenceDensityShellDispersion_norm ω (p k)
    have hn : 0 < momentumNorm (p k) := (by positivity : 0 < (2 : ℝ)^(h-1)).trans ha.1
    have hhalf : (2 : ℝ)^(h-1) = s/2 := by
      rw [zpow_sub₀ (by norm_num), zpow_one]
    have habs : |nativeUVC3ShellCutoff L h k.1| ≤ 1 := by
      apply abs_le.mpr
      unfold nativeUVC3ShellCutoff nativeUVC3ScaleCutoff
      constructor
      · linarith [GMT17Native.chartProfile.nonneg ((2 : ℝ)^(-h) * momentumNorm (p k)),
          GMT17Native.chartProfile.le_one ((2 : ℝ)^(-(h-1)) * momentumNorm (p k))]
      · linarith [GMT17Native.chartProfile.le_one ((2 : ℝ)^(-h) * momentumNorm (p k)),
          GMT17Native.chartProfile.nonneg ((2 : ℝ)^(-(h-1)) * momentumNorm (p k))]
    rw [nativeUVC3ShellPropagator, norm_div, Complex.norm_real, Real.norm_eq_abs, hspec]
    change |nativeUVC3ShellCutoff L h k.1| / momentumNorm (p k) ≤ _
    calc
      _ ≤ 1 / momentumNorm (p k) := div_le_div_of_nonneg_right habs hn.le
      _ ≤ 1 / (s/2) := one_div_le_one_div_of_le (half_pos hs) (hhalf ▸ ha.1.le)
      _ = 2/s := by ring
  obtain ⟨A,B,hi,hA,hB⟩ := infraredDiscreteGram_bound S p ((L^2)⁻¹) (2/s)
    (by positivity) (nativeUVC3ShellPropagator h ω) hcap
  let ball := referenceDensityShiftedLatticeBall L (2*s)
  obtain ⟨hfin, hbound⟩ := referenceDensityShiftedLatticeBall_ncard_le L (2*s) hL₁ (by positivity)
  have hsub : S.image Subtype.val ⊆ hfin.toFinset := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
    exact hfin.mem_toFinset.mpr (nativeUVC3ShellCutoff_support L h k.1 (hactive hk)).2.le
  have hcount : S.card ≤ ball.ncard := by
    rw [Set.ncard_eq_toFinset_card ball hfin, ← Finset.card_image_of_injective S Subtype.val_injective]
    exact Finset.card_le_card hsub
  have hcard : (S.card : ℝ) ≤ 100*((L*(2*s))^2+1) :=
    (show (S.card : ℝ) ≤ (ball.ncard : ℝ) by exact_mod_cast hcount).trans hbound
  have hconst : (L^2)⁻¹ * (S.card : ℝ) * (2/s) ≤ 1000*s := by
    have hLs : 1 ≤ L*s := by simpa using mul_le_mul hL₁ hs₁ zero_le_one hL.le
    have hsq : 1 ≤ (L*s)^2 := one_le_pow₀ hLs
    calc
      _ ≤ (L^2)⁻¹ * (500*(L*s)^2) * (2/s) := by
        gcongr
        nlinarith only [hcard, hsq]
      _ = _ := by field_simp; ring
  refine ⟨fun x => A (-x), fun y => B (-y), ?_,
    fun x => (hA (-x)).trans hconst, fun y => (hB (-y)).trans hconst⟩
  intro x y
  rw [← hi]
  have hphase (k : ReferenceDensityRetainedMode L hL M) :
      Complex.I * (momentumPairing (p k) (-x - -y) : ℂ) =
        referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase momentumPairing p
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  simp_rw [hphase]
  unfold nativeUVC3FiniteShellKernel
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  congr 1

end TiltedIsing.Impl.Reference
