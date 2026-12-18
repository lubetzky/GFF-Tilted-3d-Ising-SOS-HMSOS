-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarEnvelopes
public import TiltedIsing.Impl.Lozenge.GeometryMixedTorusEnvelopes

/-! # Mixed envelopes with one common rate and absolute constants

Proposition 3.12 [`prop:mixed-envelopes`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. All coefficients use actual HMSOS
fibers; coefficient sums include all compatible decompositions. The
rooted families forget references, weights and decompositions.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
noncomputable section

/-- The planar source conclusions at one inverse temperature
(Proposition 3.12 [`prop:mixed-envelopes`]). -/
def MixedPlanarConclusions (β c C : ℝ) (C₀ : ℕ) (ε : ℝ)
    (hR : 2 ≤ historyRadius β) (hε : 0 < ε) (hr : 0 < historyRadius β / 2) : Prop :=
      (∀ (φ : PlanarFootprintReference) (P : Finset (HexVertex × HexVertex)),
        (P : Set _) ⊆ φ.tiling →
        mixedCoefficient φ β hR P = mixedThinCoefficient φ β hR P + mixedFatCoefficient φ β hR P ∧
        mixedThinCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
        mixedFatCoefficient φ β hR P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
        (mixedFatCoefficient φ β hR P ≠ 0 → historyBudget β ≤ P.card ∧
          IsFat (coveredRegion (P : Set _)) ⟨ε,hε⟩ ⟨historyRadius β / 2,hr⟩)) ∧
      (∀ (root : HexVertex) (s : ℕ),
        (rootedMixedThinPatterns β hR root s).Finite ∧
        (rootedMixedThinPatterns β hR root s).ncard ≤ C₀ ^ s) ∧
      ∀ (root : HexVertex) (s : ℕ+),
        (rootedMixedFatPatterns β hR root s).Finite ∧
        ((rootedMixedFatPatterns β hR root s).ncard : ℝ) ≤ Real.exp (ε * s)

/-- Decreasing the thin decay constant weakens its numerical envelope. -/
theorem mixedThinEnvelope_mono {β c c' : ℝ} (hβ : 0 ≤ β) (hc : c' ≤ c) (s : ℕ) :
    ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * s)) ≤
      ENNReal.ofReal (Real.exp (-c' * β ^ (2 / 5 : ℝ) * s)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hp := Real.rpow_nonneg hβ (2 / 5 : ℝ)
  nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hp (Nat.cast_nonneg s))]

/-- Increasing the fat budget constant weakens its numerical envelope. -/
theorem mixedFatEnvelope_mono {β C C' : ℝ} (hC : C ≤ C') (s : ℕ) :
    ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * s)) ≤
      ENNReal.ofReal (Real.exp (C' * Real.exp (-β / 64) * s)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hC
    (mul_nonneg (Real.exp_nonneg (-β / 64)) (Nat.cast_nonneg s))]

/-- The source conclusions are monotone under a common enlargement of
constants and geometric error. This helper retains no proof ingredient
as a hypothesis of the source node below. -/
theorem MixedPlanarConclusions.mono {β c c' C C' ε ε' : ℝ} {C₀ C₀' : ℕ}
    {hR : 2 ≤ historyRadius β} {hε : 0 < ε} {hε' : 0 < ε'}
    {hr : 0 < historyRadius β / 2}
    (h : MixedPlanarConclusions β c C C₀ ε hR hε hr)
    (hβ : 0 ≤ β) (hc : c' ≤ c) (hC : C ≤ C') (hC₀ : C₀ ≤ C₀') (he : ε ≤ ε') :
    MixedPlanarConclusions β c' C' C₀' ε' hR hε' hr := by
  refine ⟨?_,?_,?_⟩
  · intro φ P hP
    obtain ⟨hs,ht,hf,hg⟩ := h.1 φ P hP
    refine ⟨hs,ht.trans (mixedThinEnvelope_mono hβ hc P.card),
      hf.trans (mixedFatEnvelope_mono hC P.card),?_⟩
    intro hn
    obtain ⟨hsize,hfat⟩ := hg hn
    exact ⟨hsize,hfat.mono_error he⟩
  · intro root s
    obtain ⟨hf,hb⟩ := h.2.1 root s
    exact ⟨hf,hb.trans (Nat.pow_le_pow_left hC₀ s)⟩
  · intro root s
    obtain ⟨hf,hb⟩ := h.2.2 root s
    refine ⟨hf,hb.trans ?_⟩
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The same monotonicity for the torus conclusions, preserving the
absolute C/λ entropy correction. -/
theorem MixedTorusConclusions.mono {β c c' C C' D ε ε' : ℝ} {C₀ C₀' : ℕ}
    {hR : 2 ≤ historyRadius β} {hε : 0 < ε} {hε' : 0 < ε'}
    {hr : 0 < historyRadius β / 2}
    (h : MixedTorusConclusions β c C D C₀ ε hR hε hr)
    (hβ : 0 ≤ β) (hc : c' ≤ c) (hC : C ≤ C') (hC₀ : C₀ ≤ C₀') (he : ε ≤ ε') :
    MixedTorusConclusions β c' C' D C₀' ε' hR hε' hr := by
  refine ⟨?_,?_,?_⟩
  · intro n Θ₁ Θ₂ φ P
    obtain ⟨hs,ht,hf,hg⟩ := h.1 n Θ₁ Θ₂ φ P
    refine ⟨hs,ht.trans (mixedThinEnvelope_mono hβ hc P.card),
      hf.trans (mixedFatEnvelope_mono hC P.card),?_⟩
    intro hconn hn
    obtain ⟨hsize,hfat⟩ := hg hconn hn
    exact ⟨hsize,hfat.mono_error he⟩
  · intro n Θ₁ Θ₂ root s
    obtain ⟨hf,hb⟩ := h.2.1 n Θ₁ Θ₂ root s
    exact ⟨hf,hb.trans (Nat.pow_le_pow_left hC₀ s)⟩
  · intro n Θ₁ Θ₂ root s
    obtain ⟨hf,hb⟩ := h.2.2 n Θ₁ Θ₂ root s
    refine ⟨hf,hb.trans ?_⟩
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (add_le_add he (le_refl _)) (by positivity)

/-- Proposition 3.12 [`prop:mixed-envelopes`], including the torus clause
the proof of Proposition 3.12 [`prop:mixed-envelopes`]. One β-only error rate and one set of absolute numerical
constants serve the plane and every positive-period torus simultaneously. -/
theorem mixedEnvelopes :
    ∃ (c C D : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 0 < C ∧ 0 < D ∧ 1 ≤ C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        MixedPlanarConclusions β c C C₀ (ε β) hR hε hr ∧
        MixedTorusConclusions β c C D C₀ (ε β) hR hε hr := by
  obtain ⟨cp,Cp,C₀p,εp,hcp,hCp,hC₀p,hlimp,hplane⟩ := mixedEnvelopes_plane
  obtain ⟨ct,Ct,D,C₀t,εt,hct,hCt,hD,hC₀t,hlimt,htorus⟩ := mixedEnvelopes_torusClause
  let ε := fun β => εp β + εt β
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero] using hlimp.add hlimt
  refine ⟨min cp ct,max Cp Ct,D,max C₀p C₀t,ε,
    lt_min hcp hct,hCp.trans_le (le_max_left _ _),hD,
    hC₀p.trans (le_max_left _ _),hlim,?_⟩
  filter_upwards [hplane,htorus,eventually_ge_atTop (0 : ℝ)] with β hp ht hβ
  obtain ⟨hR,hεp,hr,hp⟩ := hp
  obtain ⟨_,hεt,_,ht⟩ := ht
  have hε : 0 < ε β := add_pos hεp hεt
  refine ⟨hR,hε,hr,?_,?_⟩
  · exact MixedPlanarConclusions.mono hp hβ (min_le_left _ _) (le_max_left _ _)
      (le_max_left _ _) (by dsimp [ε]; linarith)
  · exact MixedTorusConclusions.mono ht hβ (min_le_right _ _) (le_max_right _ _)
      (le_max_right _ _) (by dsimp [ε]; linarith)

end
end TiltedIsing.Impl.Lozenge
