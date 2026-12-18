-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgInputCheckPositive
public import TiltedIsing.Impl.RG.HmsosRgPlanarFiniteness
public import TiltedIsing.Impl.RG.HmsosRgFatCount

/-! # HMSOS thin/fat envelopes and rooted entropy

The R2 verification at §6.2.3 [`sec:hmsos-rooting`], with the actual canonical
coefficient parts as envelopes. Input patterns use the generic RG carriers.
Torus geometry is read through the inverse physical carrier map,
with the existing quotient balls and area, including winding patterns.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris Filter Topology
noncomputable section
open scoped Classical

/-- R2 at one temperature on both generic RG pattern carriers,
§4 [`sec:model-grassmann`]; §6.2.3 [`sec:hmsos-rooting`]. No reference labels are counted. -/
structure HmsosRgEnvelopeConclusion
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β c D ε : ℝ) (C₀ : ℕ) (hR : 2 ≤ historyRadius β)
    (hε : 0 < ε) (hr : 0 < historyRadius β/2) : Prop where
  planar : ∀ P : RGPlanarPattern,
    let a := hmsosRgPlanarParts β hR P
    a.1 = a.2.1+a.2.2 ∧
      a.2.1 ≤ ENNReal.ofReal (Real.exp (-c*β^(2/5 : ℝ)*rgPlanarPatternSize P)) ∧
      a.2.2 ≤ ENNReal.ofReal (Real.exp (ε*rgPlanarPatternSize P)) ∧
      (a.2.2 ≠ 0 → historyBudget β ≤ rgPlanarPatternSize P ∧
        IsFatSupportPattern ⟨ε,hε⟩ ⟨historyRadius β/2,hr⟩ P.1)
  planarThinCount : ∀ root s,
    (rgPlanarRootedPatterns root s (fun P => (hmsosRgPlanarParts β hR P).2.1 ≠ 0)).Finite ∧
      (rgPlanarRootedPatterns root s (fun P => (hmsosRgPlanarParts β hR P).2.1 ≠ 0)).ncard ≤ C₀^s
  planarFatCount : ∀ root (s : ℕ+),
    (rgPlanarRootedPatterns root s (fun P => (hmsosRgPlanarParts β hR P).2.2 ≠ 0)).Finite ∧
      ((rgPlanarRootedPatterns root s (fun P => (hmsosRgPlanarParts β hR P).2.2 ≠ 0)).ncard : ℝ) ≤
        Real.exp (ε*(s : ℕ))
  torus : ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
    ∀ (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
    let a := hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P
    a.1 = a.2.1+a.2.2 ∧
      a.2.1 ≤ ENNReal.ofReal (Real.exp (-c*β^(2/5 : ℝ)*rgTorusPatternSize P)) ∧
      a.2.2 ≤ ENNReal.ofReal (Real.exp (ε*rgTorusPatternSize P)) ∧
      (a.2.2 ≠ 0 → historyBudget β ≤ rgTorusPatternSize P ∧
        IsFatTorusPattern n Θ₁ Θ₂
          (periodicTilePattern n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) : Set _)
          ⟨ε,hε⟩ ⟨historyRadius β/2,hr⟩)
  torusThinCount : ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) root s,
    (rgTorusRootedPatterns T root s (fun P =>
      (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.1 ≠ 0)).Finite ∧
      (rgTorusRootedPatterns T root s (fun P =>
      (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.1 ≠ 0)).ncard ≤ C₀^s
  torusFatCount : ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
    ∀ (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) root (s : ℕ+),
    (rgTorusRootedPatterns T root s (fun P =>
      (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.2 ≠ 0)).Finite ∧
      ((rgTorusRootedPatterns T root s (fun P =>
      (hmsosRgCoefficientParts K hK β hR T n Θ₁ Θ₂ hL P).2.2 ≠ 0)).ncard : ℝ) ≤
        Real.exp ((ε+D/(n : ℕ))*(s : ℕ))

/-- `thm:history-rg-input#check-envelopes`, §6.2.3 [`sec:hmsos-rooting`]. The
budget is the actual `historyBudget β = ceil(sqrt β)`, and the one common
vanishing error controls coefficient growth, fat geometry and rooted counts. -/
theorem hmsosRgInput_checkEnvelopes :
    ∃ (c D : ℝ) (C₀ : ℕ) (ε : ℝ → ℝ),
      0 < c ∧ 0 < D ∧ 0 < C₀ ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
      ∀ᶠ β : ℝ in atTop,
      ∃ (hR : 2 ≤ historyRadius β) (hε : 0 < ε β) (hr : 0 < historyRadius β/2),
        historyBudget β = (⌈Real.sqrt β⌉₊ : ℝ) ∧
        HmsosRgEnvelopeConclusion K hK β c D (ε β) C₀ hR hε hr := by
  obtain ⟨c,C,D,C₀,e,hc,hC,hD,hC₀,helim,hmixed⟩ := mixedEnvelopes
  obtain ⟨Dg,eg,hDg,hglim,hgeometry⟩ := canonicalCompletion_geometryAndCount
  have hdecay : Tendsto (fun β : ℝ => Real.exp (-β/64)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun β : ℝ => -β/64) atTop atBot := by
      simpa [div_eq_mul_inv,mul_comm] using
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1/64 : ℝ)) < 0))
    exact Real.tendsto_exp_atBot.comp hlin
  let ε := fun β => e β+eg β+C*Real.exp (-β/64)
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,add_zero,mul_zero] using (helim.add hglim).add (tendsto_const_nhds.mul hdecay)
  refine ⟨c,Dg,max C₀ 729,ε,hc,hDg,lt_of_lt_of_le (by norm_num) (le_max_right _ _),hlim,?_⟩
  intro K hK
  filter_upwards [hmixed,hgeometry K hK] with β hm hg
  obtain ⟨hR,he,hr,hp,ht⟩ := hm
  obtain ⟨hRg,hg,hrg,hgeom⟩ := hg
  have hε : 0 < ε β := by dsimp [ε]; positivity
  have heε : e β ≤ ε β := by dsimp [ε]; linarith [mul_pos hC (Real.exp_pos (-β/64))]
  have hgε : eg β ≤ ε β := by dsimp [ε]; linarith [mul_pos hC (Real.exp_pos (-β/64))]
  have hCε : C*Real.exp (-β/64) ≤ ε β := by dsimp [ε]; linarith
  refine ⟨hR,hε,hr,rfl,?_,?_,?_,?_,?_,?_⟩
  · intro P
    have hb := hmsosRgPlanarParts_envelopes β c C (e β) C₀ hR he hr hp P
    refine ⟨hb.1,hb.2.1,hb.2.2.1.trans ?_,?_⟩
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hCε (Nat.cast_nonneg _)))
    · intro hf
      obtain ⟨hs,hfin,A,E,hW,hA,harea⟩ := hb.2.2.2 hf
      exact ⟨hs,hfin,A,E,hW,hA,harea.trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal heε) le_rfl)⟩
  · intro root s
    refine ⟨hmsosRgPlanarRooted_finite root s _,?_⟩
    exact (hmsosRgPlanarThinRootedCount_le β hR root s).trans
      ((hp.2.1 root s).2.trans (Nat.pow_le_pow_left (le_max_left _ _) _))
  · intro root s
    refine ⟨hmsosRgPlanarRooted_finite root s _,?_⟩
    exact (Nat.cast_le (α := ℝ)).mpr
      (hmsosRgPlanarFatRootedCount_le β hR root s (hp.2.2 root s).1) |>.trans
        ((hp.2.2 root s).2.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right heε (Nat.cast_nonneg _))))
  · intro T n Θ₁ Θ₂ hn hL P
    have hb := canonicalCoefficients_bounds_of_envelopes K hK β c C D (e β) C₀ hR he hr hp ht
      (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) (hmsosRgPattern_connected T n Θ₁ Θ₂ hL P)
    simp only [hmsosRgPattern_card] at hb
    refine ⟨hb.1,hb.2.1,hb.2.2.1.trans ?_,?_⟩
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hCε (Nat.cast_nonneg _)))
    · intro hf
      have hf' := ((hgeom n Θ₁ Θ₂ hn).1 _ (hmsosRgPattern_connected T n Θ₁ Θ₂ hL P) hf)
      refine ⟨by simpa only [hmsosRgPattern_card,rgTorusPatternSize] using hf'.1,?_⟩
      exact hf'.2.mono_error hgε
  · intro T n Θ₁ Θ₂ hL root s
    exact ⟨Set.toFinite _,(hmsosRgRootedPatternCount T n Θ₁ Θ₂ hL root s _).trans
      (Nat.pow_le_pow_left (le_max_right _ _) _)⟩
  · intro T n Θ₁ Θ₂ hn hL root s
    refine ⟨Set.toFinite _,?_⟩
    exact (Nat.cast_le (α := ℝ)).mpr
      (hmsosRgFatRootedCount_le K hK β hR T n Θ₁ Θ₂ hL root s) |>.trans
        (((hgeom n Θ₁ Θ₂ hn).2 (rgQuotientVertexEquiv hL root) s).2.trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith : eg β+Dg/(n : ℕ) ≤ ε β+Dg/(n : ℕ)) (Nat.cast_nonneg _))))

end
end TiltedIsing.Impl.RG
