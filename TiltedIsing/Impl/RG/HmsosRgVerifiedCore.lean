-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgInputCheckEnvelopes
public import TiltedIsing.Impl.RG.HmsosRgInputCheckLocality
public import TiltedIsing.Impl.RG.HmsosRgTorusShape

/-! # The verified HMSOS coefficient core for RGAdmissible

§4 [`sec:model-grassmann`]; §6.2.3 [`sec:hmsos-rooting`]. This is the portion of the generic
RG input supplied by the four coefficient checks. It does not assume the
marked-witness condition or the source representation. The torus shape is
the genuine standard physical period basis, rather than a second graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris Filter Topology
noncomputable section

/-- Verified fields for the HMSOS generic RG coefficient family. The
remaining presentation bridges to `RGAdmissible` are described below. -/
structure HmsosRgVerifiedCore (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) where
  c₀ : ℝ
  c₀_pos : 0 < c₀
  C₀ : ℕ
  C₀_pos : 0 < C₀
  entropyCorrection : ℝ
  entropyCorrection_pos : 0 < entropyCorrection
  epsilon : ℝ → ℝ
  epsilon_tendsto_zero : Tendsto epsilon atTop (𝓝 0)
  betaThreshold : ℝ
  betaThreshold_pos : 0 < betaThreshold
  radiusTwo : ∀ β, betaThreshold ≤ β → 2 ≤ historyRadius β
  epsilon_pos : ∀ β, betaThreshold ≤ β → 0 < epsilon β
  radius_pos : ∀ β, betaThreshold ≤ β → 0 < historyRadius β/2
  envelopes : ∀ β (hβ : betaThreshold ≤ β),
    HmsosRgEnvelopeConclusion K hK β c₀ entropyCorrection (epsilon β) C₀
      (radiusTwo β hβ) (epsilon_pos β hβ) (radius_pos β hβ)
  positive : ∀ β (hβ : betaThreshold ≤ β),
    HmsosRgPositiveConclusion K hK β (radiusTwo β hβ)
  cstar : ℝ
  cstar_pos : 0 < cstar
  small_lifts : ∀ β (hβ : betaThreshold ≤ β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+),
    1000 ≤ (n : ℕ) →
    ∀ (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
      ∀ E : CanonicalPlanarExtension (hmsosRgPattern T n Θ₁ Θ₂ hL P.1),
        hmsosRgCoefficientParts K hK β (radiusTwo β hβ) T n Θ₁ Θ₂ hL P =
          E.coefficients β (radiusTwo β hβ)
  commonBulk : ∀ β (hβ : betaThreshold ≤ β) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+),
    1000 ≤ (n : ℕ) →
    ∀ (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
      ∃ L : HmsosRgSmallLift (hmsosRgPattern T n Θ₁ Θ₂ hL P.1),
        rgPlanarPatternSize L.pattern = rgTorusPatternSize P ∧
        hmsosRgCoefficientParts K hK β (radiusTwo β hβ) T n Θ₁ Θ₂ hL P =
          hmsosRgPlanarParts β (radiusTwo β hβ) L.pattern
  exceptions : ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+), 1000 ≤ (n : ℕ) →
    ∀ (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      ¬ IsSmallCanonicalPattern K hK (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) →
        cstar*(n : ℕ) ≤ rgTorusPatternSize P
  fatRadius_tendsto_top : Tendsto historyRadius atTop atTop
  fatSize_tendsto_top : Tendsto historyBudget atTop atTop
  thinScale_tendsto_top : Tendsto (fun β : ℝ => c₀*β^(2/5 : ℝ)) atTop atTop

/-- The verified coefficient core exists uniformly in the temperature and
all physical periods after one threshold depending only on compact slopes. -/
theorem hmsosRgVerifiedCore_exists
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Nonempty (HmsosRgVerifiedCore K hK) := by
  obtain ⟨c,D,C₀,ε,hc,hD,hC₀,hlim,henv⟩ := hmsosRgInput_checkEnvelopes
  obtain ⟨cstar,hcs,hlocal⟩ := hmsosRgInput_checkLocality K hK
  have hevent : ∀ᶠ β : ℝ in atTop,
      0 < β ∧ ∃ (hR : 2 ≤ historyRadius β) (he : 0 < ε β) (hr : 0 < historyRadius β/2),
        HmsosRgEnvelopeConclusion K hK β c D (ε β) C₀ hR he hr ∧
        HmsosRgPositiveConclusion K hK β hR := by
    filter_upwards [henv K hK,hmsosRgInput_checkPositive K hK,eventually_gt_atTop (0 : ℝ)]
      with β he hp hβ
    obtain ⟨hR,hε,hr,hbudget,he⟩ := he
    obtain ⟨hR',hp⟩ := hp
    exact ⟨hβ,hR,hε,hr,he,hp⟩
  obtain ⟨b,hb⟩ := (eventually_atTop.mp hevent)
  let b₀ := max b 1
  have hall (β : ℝ) (hβ : b₀ ≤ β) := hb β ((le_max_left b 1).trans hβ)
  let hR := fun β hβ => (hall β hβ).2.choose
  let he := fun β hβ => (hall β hβ).2.choose_spec.choose
  let hr := fun β hβ => (hall β hβ).2.choose_spec.choose_spec.choose
  have hec (β : ℝ) (hβ : b₀ ≤ β) := (hall β hβ).2.choose_spec.choose_spec.choose_spec
  refine ⟨{
    c₀ := c, c₀_pos := hc, C₀ := C₀, C₀_pos := hC₀
    entropyCorrection := D, entropyCorrection_pos := hD
    epsilon := ε, epsilon_tendsto_zero := hlim
    betaThreshold := b₀, betaThreshold_pos := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    radiusTwo := hR, epsilon_pos := he, radius_pos := hr
    envelopes := fun β hβ => (hec β hβ).1
    positive := fun β hβ => (hec β hβ).2
    cstar := cstar, cstar_pos := hcs
    small_lifts := fun β hβ T n Θ₁ Θ₂ hn hL P hs =>
      (hlocal β (hR β hβ) T n Θ₁ Θ₂ hn hL P).1 hs
    commonBulk := fun β hβ T n Θ₁ Θ₂ hn hL P hs =>
      (hlocal β (hR β hβ) T n Θ₁ Θ₂ hn hL P).2.2.2.2 hs
    exceptions := ?_
    fatRadius_tendsto_top := witnessPowerScale_atTop (by norm_num)
    fatSize_tendsto_top := ?_
    thinScale_tendsto_top := ?_ }⟩
  · intro T n Θ₁ Θ₂ hn hL P hns
    obtain ⟨hβ,hR,he,hr,hec⟩ := hall b₀ le_rfl
    exact (hlocal b₀ hR T n Θ₁ Θ₂ hn hL P).2.2.1 hns
  · have hb : historyBudget = witnessBudget := by
      funext β
      exact mixedHistoryBudget_eq β
    rw [hb]
    exact witnessPowerScale_atTop (by norm_num)
  · exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop hc

/-- The assembled, actual coefficient core. All proof choices are irrelevant
to the previously defined coefficient functions. -/
def hmsosRgVerifiedCore (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    HmsosRgVerifiedCore K hK := Classical.choice (hmsosRgVerifiedCore_exists K hK)

/-- The real planar envelope fields of `RGAdmissible`, with the actual
coefficient parts used as envelopes. Finiteness has already been discharged. -/
theorem HmsosRgVerifiedCore.planar_real_envelopes
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}
    (D : HmsosRgVerifiedCore K hK) (β : ℝ) (hβ : D.betaThreshold ≤ β)
    (P : RGPlanarPattern) :
    let b := hmsosRgPlanarRealParts β (D.radiusTwo β hβ) P
    0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ |b.1| ≤ b.2.1+b.2.2 ∧
      b.2.1 ≤ Real.exp (-D.c₀*β^(2/5 : ℝ)*rgPlanarPatternSize P) ∧
      b.2.2 ≤ Real.exp (D.epsilon β*rgPlanarPatternSize P) := by
  have hp := (D.positive β hβ).planar P
  have he := (D.envelopes β hβ).planar P
  dsimp only [hmsosRgPlanarRealParts]
  refine ⟨hp.2.2.2.1,hp.2.2.2.2.1,?_,?_,?_⟩
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_of_eq hp.2.2.2.2.2
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he.2.1
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he.2.2.1

/-- The real torus envelope fields of `RGAdmissible` on its edge-orbit
carrier, with the source constants and no coefficient-finiteness premise. -/
theorem HmsosRgVerifiedCore.torus_real_envelopes
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K}
    (D : HmsosRgVerifiedCore K hK) (β : ℝ) (hβ : D.betaThreshold ≤ β)
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+) (hn : 1000 ≤ (n : ℕ))
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) :
    let b := hmsosRgRealParts K hK β (D.radiusTwo β hβ) T n Θ₁ Θ₂ hL P
    0 ≤ b.2.1 ∧ 0 ≤ b.2.2 ∧ |b.1| ≤ b.2.1+b.2.2 ∧
      b.2.1 ≤ Real.exp (-D.c₀*β^(2/5 : ℝ)*rgTorusPatternSize P) ∧
      b.2.2 ≤ Real.exp (D.epsilon β*rgTorusPatternSize P) := by
  have hp := ((D.positive β hβ).torus T n Θ₁ Θ₂ hn hL).1 P
  have he := (D.envelopes β hβ).torus T n Θ₁ Θ₂ hn hL P
  dsimp only [hmsosRgRealParts]
  refine ⟨hp.2.2.2.1,hp.2.2.2.2.1,?_,?_,?_⟩
  · rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_of_eq hp.2.2.2.2.2
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he.2.1
  · simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he.2.2.1

end
end TiltedIsing.Impl.RG
