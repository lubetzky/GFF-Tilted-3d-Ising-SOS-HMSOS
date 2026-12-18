-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredReadout

/-! # Thermodynamic readout from a bounded Taylor remainder

The actual centered readout has the same fixed-scale limit as the
anchored jets, since the remaining site polynomial has the exact
Taylor order and a uniformly bounded rooted activity. This is the
readout transfer, GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open scoped ENNReal
open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- Once the anchored coefficients converge, the actual readouts
converge to the same coefficients. A bounded irrelevant activity
suffices to discharge the finite-size sampler error, even with a
different sampling grid at each volume. -/
theorem localValuesConverge_of_anchored_taylorActivity
    (c0 : ℝ) (hc : 0 < c0) (J : ℕ)
    (V : (L : ℝ) → Alg (irDim c0 L)) (F : ℝ → LocalValues) (r : LocalValues)
    {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ)
    (hrep : ∀ᶠ L : ℝ in atTop, ∃ N : ℕ, 0 < N ∧ ∃ I : Algebra (taylorJetDim N),
      projectPureLocalModes (lowShellModes c0 L J) (V L) =
        projectPureLocalModes (lowShellModes c0 L J)
          (taylorJetReadout c0 L N I + localValuesPolynomial c0 L (F L)) ∧
      (∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ I g ≤
        ENNReal.ofReal (δ * (L/N)^2)) ∧
      (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
        shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2))
    (hν : ∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w)))
    (hgrad : ∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w)))
    (h4 : Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic)) :
    LocalValuesConverge c0 V ∧ limitLocalValues c0 V = r := by
  obtain ⟨L₀, h₀⟩ := eventually_atTop.mp hrep
  let a := 2 * Real.pi
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  let M₀ := max (max (a / c0) a) (L₀ / (2 : ℝ)^J)
  refine localValuesConverge_of_dyadic_sampler_error c0 J V F r (24 * D * δ * a) M₀
    hν hgrad h4 ?_
  intro M hM L hL
  have hj : 0 < (2 : ℝ)^J := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hMa : a ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hMp : 0 < M := ha.trans_le hMa
  have hLp : 0 < L := (mul_pos hMp hj).trans_le hL
  have hMin : a / c0 ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hsize : a * 2^J ≤ L := (mul_le_mul_of_nonneg_right hMa hj.le).trans hL
  have hL₀ : L₀ ≤ L :=
    ((div_le_iff₀ hj).mp ((le_max_right _ _).trans hM)).trans hL
  obtain ⟨N, hN, I, hsplit, hI, hgain⟩ := h₀ L hL₀
  have he := finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hLp J
    ((mul_le_mul_of_nonneg_right hMin hj.le).trans hL) _ _ _ hsplit
  have hb := finiteLocalValues_taylorIrrelevant_le_of_activity c0 hLp hN J hsize
    hκ hρ hδ I hI hgain
  have hq : a * 2^J / L ≤ a / M := by
    rw [mul_div_assoc, div_eq_mul_inv a M]
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [div_le_iff₀ hLp, inv_mul_eq_div, le_div_iff₀ hMp]
    simpa only [mul_comm] using hL
  have hB : 24 * D * δ * (a * 2^J / L) ≤ 24 * D * δ * a / M := by
    calc
      _ ≤ (24 * D * δ) * (a / M) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := (mul_div_assoc _ _ _).symm
  rw [← he] at hb
  exact ⟨fun w => (hb.1 w).trans hB, fun w => (hb.2.1 w).trans hB, hb.2.2.trans hB⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
