-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedGridProbes
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedPhysicalHistory
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedShiftedProbes
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedSymbolRegularity
import Mathlib.Tactic

/-! # Fixed-shell limits of actual finite retained coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Filter Asymptotics
open scoped Topology

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The coefficient of an ordered field word on the finite grid, with
the volume, black-leg Fourier factors and exterior-order sign divided
out. The input partition is in the outgoing field units. -/
@[expose] noncomputable def finiteVolumeBBFGridOrderedConnectedCoeff
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (f : Fin (n + 2) → Fin 4 × AddChar Q[Γ] ℂ) (Z : Algebra d) : ℂ :=
  let e := finiteVolumeBBFGridBasisEquiv Γ grid
  let read := (monomialBasis d).coord (Finset.univ.image (e ∘ f))
  let b := Pi.basisFun ℂ (Fin (2 * d))
  let coeff (a : Fin 4 × AddChar Q[Γ] ℂ) :=
    if a.1.val % 2 = 0 then (Fintype.card Q[Γ] : ℂ)⁻¹ else 1
  let N := (Fintype.card Q[Γ] : ℂ) * (∏ i, coeff (f i)) *
    read (ExteriorAlgebra.ιMulti ℂ (n + 2) (b ∘ e ∘ f))
  read (finiteVolumeConnectedInteraction Z) / N

private theorem winding_isLittleO_of_sqrt_spacing
    (size : ℕ → ℝ) (hsize : Tendsto size atTop atTop) (hs : ∀ N, 0 < size N)
    {s c M : ℝ} (hs' : 0 < s) (hc : 0 < c) (E : ℕ → ℂ)
    (hE : ∀ᶠ N in atTop, ‖E N‖ ≤ M * Real.exp (-c * Real.sqrt (size N * s))) :
    E =o[atTop] (fun N => (Real.sqrt (size N))⁻¹) := by
  have hdecay : Tendsto (fun N => Real.sqrt (size N) *
      (M * Real.exp (-c * Real.sqrt (size N * s)))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c * Real.sqrt s)
      (mul_pos hc (Real.sqrt_pos.2 hs'))).comp (Real.tendsto_sqrt_atTop.comp hsize)).const_mul M
    rw [mul_zero] at h
    apply h.congr
    intro N
    simp only [Function.comp_apply, Real.rpow_one, Real.sqrt_mul (hs N).le]
    ring_nf
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hE, hdecay.eventually_lt tendsto_const_nhds hε] with N hN hsmall
  have hz : 0 < Real.sqrt (size N) := Real.sqrt_pos.2 (hs N)
  rw [Real.norm_of_nonneg (inv_pos.mpr hz).le, ← div_eq_mul_inv, le_div_iff₀ hz]
  exact ((mul_le_mul_of_nonneg_right hN hz.le).trans_eq (mul_comm _ _)).trans hsmall.le

set_option backward.isDefEq.respectTransparency false in
/-- Once the exact finite class and winding estimate hold for a cofinal
family, the ordered finite coefficients at each fixed shell converge to
the two unrescaled sampled readouts. Both kinetic tests and the quartic
use the same partition in each volume. This applies in particular with
`j = 2` and a finite history that retains scale `3`. The already
identified finite class is taken at outgoing scale `j + 1`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.unrescaledReadouts_tendsto_of_actualGridWinding
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow) (hO : O.FlowIsCausal)
    (j : ℕ)
    (T : ℕ → RGTorusShape) [∀ N, Fintype Q[rgPeriodLattice (T N).basis]]
    {C c M κ ρ : ℝ} (hC : 0 < C) (hc : 0 < c) (_hM : 0 ≤ M)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hshape : ∀ N, rgTorusShapeNorm (T N) ≤ C)
    (hscale : Tendsto (fun N => ((T N).scale : ℝ)) atTop atTop)
    (θ : ℕ → AddChar (ℤ × ℤ) ℂ) (hθ : ∀ N z, ‖θ N z‖ = 1)
    (d : ℕ → ℕ) (grid : ∀ N, Fin (d N) ≃ FiniteVolumeBBFGrid (rgPeriodLattice (T N).basis))
    (Z : ∀ N, Algebra (d N)) :
    let Γ N := rgPeriodLattice (T N).basis
    let size (N : ℕ) : ℝ := (T N).scale
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ N := finiteVolumeBBFFlavorTwist D.shell.p (θ N)
    let phase N := finiteVolumeBBFGridRowPhase (Γ N) (τ N)
    let active N := coefficientRgRetainedCutoffModes D (j + 1)
      (finiteVolumeBBFGridMomentum (Γ N) (τ N) ∘ grid N)
    let P N := finiteVolumeActiveModeProjection (active N)
    let pol N := finiteVolumeBBFGridChartPolynomial (Γ N) D.shell.p (τ N) (grid N) κ ρ s
    let K := coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction (j + 1)
    ∀ (hK : K.FiniteAt κ ρ s) (hphase : ∀ N a z, ‖phase N a z‖ = 1),
    (∀ᶠ N in atTop, ∃ U : FiniteVolumeJetChart (Γ N),
      (Quotient.mk _ (finiteVolumeConnectedInteraction (Z N)) : FiniteVolumeModeClass (P N)) =
          Quotient.mk _ (pol N U) ∧
      ‖U - K.periodizedChart (Γ N) (fun _ a i => phase N (a i.succ).1)
        (fun _ a i z => hphase N (a i.succ).1 z) κ ρ s hκ.le hρ hs hK‖ ≤
        M * Real.exp (-c * Real.sqrt (size N * s))) →
    let u N := (Real.sqrt (size N))⁻¹
    let W := sourceRGGaussianStep D O.normalizedShells j
      (sourceRGSampledSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j)
    let ζ := O.prescribedHistory.normalization j
    let l := W.localReadout (infraredScale (criticalHalfCutoff D).shell (j + 1))
    let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
    ∃ c₀ c₁ c₄ : ∀ N, AddChar Q[Γ N] ℂ,
      let F₂ (c₂ : ∀ N, AddChar Q[Γ N] ℂ) N :=
        finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N)
          (fun i : Fin 2 => (jetQuadraticLabels 0 i, c₂ N)) (Z N)
      let F₄ N := finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N)
        (fun i : Fin 4 => (i, if infraredLabelFlavor i = 0 then c₀ N else c₄ N)) (Z N)
      Tendsto (fun N => ((ζ * ((F₂ c₁ N - F₂ c₀ N) / (u N : ℂ))) / L).re) atTop
        (𝓝 ((l.slope 0 0 / L).re)) ∧
      Tendsto (fun N => (ζ ^ 2 * F₄ N).re) atTop (𝓝 l.quartic.re) := by
  intro Γ size s hs τ phase active P pol K hK hphase hwind u W ζ l L
  have hζ : O.prescribedHistory.normalization j ≠ 0 := by
    rw [O.normalization_eq_referenceRatio_of_causal hO j]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (O.referenceNormalization_pos (j + 1)).ne')
      (Complex.ofReal_ne_zero.mpr (O.referenceNormalization_pos j).ne')
  obtain ⟨c₀, c₁, c₄, hu, hq₀, hq₁, hq₄, hb₀, hb₁, hdir⟩ :=
    coefficientRgSampledGridSecant_of_cofinal T hC hshape hscale θ hθ D.shell.p
  let q N (w : Fin 2) χ := finiteVolumeBBFGridMomentum (Γ N) (τ N) (w, χ)
  let q₀ N := q N 0 (c₀ N)
  let q₁ N := q N 0 (c₁ N)
  let q₄ N := q N 1 (c₄ N)
  let f₂ (c₂ : ∀ N, AddChar Q[Γ N] ℂ) N (i : Fin 2) := (jetQuadraticLabels 0 i, c₂ N)
  let f₄ N (i : Fin 4) := (i, if infraredLabelFlavor i = 0 then c₀ N else c₄ N)
  let qword N (i : Fin 4) := if infraredLabelFlavor i = 0 then q₀ N else q₄ N
  let a (x : ℝ × ℝ) := K.symbol 1 (jetQuadraticLabels 0) (fun _ => x)
  let b := K.symbol 3 id
  have hword : Tendsto qword atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : infraredLabelFlavor i = 0
    · simpa only [qword, hi, ite_true, Pi.zero_apply] using hq₀
    · simpa only [qword, hi, ite_false, Pi.zero_apply] using hq₄
  have hdiag : DifferentiableAt ℝ a 0 := by
    have ha := hK.symbol_differentiable hκ hρ hs 0 (jetQuadraticLabels 0)
    exact ha.differentiableAt.comp 0 (differentiableAt_pi.mpr fun _ => differentiableAt_id)
  have hsmall (q' : ℕ → ℝ × ℝ) (hq' : Tendsto q' atTop (𝓝 0)) :
      ∀ᶠ N in atTop, adaptedInfraredCutoff D (j + 1) (q' N) ≠ 0 := by
    have hcA : Continuous (fun x => momentumNorm (D.A x)) := by
      unfold momentumNorm
      fun_prop
    have ht := ((hcA.tendsto 0).comp hq')
    have hz : momentumNorm (D.A 0) = 0 := by simp [momentumNorm]
    rw [hz] at ht
    exact (ht.eventually_lt tendsto_const_nhds hs).mono fun N h => by
      rw [coefficientRgAdaptedCutoff_eq_one_of_plateau D (j + 1) (q' N) h.le]
      exact one_ne_zero
  have hterm {n : ℕ} (f : ∀ N, Fin (n + 2) → Fin 4 × AddChar Q[Γ N] ℂ)
      (hinj : ∀ N, Function.Injective (f N))
      (hrec : ∀ N, InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p
        (Prod.fst ∘ f N) (fun k => q N (infraredLabelFlavor (f N k).1) (f N k).2) i))
      (hactive : ∀ᶠ N in atTop, ∀ i, adaptedInfraredCutoff D (j + 1)
        (q N (infraredLabelFlavor (f N i).1) (f N i).2) ≠ 0) :
      (fun N => finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N) (f N) (Z N) -
        K.symbol (n + 1) (Prod.fst ∘ f N)
          (fun k => q N (infraredLabelFlavor (f N k).1) (f N k).2)) =o[atTop] u := by
    let rate := (max 1 (Real.pi / s)) ^ (2 * (n + 2)) /
      (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)
    have hr : 0 ≤ rate := by positivity
    apply winding_isLittleO_of_sqrt_spacing size hscale (fun N => by
      dsimp [size]; exact_mod_cast (T N).scale.pos) hs hc (M := rate * M)
    filter_upwards [hwind, hactive] with N ⟨U, heq, he⟩ hA
    have hfA (i : Fin (n + 2)) :
        (grid N).symm (infraredLabelFlavor (f N i).1, (f N i).2) ∈ active N := by
      simpa [active, coefficientRgRetainedCutoffModes, q] using hA i
    have hv := finiteVolumeBBFGrid_retainedProbe_sub_le_of_periodized K (Γ N) (τ N)
      (fun w z => by
        simp only [τ, finiteVolumeBBFFlavorTwist, AddChar.mul_apply, norm_mul, hθ, mul_one]
        exact Complex.norm_exp_I_mul_ofReal _)
      (grid N) κ ρ s hκ.le hρ hs hK U (f N) (hinj N) (active N) hfA (Z N)
      (hphase N) (hrec N) heq
    change ‖_‖ ≤ rate * _ at hv
    exact hv.trans ((mul_le_mul_of_nonneg_left he hr).trans_eq (by ring))
  have hlabel₂ (i : Fin 2) : infraredLabelFlavor (jetQuadraticLabels 0 i) = 0 := by
    fin_cases i <;> decide
  have hrec₂ (x : ℝ × ℝ) : InfraredReciprocalMomentum
      (∑ i : Fin 2, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels 0) (fun _ => x) i) := by
    refine ⟨0, 0, ?_⟩
    rw [Fin.sum_univ_two]
    change (D.shell.p 0 + x) + -(D.shell.p 0 + x) = _
    simp only [add_neg_cancel, Int.cast_zero, mul_zero]
    rfl
  have h₂ (c₂ : ∀ N, AddChar Q[Γ N] ℂ)
      (hc₂ : Tendsto (fun N => q N 0 (c₂ N)) atTop (𝓝 0)) :
      (fun N => finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N) (f₂ c₂ N) (Z N) -
        a (q N 0 (c₂ N))) =o[atTop] u := by
    have hinj₂ (N : ℕ) : Function.Injective (f₂ c₂ N) :=
      fun _ _ hij => jetQuadraticLabels_injective 0 (congrArg Prod.fst hij)
    have hproj (N : ℕ) : Prod.fst ∘ f₂ c₂ N = jetQuadraticLabels 0 := rfl
    simpa only [hproj, f₂, hlabel₂, a, Nat.zero_add] using
      hterm (f₂ c₂) hinj₂
        (fun N => by
          simp only [f₂, hlabel₂]
          exact hrec₂ (q N 0 (c₂ N)))
        ((hsmall _ hc₂).mono fun N h i => by simpa only [f₂, hlabel₂] using h)
  have hword_eq (N : ℕ) (i : Fin 4) :
      q N (infraredLabelFlavor (f₄ N i).1) (f₄ N i).2 = qword N i := by
    by_cases hi : infraredLabelFlavor i = 0
    · simp [f₄, qword, q₀, hi]
    · have h₁ : infraredLabelFlavor i = 1 := Fin.eq_one_of_ne_zero _ hi
      simp [f₄, qword, q₄, h₁]
  have hrec₄ (N : ℕ) : InfraredReciprocalMomentum
      (∑ i : Fin 4, infraredPhysicalMomenta D.shell.p id (qword N) i) := by
    refine ⟨0, 0, ?_⟩
    rw [Fin.sum_univ_four]
    change (D.shell.p 0 + q₀ N) + -(D.shell.p 0 + q₀ N) +
      (D.shell.p 1 + q₄ N) + -(D.shell.p 1 + q₄ N) = _
    simp only [add_neg_cancel, zero_add, Int.cast_zero, mul_zero]
    rfl
  have h₄ := hterm f₄ (fun _ _ _ h => congrArg Prod.fst h)
    (fun N => by
      simp only [hword_eq]
      exact hrec₄ N)
    (by filter_upwards [hsmall q₀ hq₀, hsmall q₄ hq₄] with N h₀ h₄ i
        rw [hword_eq]
        unfold qword
        split_ifs <;> assumption)
  have hquartic : (fun N => finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N) (f₄ N) (Z N) -
      b (qword N)) =o[atTop] u := by
    change _ =o[atTop] _ at h₄
    simp only [hword_eq] at h₄
    exact h₄
  have hu₀ : Tendsto u atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp hscale).inv_tendsto_atTop
  refine ⟨c₀, c₁, c₄, ?_⟩
  exact O.unrescaledReadouts_tendsto_of_shiftedProbes hO j u q₀ q₁ qword
    (fun N => finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N) (f₂ c₀ N) (Z N))
    (fun N => finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N) (f₂ c₁ N) (Z N))
    (fun N => finiteVolumeBBFGridOrderedConnectedCoeff (Γ N) (grid N) (f₄ N) (Z N))
    (fderiv ℝ a 0) (.of_forall fun N => (hu N).ne') hq₀ hq₁ hword hb₀ hb₁ hdir hζ
    hdiag.hasFDerivAt (hK.symbol_continuous hκ.le hρ hs 2 id).continuousAt
    (h₂ c₀ hq₀) (h₂ c₁ hq₁) (hquartic.trans_tendsto hu₀)

end TiltedIsing.Impl.RG
