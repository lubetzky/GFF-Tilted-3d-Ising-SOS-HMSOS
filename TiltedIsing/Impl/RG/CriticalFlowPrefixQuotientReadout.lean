-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowQuotientProbeBound
public import TiltedIsing.Impl.RG.CriticalFlowFiniteVolumeProbeComparison
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFClassReadout
import Mathlib.Tactic

/-! # Quadratic probes of the quotient chart at a fixed prefix

§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A quadratic symbol reads just
one label sector of the weighted chart. At a fixed scale the chart
error therefore controls the divided-difference error uniformly in
the volume.
-/

public section
open Classical Filter
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- A quadratic Fourier probe has operator bound (2s/\rho^2) in the
weighted quotient chart, for momenta of coordinate size at most
the chart scale. -/
theorem finiteVolumeJetChart_quadraticProbe_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ s)
    (K : FiniteVolumeJetChart Γ) :
    ‖finiteVolumeJetChartSymbolCLM Γ κ ρ s 0 α p K‖ ≤ 2 * s / ρ ^ 2 * ‖K‖ := by
  let row := finiteVolumeJetChartDecode Γ κ ρ s K
  let phase (q : Fin 1 → Q[Γ]) : ℂ :=
    ∏ j : Fin 1, finiteVolumeJetChargeCharacter (α j.succ) (p j.succ)
      (infraredTorusImageEquiv Γ (q j, 0))
  let test (a : Fin 2 → JetLeg) (q : Fin 1 → Q[Γ]) : ℂ :=
    if (fun i => (a i).1) = α then phase q *
      jetWordMultiplier (fun i => (a i).1) (fun i => (a i).2) p else 0
  have htest (a q) : ‖test a q‖ ≤ s ^ jetWordOrder a := by
    unfold test
    split_ifs
    · apply finiteVolumeJetProbe_test_norm_le a p hp
      exact (show ‖phase q‖ = 1 from by
        unfold phase
        rw [norm_prod]
        exact Finset.prod_eq_one fun i _ => Complex.norm_exp_I_mul_ofReal _).le
    · simp only [norm_zero]
      positivity
  have he : (∑ a, ∑ q, row 0 a q * test a q) =
      finiteVolumeJetRowSymbol Γ row 0 α p := by
    unfold finiteVolumeJetRowSymbol
    simp only [tsum_fintype, Finset.sum_mul]
    let A := Finset.univ.filter (fun a : Fin 2 → JetLeg => (fun i => (a i).1) = α)
    have hfilter : (∑ a, ∑ q, row 0 a q * test a q) =
        ∑ a ∈ A, ∑ q, row 0 a q * (phase q *
          jetWordMultiplier (fun i => (a i).1) (fun i => (a i).2) p) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : (fun i => (a i).1) = α <;> simp [test, ha]
    rw [hfilter]
    symm
    refine Finset.sum_bij (fun m _ i => (α i, m i)) ?_ ?_ ?_ ?_
    · intro m _
      simp [A]
    · intro m _ m' _ hm
      funext i
      exact congrArg (fun f : Fin 2 → JetLeg => (f i).2) hm
    · intro a ha
      have hα := (Finset.mem_filter.mp ha).2
      refine ⟨fun i => (a i).2, Finset.mem_univ _, ?_⟩
      funext i
      exact Prod.ext (congrFun hα i).symm rfl
    · intro m _
      apply Finset.sum_congr rfl
      intro q _
      simp only [phase]
      rw [mul_assoc]
  have h := finiteVolumeJetRowNorm_quadratic_probe_le Γ row test (ρ := ρ) hκ hs htest
  have hread : finiteVolumeJetChartSymbolCLM Γ κ ρ s 0 α p K =
      finiteVolumeJetRowSymbol Γ row 0 α p :=
    finiteVolumeJetChartSymbolCLM_apply Γ κ ρ s 0 α p K
  have hnorm : finiteVolumeJetRowNorm Γ row κ ρ s = ENNReal.ofReal ‖K‖ :=
    finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs K
  rw [he, ← hread, hnorm] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (norm_nonneg K)).mp h
  calc
    _ = ((ρ ^ 2 / (2 * s)) * ‖finiteVolumeJetChartSymbolCLM Γ κ ρ s 0 α p K‖) /
        (ρ ^ 2 / (2 * s)) := (mul_div_cancel_left₀ _ (by positivity)).symm
    _ ≤ ‖K‖ / (ρ ^ 2 / (2 * s)) := div_le_div_of_nonneg_right hreal (by positivity)
    _ = 2 * s / ρ ^ 2 * ‖K‖ := by rw [div_div_eq_mul_div]; ring

/-- After subtracting the same bulk jet on both sides, the winding
reserve in the chart bounds the error of the unrescaled probe. -/
theorem finiteVolumeJetChart_quadraticProbe_sub_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ s)
    (U V correction : FiniteVolumeJetChart Γ) :
    let read := finiteVolumeJetChartSymbolCLM Γ κ ρ s 0 α p
    ‖read U - read V‖ ≤ 2 * s / ρ ^ 2 * ‖(U - correction) - (V - correction)‖ := by
  intro read
  rw [← map_sub, show (U - correction) - (V - correction) = U - V by abel]
  exact finiteVolumeJetChart_quadraticProbe_le Γ κ ρ s hκ hρ hs α p hp (U - V)

/-- A common quotient probe with localized winding estimates for
both symbols identifies their derivatives at zero. The correction
may depend on the size of the quotient. -/
theorem criticalSlope_eq_of_sharedQuotientWinding
    (Γ : ℕ → AddSubgroup (ℤ × ℤ)) [∀ N, Fintype Q[Γ N]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (p : ℕ → Fin 2 → ℝ × ℝ)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    {b c B₁ B₂ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ) + 1) ≤ |u N|)
    (hp : ∀ᶠ N : ℕ in atTop, ∀ i j, |jetMomentumCoordinate (p N i) j| ≤ s)
    (X U V correction : ∀ N, FiniteVolumeJetChart (Γ N))
    {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    let probe := fun N => finiteVolumeJetChartSymbolCLM (Γ N) κ ρ s 0 α (p N)
    (∀ᶠ N : ℕ in atTop, probe N (U N) = f (u N) ∧ probe N (V N) = g (u N)) →
    (∀ᶠ N : ℕ in atTop, ‖(U N - correction N) - (X N - correction N)‖ ≤
      B₁ * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) →
    (∀ᶠ N : ℕ in atTop, ‖(X N - correction N) - (V N - correction N)‖ ≤
      B₂ * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) →
    deriv f 0 = deriv g 0 := by
  intro probe hread hU hV
  apply criticalSlope_eq_of_approximateProbes hf hg u hu
  refine criticalFiniteProbe_tendsto_normalizedError_of_winding u (f ∘ u) (g ∘ u)
    hb hc hs hspace (B := (2 * s / ρ ^ 2) * (B₁ + B₂)) ?_
  filter_upwards [hp, hread, hU, hV] with N hpN hreadN hUN hVN
  change ‖f (u N) - g (u N)‖ ≤ _
  rw [← hreadN.1, ← hreadN.2]
  have h₁ := finiteVolumeJetChart_quadraticProbe_sub_le (Γ N) κ ρ s hκ hρ hs
    α (p N) hpN (U N) (X N) (correction N)
  have h₂ := finiteVolumeJetChart_quadraticProbe_sub_le (Γ N) κ ρ s hκ hρ hs
    α (p N) hpN (X N) (V N) (correction N)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (probe N (X N)) _).trans
    ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hUN (by positivity)))
      (h₂.trans (mul_le_mul_of_nonneg_left hVN (by positivity)))).trans_eq ?_)
  ring

/-- On the allowed reciprocal probes a periodized representative
reads exactly its bulk symbol, including the derivative-field factors. -/
theorem JetKernel.periodizedChart_quadraticProbe_eq
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 4 → AddChar Γ ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : V.FiniteAt κ ρ s)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hq : ∀ i, (finiteVolumeJetChargeCharacter (α i) (q i)).compAddMonoidHom
      Γ.subtype = τ (α i)) :
    let T := V.periodizedChart Γ (fun _ a i => τ (a i.succ).1)
      (fun _ a i γ => hτ (a i.succ).1 γ) κ ρ s hκ hρ hs hV
    finiteVolumeJetChartSymbolCLM Γ κ ρ s 0 α q T = V.symbol 1 α q := by
  intro T
  rw [finiteVolumeJetChartSymbolCLM_apply]
  rw [(V.periodizedChart_norm_le Γ (fun _ a i => τ (a i.succ).1)
    (fun _ a i γ => hτ (a i.succ).1 γ) κ ρ s hκ hρ hs hV).1]
  exact V.periodizedRelativeRow_symbol_eq Γ τ 0 α q hq hκ hρ hs hV

/-- The quotient comparison is in the unrescaled scalar units of the
reference recursion. The inner and outer charts have the same linear
dispersion. -/
theorem criticalReferenceScalarReadout_eq_of_sharedQuotientWinding
    (D : AdaptedInfraredCutoffData) (j : ℕ) (K L : JetKernel D.shell.p)
    (Γ : ℕ → AddSubgroup (ℤ × ℤ)) [∀ N, Fintype Q[Γ N]]
    (κ ρ s : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝[≠] 0))
    {b c B₁ B₂ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hspace : ∀ᶠ N : ℕ in atTop, b / ((N : ℝ) + 1) ≤ |u N|)
    (hp : ∀ᶠ N : ℕ in atTop, ∀ a, |jetMomentumCoordinate (u N • jetMomentumBasis 0) a| ≤ s)
    (X U V correction : ∀ N, FiniteVolumeJetChart (Γ N)) :
    let f := fun t : ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    let g := fun t : ℝ => L.symbol 1 (jetQuadraticLabels 0) (fun _ => t • jetMomentumBasis 0)
    let probe := fun N => finiteVolumeJetChartSymbolCLM (Γ N) κ ρ s 0 (jetQuadraticLabels 0)
      (fun _ => u N • jetMomentumBasis 0)
    K.FiniteAt κ ρ s → L.FiniteAt κ ρ s →
    (∀ᶠ N : ℕ in atTop, probe N (U N) = f (u N) ∧ probe N (V N) = g (u N)) →
    (∀ᶠ N : ℕ in atTop, ‖(U N - correction N) - (X N - correction N)‖ ≤
      B₁ * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) →
    (∀ᶠ N : ℕ in atTop, ‖(X N - correction N) - (V N - correction N)‖ ≤
      B₂ * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) →
    criticalReferenceScalarReadout (criticalHalfCutoff D) j K = criticalReferenceScalarReadout D j L := by
  intro f g probe hK hL hread hU hV
  have hf : DifferentiableAt ℝ f 0 := hK.symbolLine_differentiableAt_zero hκ hρ hs 0
    (jetQuadraticLabels 0) (fun _ => jetMomentumBasis 0)
  have hg : DifferentiableAt ℝ g 0 := hL.symbolLine_differentiableAt_zero hκ hρ hs 0
    (jetQuadraticLabels 0) (fun _ => jetMomentumBasis 0)
  have hp' : ∀ᶠ N : ℕ in atTop, ∀ (_i : Fin 2) a,
      |jetMomentumCoordinate (u N • jetMomentumBasis 0) a| ≤ s :=
    hp.mono (fun _ hn _ a => hn a)
  have he := criticalSlope_eq_of_sharedQuotientWinding Γ κ ρ s hκ.le hρ hs
    (jetQuadraticLabels 0) (fun N _ => u N • jetMomentumBasis 0) u hu hb hc hspace hp'
    X U V correction hf hg hread hU hV
  change (deriv f 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re =
    (deriv g 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re
  rw [he]

end TiltedIsing.Impl.RG

