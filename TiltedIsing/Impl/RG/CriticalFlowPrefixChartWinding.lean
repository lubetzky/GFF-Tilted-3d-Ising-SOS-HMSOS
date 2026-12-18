-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPrefixQuotientReadout
public import TiltedIsing.Impl.RG.CriticalFlowFiniteVolumeWindingTransfer
public import TiltedIsing.Impl.RG.CriticalFlowShiftedGridProbes
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWindingHistory
import Mathlib.Tactic

/-! # Prefix winding in the weighted chart and its class readout -/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The retained chart error propagates with the one-shell response
constant eight. At every scale the two calls to the finite shell
subtract the same bulk Taylor polynomial. -/
theorem criticalPrefixChartWinding_le_of_shells
    (Γ : AddSubgroup (ℤ × ℤ)) (a c c' : ℝ) (ha : 0 < a)
    (hc' : 0 < c') (hcc' : c' < c) :
    ∃ K : ℝ, ∀ (N : ℝ) (D : InfraredShellData)
      (actual bulk : ℕ → FiniteVolumeJetChart Γ)
      (shell : ℕ → FiniteVolumeJetChart Γ → FiniteVolumeJetChart Γ) (B : ℝ) (j : ℕ),
      0 ≤ B → a ≤ N * infraredScale D j →
      ‖actual 0 - bulk 0‖ ≤ B * Real.exp (-c * Real.sqrt (N * infraredScale D 0)) →
      (∀ k < j, actual (k + 1) = shell k (actual k)) →
      (∀ k < j, ‖shell k (actual k) - shell k (bulk k)‖ ≤ 8 * ‖actual k - bulk k‖) →
      (∀ k < j, ‖shell k (bulk k) - bulk (k + 1)‖ ≤
        B * Real.exp (-c * Real.sqrt (N * infraredScale D (k + 1)))) →
      ‖actual j - bulk j‖ ≤ B * K * Real.exp (-c' * Real.sqrt (N * infraredScale D j)) := by
  obtain ⟨K, hK⟩ := finiteVolumeWinding_prefix_le_of_step a 3 c c' ha hc' hcc'
  refine ⟨K, ?_⟩
  intro N D actual bulk shell B j hB hj hzero hstep hresponse hdefect
  let x k := N * infraredScale D k
  let e k := ‖actual k - bulk k‖
  have h8 : Real.exp (3 * Real.log 2) = 8 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_num
  have hx (k : ℕ) : x (k + 1) * Real.exp (Real.log 2) = x k := by
    dsimp only [x]
    rw [infraredScale_succ, Real.exp_log (by norm_num)]
    ring
  apply hK x e B hB j (norm_nonneg _) (fun k _ => hx k) hzero _ hj
  intro k hk
  change ‖actual (k + 1) - bulk (k + 1)‖ ≤ _
  rw [hstep k hk, h8]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (shell k (bulk k)) _).trans
    (add_le_add (hresponse k hk) (hdefect k hk))

/-- The finite chart stays inside the ball on which the one-shell
response holds, provided the winding envelope fits in the bulk chart's
margin. This closes the norm bootstrap through the stopping prefix. -/
theorem criticalPrefixChartWinding_le_of_shells_on_ball
    (Γ : AddSubgroup (ℤ × ℤ)) (a c c' : ℝ) (ha : 0 < a)
    (hc' : 0 < c') (hcc' : c' < c) :
    ∃ K : ℝ, ∀ (N : ℝ) (D : InfraredShellData)
      (actual bulk : ℕ → FiniteVolumeJetChart Γ)
      (shell : ℕ → FiniteVolumeJetChart Γ → FiniteVolumeJetChart Γ)
      (B : ℝ) (R : ℕ → ℝ) (j : ℕ),
      0 ≤ B → (∀ k ≤ j, a ≤ N * infraredScale D k) →
      ‖actual 0 - bulk 0‖ ≤ B * Real.exp (-c * Real.sqrt (N * infraredScale D 0)) →
      (∀ k < j, actual (k + 1) = shell k (actual k)) →
      (∀ k < j, ∀ U W, ‖U‖ ≤ R k → ‖W‖ ≤ R k →
        ‖shell k U - shell k W‖ ≤ 8 * ‖U - W‖) →
      (∀ k < j, ‖shell k (bulk k) - bulk (k + 1)‖ ≤
        B * Real.exp (-c * Real.sqrt (N * infraredScale D (k + 1)))) →
      (∀ k ≤ j, ‖bulk k‖ ≤ R k ∧
        ‖bulk k‖ + B * K * Real.exp (-c' * Real.sqrt (N * infraredScale D k)) ≤ R k) →
      ∀ k ≤ j, ‖actual k‖ ≤ R k ∧
        ‖actual k - bulk k‖ ≤ B * K * Real.exp (-c' * Real.sqrt (N * infraredScale D k)) := by
  obtain ⟨K, hK⟩ := criticalPrefixChartWinding_le_of_shells Γ a c c' ha hc' hcc'
  refine ⟨K, ?_⟩
  intro N D actual bulk shell B R j hB hstop hinit hstep hresponse hdefect hbulk k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have he := hK N D actual bulk shell B k hB (hstop k hk) hinit
      (fun l hl => hstep l (hl.trans_le hk))
      (fun l hl => hresponse l (hl.trans_le hk) _ _
        (ih l hl (hl.le.trans hk)).1 (hbulk l (hl.le.trans hk)).1)
      (fun l hl => hdefect l (hl.trans_le hk))
    refine ⟨?_, he⟩
    have hn := norm_sub_le_norm_sub_add_norm_sub (actual k) (bulk k) 0
    rw [sub_zero, sub_zero, add_comm] at hn
    exact hn.trans ((add_le_add le_rfl he).trans (hbulk k hk).2)

/-- At shifted-grid probe momenta the winding bound on a periodized
bulk representative controls the readout of the actual finite class.
The readout identification is the finite exterior-algebra step. -/
theorem criticalFiniteClassProbe_winding_le_of_chart
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D (j + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (q : ℝ × ℝ) (hq : ∀ a, |jetMomentumCoordinate q a| ≤ s)
    (X Y correction : FiniteVolumeJetChart Γ) (obs : ℂ) (R : ℝ)
    (hX : finiteVolumeJetChartSymbolCLM Γ κ ρ s 0 (jetQuadraticLabels 0) (fun _ => q) X = obs)
    (hY : finiteVolumeJetChartSymbolCLM Γ κ ρ s 0 (jetQuadraticLabels 0) (fun _ => q) Y =
      criticalQuadraticClassSymbol D (j + 1) U 0 q)
    (hw : ‖(X - correction) - (Y - correction)‖ ≤ R) :
    ‖obs - criticalQuadraticClassSymbol D (j + 1) U 0 q‖ ≤
      (2 * s / ρ ^ 2) * R := by
  have h := finiteVolumeJetChart_quadraticProbe_sub_le Γ κ ρ s hκ hρ hs
    (jetQuadraticLabels 0) (fun _ => q) (fun _ => hq) X Y correction
  dsimp only at h
  rw [hX, hY] at h
  exact h.trans (mul_le_mul_of_nonneg_left hw (by positivity))

/-- Both adjacent coefficients are read from the same finite class.
If an assembled chart represents this class, and the bulk chart is
its comparison representative at the two momenta, the winding estimate
identifies the class's divided-difference limit with the bulk scalar. -/
theorem criticalFiniteClassScalar_eq_of_prefix_charts
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D (j + 1))
    {d : ℕ → ℕ}
    (P : ∀ N, Grassmann.GeneratorSpace (d N) →ₗ[ℂ] Grassmann.GeneratorSpace (d N))
    (X : ∀ N, FiniteVolumeModeClass (P N))
    (read : ∀ N, Bool → Grassmann.Algebra (d N) → ℂ)
    (Γ : ℕ → AddSubgroup (ℤ × ℤ)) [∀ N, Fintype Q[Γ N]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (T B correction : ∀ N, FiniteVolumeJetChart (Γ N))
    (x : ℕ → ℝ × ℝ) {F : (ℝ × ℝ) →L[ℝ] ℂ}
    (hF : HasStrictFDerivAt (criticalQuadraticClassSymbol D (j + 1) U 0) F 0)
    {c K : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ N : ℕ in atTop, ‖(T N - correction N) - (B N - correction N)‖ ≤
      K * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s))) :
    let u := fun N : ℕ => 2 * Real.pi / ((N : ℝ) + 1)
    let r := fun N => (criticalShiftedGridProbe (x N).1 (u N),
      criticalShiftedGridProbe (x N).2 (u N))
    let q := fun N => (criticalShiftedGridProbe (x N).1 (u N) + u N,
      criticalShiftedGridProbe (x N).2 (u N))
    let p := fun N (i : Bool) => if i then q N else r N
    let obs := fun N i => read N i (finiteVolumeModeClassPolynomial (P N) (X N))
    (∀ᶠ N in atTop, ∀ i,
      let probe := finiteVolumeJetChartSymbolCLM (Γ N) κ ρ s 0 (jetQuadraticLabels 0)
        (fun _ => p N i)
      probe (T N) = obs N i ∧ probe (B N) = criticalQuadraticClassSymbol D (j + 1) U 0 (p N i)) →
    criticalFiniteClassScalar D P X read u = criticalReferenceActionScalar D j U := by
  intro u r q p obs hread
  have hshift := criticalShiftedGridProbes_tendsto x
  have hwitness (i : Bool) : Tendsto (fun N => p N i) atTop (𝓝 0) := by
    cases i
    · exact hshift.1
    · exact hshift.2.1
  have hbound (i : Bool) : ∀ᶠ N : ℕ in atTop, ∀ a, |jetMomentumCoordinate (p N i) a| ≤ s := by
    have hnorm : ∀ᶠ N in atTop, ‖p N i‖ ≤ s :=
      ((hwitness i).norm.eventually_lt_const (by simpa using hs)).mono (fun _ h => h.le)
    filter_upwards [hnorm] with N hN
    intro a
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hN
    fin_cases a
    · exact hN.1
    · exact hN.2
  have hprobe (i : Bool) : ∀ᶠ N in atTop,
      ‖obs N i - criticalQuadraticClassSymbol D (j + 1) U 0 (p N i)‖ ≤
        ((2 * s / ρ ^ 2) * K) * Real.exp (-c * Real.sqrt (((N : ℝ) + 1) * s)) := by
    filter_upwards [hbound i, hw, hread] with N hd hW hR
    exact (criticalFiniteClassProbe_winding_le_of_chart D j U (Γ N) κ ρ s hκ hρ hs
      (p N i) hd (T N) (B N) (correction N) (obs N i) _ (hR i).1 (hR i).2 hW).trans_eq
      (by ring)
  have hspace : ∀ᶠ N : ℕ in atTop, (2 * Real.pi) / ((N : ℝ) + 1) ≤ |u N| :=
    Eventually.of_forall fun N => le_abs_self (u N)
  have h := criticalFiniteClassScalar_eq_of_winding D P X read q r u hshift.2.1 hshift.1
    (Eventually.of_forall hshift.2.2) hF (by positivity : 0 < 2 * Real.pi) hc hs hspace
    (hprobe true) (hprobe false)
  rw [criticalQuadraticClassSymbol_fderiv_basis D (j + 1) U 0 0 hF.hasFDerivAt] at h
  exact h

end TiltedIsing.Impl.RG
