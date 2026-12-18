-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.Reference.GMT17PrintedGerms
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Transport of the singleton quartic fibre on the cell plateau -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped Topology Asymptotics

/-- The diagonal conserving test of the trivial printed tree, with both
physical starts, compared with the constant quartic put into the cell chart. -/
noncomputable def preparedParentQuarticCarryDefect (K : PlaneKernel) (t : ℝ) : ℂ :=
  let q : Fin 4 → Momentum := fun _ => (t, t)
  chartNativeOnsiteQuarticPacketSymbol K 0 q + chartNativeOnsiteQuarticPacketSymbol K e₁ q -
    (jetLocalQuartic chartCellFermi (planeNormalizedQuartic K / 2)).symbol 3 id q

private theorem diagonal_conserves (t : ℝ) :
    ∑ α : Fin 4, chartSignedPhysicalMomentum (fun _ => (t, t)) α = 0 := by
  apply Prod.ext <;>
    norm_num [Fin.sum_univ_four, chartSignedPhysicalMomentum, chartCellMomentum,
      jetLabelSign, Prod.smul_def]

/-- The first nonconstant coefficient of the carry transport is the
sublattice phase of the two physical starts at the same prescribed quartic. -/
theorem preparedParentQuarticCarryDefect_eq (K : PlaneKernel) (t : ℝ) :
    preparedParentQuarticCarryDefect K t =
      (planeNormalizedQuartic K / 2) * (Complex.exp ((2 : ℂ) * t * Complex.I) - 1) := by
  unfold preparedParentQuarticCarryDefect
  rw [chartNativeOnsiteQuartic_sub_chart K _ (diagonal_conserves t)]
  congr 3
  simp only [chartCellMomentum]
  push_cast
  ring

theorem preparedParentQuarticCarryDefect_hasDerivAt (K : PlaneKernel) :
    HasDerivAt (preparedParentQuarticCarryDefect K)
      (Complex.I * planeNormalizedQuartic K) 0 := by
  let a := (2 : ℂ) * Complex.I
  have hd := ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul a).cexp.sub_const 1).const_mul
    (planeNormalizedQuartic K / 2)
  have he (t : ℝ) : preparedParentQuarticCarryDefect K t =
      planeNormalizedQuartic K / 2 * (Complex.exp (a * (t : ℂ)) - 1) := by
    rw [preparedParentQuarticCarryDefect_eq]
    congr 3
    dsimp [a]
    ring
  have hc : planeNormalizedQuartic K / 2 * a = Complex.I * planeNormalizedQuartic K := by
    dsimp [a]
    ring
  rw [funext he, ← hc]
  simpa only [id_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.ofReal_one, one_mul, mul_one] using hd

/-- The singleton carry differs on arbitrarily small conserving
momenta inside both the native support and the cell sampling plateau.
The external quartic is the same coordinate on both sides. -/
theorem preparedParentQuarticCarry_ne_on_commonSlow (D : InfraredShellData) (j : ℕ)
    (K : PlaneKernel) (hK : planeNormalizedQuartic K ≠ 0) :
    ∀ d > 0, ∃ t : ℝ, |t| < d ∧
      (t, 0) ∈ allowedModes (j + 1) ∧ (-t, 0) ∈ allowedModes (j + 1) ∧
      ‖((t, t) : Momentum)‖ < chartCellSamplingRadius D (j + 1) ∧
      preparedParentQuarticCarryDefect K t ≠ 0 := by
  have hh : HasDerivAt (preparedParentQuarticCarryDefect K)
      (Complex.I * planeNormalizedQuartic K) 0 := preparedParentQuarticCarryDefect_hasDerivAt K
  have hn : Complex.I * planeNormalizedQuartic K ≠ 0 := mul_ne_zero Complex.I_ne_zero hK
  intro d hd
  by_contra! hc
  have hnpos := chartCellSamplingRadius_pos D (j + 1)
  have hplus : ∀ᶠ t : ℝ in 𝓝 0, (t, 0) ∈ allowedModes (j + 1) :=
    (show ContinuousAt (fun t : ℝ => ((t, 0) : Momentum)) 0 by fun_prop).preimage_mem_nhds
      ((isOpen_allowedModes _).mem_nhds (zero_mem_allowedModes _))
  have hminus : ∀ᶠ t : ℝ in 𝓝 0, (-t, 0) ∈ allowedModes (j + 1) :=
    (show ContinuousAt (fun t : ℝ => ((-t, 0) : Momentum)) 0 by fun_prop).preimage_mem_nhds
      ((isOpen_allowedModes _).mem_nhds (by rw [neg_zero]; exact zero_mem_allowedModes (j + 1)))
  have hcell : ∀ᶠ t : ℝ in 𝓝 0, ‖((t, t) : Momentum)‖ < chartCellSamplingRadius D (j + 1) :=
    (show ContinuousAt (fun t : ℝ => ‖((t, t) : Momentum)‖) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hnpos)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < d :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hd)
  have hz : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 0] preparedParentQuarticCarryDefect K := by
    filter_upwards [hsmall, hplus, hminus, hcell] with t ht hp hm hr
    exact (hc t ht hp hm hr).symm
  exact hn (hh.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hz.symm))

/-- The sublattice phase has a first-order cost on the diagonal
and cannot use a quadratic momentum gain at a nonzero quartic. -/
theorem preparedParentQuarticCarry_not_isBigO_sq (K : PlaneKernel)
    (hK : planeNormalizedQuartic K ≠ 0) :
    ¬ preparedParentQuarticCarryDefect K =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
  intro hb
  have hz : preparedParentQuarticCarryDefect K 0 = 0 := by
    simp [preparedParentQuarticCarryDefect_eq]
  have ho := hb.trans_isLittleO (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide))
  have hd : HasDerivAt (preparedParentQuarticCarryDefect K) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [zero_add, hz, smul_zero, sub_zero] using ho
  exact (mul_ne_zero Complex.I_ne_zero hK) ((preparedParentQuarticCarryDefect_hasDerivAt K).unique hd)

/-- The canonical chart has a singleton address for the prescribed
quartic at every positive shell. The address is the no-contraction
output of the newly inserted local kernel. -/
theorem preparedParentCanonicalCarry_address (D : KernelChart) (V : JetKernel D.p)
    (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ) :
    let out := D.rootOut V h (j + 1)
    ∃ i : out.Ix, out.term i = jetLocalQuartic D.p (h (j + 1)).1.2.2 := by
  simp only [KernelChart.rootOut, KernelChart.rootInput, Nat.succ_ne_zero, ite_false]
  exact ⟨.inl (.inl ()), rfl⟩

/-- At the first positive shell and every later one, the literal
canonical carry and the two transported printed starts differ on the
common slow support whenever the shared quartic is nonzero. -/
theorem preparedParentCanonicalCarry_ne_on_commonSlow (D : InfraredShellData) (j : ℕ)
    (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ)
    (K : PlaneKernel) (hK : planeNormalizedQuartic K ≠ 0)
    (hw : (h (j + 1)).1.2.2 = planeNormalizedQuartic K / 2) :
    let out := (chartTwoStartUnitCandidate D).rootOut V h (j + 1)
    ∃ i : out.Ix, ∀ d > 0, ∃ t : ℝ, |t| < d ∧
      (t, 0) ∈ allowedModes (j + 2) ∧ (-t, 0) ∈ allowedModes (j + 2) ∧
      ‖((t, t) : Momentum)‖ < chartCellSamplingRadius D (j + 2) ∧
      let q : Fin 4 → Momentum := fun _ => (t, t)
      chartNativeOnsiteQuarticPacketSymbol K 0 q + chartNativeOnsiteQuarticPacketSymbol K e₁ q ≠
        (out.term i).symbol 3 id q := by
  intro out
  obtain ⟨i, hi⟩ := preparedParentCanonicalCarry_address (chartTwoStartUnitCandidate D) V h j
  refine ⟨i, fun d hd => ?_⟩
  obtain ⟨t, ht, hp, hm, hcell, hne⟩ :=
    preparedParentQuarticCarry_ne_on_commonSlow D (j + 1) K hK d hd
  refine ⟨t, ht, hp, hm, hcell, ?_⟩
  change _ ≠ (out.term i).symbol 3 id (fun _ => (t, t))
  rw [show out.term i = jetLocalQuartic chartCellFermi (h (j + 1)).1.2.2 from hi, hw]
  exact sub_ne_zero.mp hne

/-- The first-order carry discrepancy survives a smooth conserving
packet test. Both white external slots contribute their physical offset
phase. The test can be supported in any prescribed neighborhood of zero. -/
theorem preparedParentQuarticCarry_exists_conservingProbe (j : ℕ)
    (K : PlaneKernel) (hK : planeNormalizedQuartic K ≠ 0) (r : ℝ) (hr : 0 < r) :
    let F := fun p : FreeMomenta 3 =>
      (planeNormalizedQuartic K / 2) *
        (Complex.exp (((-(p 0).1 - (p 2).1 : ℝ) : ℂ) * Complex.I) - 1)
    ∃ q : Probe j 4, q.color = id ∧
      (∀ i, tsupport (q.packet i).density ⊆ Metric.ball 0 r) ∧
      conservingPairing q F ≠ 0 := by
  intro F
  by_contra! hz
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hG : HasConservingGerm (fun _ : Probe j 4 => (0 : ℂ)) id F :=
    ⟨r, hr, hF.continuousOn, fun q hq hs => (hz q hq hs).symm⟩
  have hZ : HasConservingGerm (fun _ : Probe j 4 => (0 : ℂ)) id
      (fun _ : FreeMomenta 3 => 0) :=
    ⟨r, hr, continuousOn_const, fun _ _ _ => by simp [conservingPairing]⟩
  let x (t : ℝ) : FreeMomenta 3 := fun i => (if i = 1 then t else -t, 0)
  have hx : Continuous x := by
    apply continuous_pi
    intro i
    by_cases hi : i = 1 <;> simp only [x, hi, ite_true, ite_false] <;> fun_prop
  have hx₀ : x 0 = 0 := by
    funext i
    simp only [x, neg_zero, ite_self]
    rfl
  have ht : Filter.Tendsto x (𝓝 0) (𝓝 0) := by
    rw [← hx₀]
    exact hx.continuousAt
  have hAt (t : ℝ) : F (x t) = preparedParentQuarticCarryDefect K t := by
    rw [preparedParentQuarticCarryDefect_eq]
    simp only [F, x, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
    congr 3
    push_cast
    ring
  have hE : preparedParentQuarticCarryDefect K =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(hG.eventuallyEq hZ).comp_tendsto ht] with t he
    exact (hAt t).symm.trans he
  exact (mul_ne_zero Complex.I_ne_zero hK)
    ((preparedParentQuarticCarryDefect_hasDerivAt K).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hE))

/-- Convert a conserving physical momentum to its cell momentum after
assigning the black and white signs in the four canonical slots. -/
noncomputable def preparedParentCarryCellMomenta (p : FreeMomenta 3) (α : Fin 4) : Momentum :=
  let v := jetLabelSign α • conservingMomenta p α
  (v.1 + v.2, v.1 - v.2)

private theorem carryCellMomenta_physical (p : FreeMomenta 3) (α : Fin 4) :
    chartSignedPhysicalMomentum (preparedParentCarryCellMomenta p) α = conservingMomenta p α := by
  apply Prod.ext <;> fin_cases α <;>
    norm_num [chartSignedPhysicalMomentum, preparedParentCarryCellMomenta, chartCellMomentum,
      jetLabelSign, Prod.smul_def, smul_eq_mul] <;> ring

private theorem carryCellMomenta_white (p : FreeMomenta 3) :
    (chartCellMomentum (preparedParentCarryCellMomenta p 1)).1 = -(p 0).1 ∧
    (chartCellMomentum (preparedParentCarryCellMomenta p 3)).1 = -(p 2).1 := by
  have h₁ := congrArg Prod.fst (carryCellMomenta_physical p 1)
  have h₃ := congrArg Prod.fst (carryCellMomenta_physical p 3)
  change (-1 : ℝ) * (chartCellMomentum (preparedParentCarryCellMomenta p 1)).1 = (p 0).1 at h₁
  change (-1 : ℝ) * (chartCellMomentum (preparedParentCarryCellMomenta p 3)).1 = (p 2).1 at h₃
  exact ⟨by linarith only [h₁], by linarith only [h₃]⟩

/-- The smooth packet detects the discrepancy of the two actual
carry coefficients, in the conserving cell convention. -/
theorem preparedParentCanonicalCarry_exists_conservingProbe (D : InfraredShellData) (j : ℕ)
    (V : JetKernel chartCellFermi) (h : ℕ → JetFlowLocalVector × ℂ)
    (K : PlaneKernel) (hK : planeNormalizedQuartic K ≠ 0)
    (hw : (h (j + 1)).1.2.2 = planeNormalizedQuartic K / 2) :
    let out := (chartTwoStartUnitCandidate D).rootOut V h (j + 1)
    ∃ i : out.Ix, ∀ r > 0, ∃ q : Probe (j + 2) 4, q.color = id ∧
      (∀ α, tsupport (q.packet α).density ⊆ Metric.ball 0 r) ∧
      conservingPairing q (fun p =>
        let k := preparedParentCarryCellMomenta p
        chartNativeOnsiteQuarticPacketSymbol K 0 k + chartNativeOnsiteQuarticPacketSymbol K e₁ k -
          (out.term i).symbol 3 id k) ≠ 0 := by
  intro out
  obtain ⟨i, hi⟩ := preparedParentCanonicalCarry_address (chartTwoStartUnitCandidate D) V h j
  refine ⟨i, fun r hr => ?_⟩
  obtain ⟨q, hc, hs, hne⟩ := preparedParentQuarticCarry_exists_conservingProbe (j + 2) K hK r hr
  refine ⟨q, hc, hs, ?_⟩
  have he (p : FreeMomenta 3) :
      let k := preparedParentCarryCellMomenta p
      chartNativeOnsiteQuarticPacketSymbol K 0 k + chartNativeOnsiteQuarticPacketSymbol K e₁ k -
        (out.term i).symbol 3 id k =
        (planeNormalizedQuartic K / 2) *
          (Complex.exp (((-(p 0).1 - (p 2).1 : ℝ) : ℂ) * Complex.I) - 1) := by
    intro k
    have hsum : ∑ α : Fin 4, chartSignedPhysicalMomentum k α = 0 := by
      simp_rw [k, carryCellMomenta_physical]
      rw [Fin.sum_univ_succ]
      simp [conservingMomenta]
    have hterm : (out.term i).symbol 3 id k =
        (jetLocalQuartic chartCellFermi (planeNormalizedQuartic K / 2)).symbol 3 id k := by
      calc
        _ = (jetLocalQuartic (chartTwoStartUnitCandidate D).p (h (j + 1)).1.2.2).symbol 3 id k :=
          congrArg (fun B : JetKernel (chartTwoStartUnitCandidate D).p => B.symbol 3 id k) hi
        _ = _ := by simp only [hw, jetLocalQuartic_symbol]
    rw [hterm, chartNativeOnsiteQuartic_sub_chart K k hsum]
    obtain ⟨h₁, h₃⟩ := carryCellMomenta_white p
    rw [show k = preparedParentCarryCellMomenta p from rfl, h₁, h₃]
    simp only [sub_eq_add_neg]
  exact (funext he) ▸ hne

end TiltedIsing.Impl.Reference.GMT17Printed
