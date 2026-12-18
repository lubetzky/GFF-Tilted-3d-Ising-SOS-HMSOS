-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Passage from signed shell row limits to the comparison mass -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem tendsto_massSum_zero_of_envelope
    {ι α : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (w : ι → α → ℝ≥0∞) (M : α → ℝ≥0∞) (hM : (∑' a, M a) < ⊤)
    (hBound : ∀ᶠ i in l, ∀ a, w i a ≤ M a)
    (hRow : ∀ a, Tendsto (fun i => w i a) l (𝓝 0)) :
    Tendsto (fun i => ∑' a, w i a) l (𝓝 0) := by
  letI : MeasurableSpace α := ⊤
  haveI : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hInt : (∫⁻ a, M a ∂(Measure.count : Measure α)) ≠ ⊤ := by
    rw [lintegral_count]
    exact hM.ne
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
    (f := fun _ => 0) M (Eventually.of_forall fun _ => Measurable.of_discrete)
    (hBound.mono fun i hi => ae_of_all _ hi) hInt (ae_of_all _ hRow)
  simpa only [lintegral_count, tsum_zero] using h

/-- The ordinary and marked shell masses tend to zero if each signed
row difference does and the carry and Wick blocks admit summable
period-independent envelopes. The finite contacts are taken separately. -/
theorem nativePositionShellLabel_tsum_tendsto_of_rowLimits_and_envelopes
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (m : Fin 2)
    [Fintype (C m)] (w : ι → NativePositionShellLabel labels (C := C) m → ℝ≥0∞)
    (M : I m → ℝ≥0∞) (N : ∀ r, NativePositionShellTuple I m r → ℝ≥0∞)
    (hM : (∑' a, M a) < ⊤) (hN : (∑' r, ∑' p, N r p) < ⊤)
    (hCarry : ∀ᶠ i in l, ∀ a, (∑' b, w i (.carry a b)) ≤ M a)
    (hWick : ∀ᶠ i in l, ∀ r (p : NativePositionShellTuple I m r),
      (∑' b : NativePositionWickBranch labels m p,
        w i (.wick r p b.1.val b.1.property b.2)) ≤ N r p)
    (hRow : ∀ a, Tendsto (fun i => w i a) l (𝓝 0)) :
    Tendsto (fun i => ∑' a, w i a) l (𝓝 0) := by
  classical
  have hC := tendsto_massSum_zero_of_envelope
    (fun i a => ∑' b, w i (.carry a b)) M hM hCarry (fun a => by
      simp_rw [tsum_fintype]
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun b _ => hRow (.carry a b)))
  let Tuple := Σ r, NativePositionShellTuple I m r
  let B (i : ι) (a : Tuple) := ∑' b : NativePositionWickBranch labels m a.2,
    w i (.wick a.1 a.2 b.1.val b.1.property b.2)
  have hN' : (∑' a : Tuple, N a.1 a.2) < ⊤ := by rwa [ENNReal.tsum_sigma']
  have hD := tendsto_massSum_zero_of_envelope B (fun a => N a.1 a.2) hN'
    (hWick.mono fun i hi a => hi a.1 a.2) (fun a => by
      dsimp only [B]
      simp_rw [tsum_fintype]
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
        (fun (b : NativePositionWickBranch labels m a.2) _ =>
          hRow (.wick a.1 a.2 b.1.val b.1.property b.2)))
  have hA : Tendsto (fun i => ∑' a : C m, w i (.contact a)) l (𝓝 0) := by
    simp_rw [tsum_fintype]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun b _ => hRow (.contact b))
  have hD' : Tendsto (fun i => ∑' r, ∑' p : NativePositionShellTuple I m r,
      ∑' b : NativePositionWickBranch labels m p, w i (.wick r p b.1.val b.1.property b.2))
      l (𝓝 0) := by
    convert hD using 1
    funext i
    exact (ENNReal.tsum_sigma' (f := fun a : Tuple => B i a)).symm
  simp only [nativePositionShellLabel_tsum]
  simpa only [zero_add] using hC.add (hD'.add hA)

/-- One proper unary weight and the product weights of all positive orders
give a summable envelope on the actual tuple labels. -/
theorem nativePositionWickEnvelope_tsum_lt_top
    {I : Fin 2 → Type*} (m : Fin 2) (e : ∀ n, I n → ℝ≥0∞) (θ C₀ C₁ : ℝ≥0∞)
    (hθ : θ < ⊤) (hC₀ : C₀ < ⊤) (hC₁ : C₁ < ⊤)
    (he₀ : (∑' a, e 0 a) < ⊤) (he : (∑' a, e m a) < ⊤)
    (hsmall : θ * (∑' a, e 0 a) ≤ 1/2) :
    let N (r : ℕ) (p : NativePositionShellTuple I m r) :=
      (if r = 0 then C₀ else C₁ * θ^r) * ∏ k, e (nativePositionTupleSector m k) (p k)
    (∑' r, ∑' p, N r p) < ⊤ := by
  intro N
  have hRoot (r : ℕ) (h : I m) (p : Fin r → I 0) :
      N r (nativePositionRootedTuple h p) =
        (if r = 0 then C₀ else C₁ * θ^r) * (e m h * ∏ k, e 0 (p k)) := by
    unfold N
    rw [Fin.prod_univ_succ]
    rfl
  have hSum (r : ℕ) : (∑' p, N r p) = ∑' h, ∑' p : Fin r → I 0,
      (if r = 0 then C₀ else C₁ * θ^r) * (e m h * ∏ k, e 0 (p k)) := by
    rw [← (nativePositionRootedTupleEquiv (I := I) m r).tsum_eq (N r), ENNReal.tsum_prod']
    exact tsum_congr fun h => tsum_congr fun p => hRoot r h p
  have hZero : (∑' p, N 0 p) < ⊤ := by
    rw [hSum]
    have hEq (h : I m) : (∑' p : Fin 0 → I 0,
        (if 0 = 0 then C₀ else C₁ * θ^0) * (e m h * ∏ k, e 0 (p k))) = C₀ * e m h := by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → I 0)
        (fun p hp => (hp (funext fun k => k.elim0)).elim)]
      simp only [ite_true, Fin.prod_univ_zero, mul_one]
    have hAll : (∑' h, ∑' p : Fin 0 → I 0,
        (if (0 : ℕ) = 0 then C₀ else C₁ * θ^0) * (e m h * ∏ k, e 0 (p k))) =
        C₀ * ∑' h, e m h := (tsum_congr hEq).trans ENNReal.tsum_mul_left
    rw [hAll]
    exact ENNReal.mul_lt_top hC₀ he
  let M (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :=
    4 * (C₁ * e m h) * θ^(n+1) * ∏ k, e 0 (p k)
  have hConn := (nativeSquareRootedConnected_mass_le_of_tupleRows
    (e 0) (fun _ => 0) (e m) (fun _ => 0) θ C₁ hsmall M (fun _ _ _ => 0)
    (fun _ _ _ => le_rfl) (fun _ _ _ => zero_le)).1
  have hTail : (∑' n : ℕ, ∑' p, N (n+1) p) < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun n => ?_).trans_lt (hConn.trans_lt ?_)
    · rw [hSum]
      refine ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun p => ?_
      simp only [Nat.succ_ne_zero, if_false]
      have hx : C₁ * θ^(n+1) * (e m h * ∏ k, e 0 (p k)) =
          C₁ * e m h * θ^(n+1) * ∏ k, e 0 (p k) := by ac_rfl
      rw [hx]
      calc
        _ ≤ 4 * (C₁ * e m h * θ^(n+1) * ∏ k, e 0 (p k)) :=
          le_mul_of_one_le_left' (by norm_num)
        _ = M n h p := by simp only [M, mul_assoc]
    · exact ENNReal.mul_lt_top hC₁
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by finiteness) hθ) he) he₀)
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact ENNReal.add_lt_top.mpr ⟨hZero, hTail⟩

end TiltedIsing.Impl.Reference.Packet7R1
