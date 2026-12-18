-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingSum
public import TiltedIsing.Impl.RG.DensityTransferFirstRow
public import TiltedIsing.Impl.Reference.NativeComplexDisc
import Mathlib.Tactic

/-! # The untrimmed second moving insertion from its signed births -/

public section

open Filter MeasureTheory Metric
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The untrimmed moving insertion keeps its centered UV row, the
earlier centered local births and the current local atom. The local
amplitudes are read at zero transfer on that same insertion. -/
theorem nativeMovingMarkedReceivingRep_of_signedBirths
    (window : Window) (g : ℂ) (w : ℤˣ) (κ ρ : ℝ) (j : ℕ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (Y : ℕ → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (B₀ BU Q : ℝ≥0∞) (B : Fin j → ℝ≥0∞) :
    let D := window.D
    let L := window.L
    let E := (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L)
    let T (t : ℕ) : E →ₗ[ℂ] E := LinearMap.pi fun n =>
      (nativeReceivingTransfer D g L t).comp (LinearMap.proj n)
    let read (t : ℕ) : E →ₗ[ℂ] ℂ := (nativeOutgoingProbe D g w L t).comp (LinearMap.proj 0)
    let unit (t : ℕ) : E := nativeSourceUnitAtTransfer D g w L t
    let R := trimSourceTransfer T read unit
    let q t := read t (Y t)
    (∀ t, Y (t+1) = T t (Y t)) →
    (∀ t ≤ j, ‖q t‖ₑ ≤ Q) →
    NativeMovingMarkedReceivingRep window κ ρ j
      (sourceRemainderEvolution R 0 j (Y 0 - q 0 • unit 0)) B₀ →
    (∀ t : Fin j, NativeMovingMarkedReceivingRep window κ ρ j
      (sourceRemainderEvolution R (t.val+1) j (R t (unit t))) (B t)) →
    NativeMovingMarkedReceivingRep window κ ρ j (unit j) BU →
    NativeMovingMarkedReceivingRep window κ ρ j (Y j) (B₀ + Q * ((∑ t, B t) + BU)) := by
  classical
  intro D L E T read unit R q hY hq hInitial hBirth hUnit
  let Z : Fin j ⊕ Bool → E := Sum.elim
    (fun t => q t • sourceRemainderEvolution R (t.val+1) j (R t (unit t)))
    (fun last => if last then q j • unit j else sourceRemainderEvolution R 0 j (Y 0 - q 0 • unit 0))
  let cost : Fin j ⊕ Bool → ℝ≥0∞ := Sum.elim (fun t => ‖q t‖ₑ * B t)
    (fun last => if last then ‖q j‖ₑ * BU else B₀)
  have hZ (i : Fin j ⊕ Bool) : NativeMovingMarkedReceivingRep window κ ρ j (Z i) (cost i) := by
    rcases i with t | last
    · exact nativeMovingMarkedReceivingRep_smul window κ ρ j hκ hρ _ _ (q t) (hBirth t)
    · cases last
      · exact hInitial
      · exact nativeMovingMarkedReceivingRep_smul window κ ρ j hκ hρ _ _ (q j) hUnit
  have hSum := nativeMovingMarkedReceivingRep_sum window κ ρ j Z cost hZ
  have hMass : (∑ i, cost i) ≤ B₀ + Q * ((∑ t, B t) + BU) := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, mul_add]
    change (∑ t : Fin j, ‖q t‖ₑ * B t) + (‖q j‖ₑ * BU + B₀) ≤ _
    rw [Finset.mul_sum]
    calc
      _ ≤ (∑ t : Fin j, Q * B t) + (Q * BU + B₀) := add_le_add
        (Finset.sum_le_sum fun t _ => mul_le_mul' (hq t t.isLt.le) le_rfl)
        (add_le_add_left (mul_le_mul' (hq j le_rfl) le_rfl) _)
      _ = _ := by ac_rfl
  have hValue : (fun n => ∑ i, Z i n) = Y j := by
    have hSigned : Y j = (sourceRemainderEvolution R 0 j (Y 0 - q 0 • unit 0) +
        ∑ t ∈ Finset.range j, q t • sourceRemainderEvolution R (t+1) j (R t (unit t))) +
        q j • unit j := source_eq_signed_birth_rows T read unit Y hY j
    rw [← Fin.sum_univ_eq_sum_range
      (fun t : ℕ => q t • sourceRemainderEvolution R (t+1) j (R t (unit t))) j] at hSigned
    funext n
    have hEval := congrArg (LinearMap.proj n : E →ₗ[ℂ] _) hSigned
    simp only [map_add, map_sum, LinearMap.proj_apply] at hEval
    rw [hEval]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, Z, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ite_false, ite_true]
    ac_rfl
  rw [hValue] at hSum
  obtain ⟨I, labels, U, hDirs, hAtom, hFin, hBound, hRead⟩ := hSum
  exact ⟨I, labels, U, hDirs, hAtom, hFin, hBound.trans hMass, hRead⟩

/-- On the contracting multiplier branch, the finite-period local
birth amplitudes have one uniform bound on every finite prefix. The
period floor may depend on the tested prefix. -/
theorem nativeFiniteDensity_eventually_le_of_contractingMultiplier
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {r : ℝ} {rho : ι → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc D r rho)
    (hVol : ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ t,
      Tendsto (fun L => nativeFiniteDensity (D i) g w L t) atTop
        (𝓝 (packet7C3ComplexDensity (D i) g t w))) :
    ∃ B : ℝ, 0 < B ∧ ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ ≤ 1 →
      ∀ j : ℕ, ∀ᶠ L : ℝ in atTop, ∀ t ≤ j, ‖nativeFiniteDensity (D i) g w L t‖ ≤ B := by
  obtain ⟨hr, ⟨C, hC, hAmp⟩, -, -⟩ := hR1
  refine ⟨(1+C*r)^2+1, by positivity, ?_⟩
  intro i w g hg hρ j
  obtain ⟨_, _, _, b, _, hb, e, hRows⟩ := (hAmp (i,w)).2.2.2 g hg
  have hg' : ‖g‖ ≤ r := (mem_ball_zero_iff.mp hg).le
  have hR : C * ‖g‖ ≤ C * r := mul_le_mul_of_nonneg_left hg' hC.le
  have hB₁ : ‖b‖ ≤ 1+C*r := by
    calc
      ‖b‖ = ‖1 + (b - 1)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hLimit (t : ℕ) : ‖packet7C3ComplexDensity (D i) g t w‖ ≤ (1+C*r)^2 := by
    obtain ⟨hq, he⟩ := hRows t
    change packet7C3ComplexDensity (D i) g t w = b * rho i w g ^ t * (1+e t) at hq
    have he' := he.trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le)).trans hR)
    have hLast : ‖1 + e t‖ ≤ 1+C*r :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [hq, norm_mul, norm_mul, norm_pow, pow_two]
    have hFirst : ‖b‖ * ‖rho i w g‖ ^ t ≤ ‖b‖ :=
      mul_le_of_le_one_right (norm_nonneg b) (pow_le_one₀ (norm_nonneg _) hρ)
    exact mul_le_mul (hFirst.trans hB₁) hLast (norm_nonneg _) (by positivity)
  have hEvent (t : ℕ) : ∀ᶠ L : ℝ in atTop, ‖nativeFiniteDensity (D i) g w L t‖ < (1+C*r)^2+1 :=
    (hVol i w g hg t).norm.eventually (gt_mem_nhds ((hLimit t).trans_lt (by linarith)))
  have hPrefix := (Filter.eventually_all_finset (Finset.range (j+1))).2 (fun t _ => hEvent t)
  exact hPrefix.mono fun _ h t ht => (h t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).le

/-- Sorting the earlier local births by lag keeps their total mass
uniform in the receiving depth. -/
theorem nativeMovingBirthMass_sum_le_geometric
    (j : ℕ) (C a : ℝ≥0∞) (B : Fin j → ℝ≥0∞)
    (h : ∀ t, B t ≤ C * a ^ (j - (t.val+1))) :
    (∑ t, B t) ≤ C * (1 - a)⁻¹ := by
  calc
    _ ≤ ∑ t : Fin j, C * a ^ (j - (t.val+1)) := Finset.sum_le_sum fun t _ => h t
    _ = C * ∑ n ∈ Finset.range j, a ^ n := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n : ℕ => a ^ (j-(n+1))) j,
        ← Finset.sum_range_reflect]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_range.mp hn
      congr 1
      omega
    _ ≤ _ := by
      rw [← ENNReal.tsum_geometric]
      exact mul_le_mul' le_rfl (ENNReal.sum_le_tsum _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
