-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardChainAux
public import TiltedIsing.Impl.RG.WardLatticeSide
public import TiltedIsing.Impl.Height.HeightHermitianExpansion
public import TiltedIsing.Impl.Height.HeightSpectralDensityFinal
import Mathlib.Tactic

/-!
# The chain to T4 (`lem:low-momentum-density-comparison`)

`packet8_edgeSpectralExpansion_of_inputs` derives the edge spectral expansion T4
(`EdgeSpectralExpansion`, the conclusion of the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]) at the native height dispersion from exactly the following hypotheses:

* `Packet8WardMultiplierInput`, `Packet8UVMultiplierInput` (`WardInputs.lean`),
 at the concrete run `D = T.native`, `g = R.coupling T.quarticLimit` and `U = packet8NativeBall r`;
* `Packet8PlaneShellMultiplier` (`WardPlaneSide.lean`) and `Packet8TwoDensityShell`
 (`WardChainAux.lean`);
* L1, L2, L3 for the native member (`NativeLatticeInputs.lean`);
* the density estimates `Md`, the reading of the native run, the weight bound `m`, the smallness
 `C d < m` and `|g| < 4πΔ` (`packet8_hW_of_ward`).

The shared-budget slot is NOT a hypothesis: the placeholder `Packet8SharedBudgetInput` does not match the source statement, and the two-density shell statement is stated as its consumer conclusion.

The proof assembles: the lattice side `packet8_latticeSide_tested` (B2, B3 from L1--L3), the plane
side `packet8_planeSide_tested`, the Ward expansion `packet8_hW_of_ward`,
the almost-everywhere decomposition `ae_decomposition_of_tested` (B4), and the assembly with the
Hermitian reduction `edgeSpectralExpansion_of_pointwiseDecomposition_twoTerm`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff ComplexConjugate

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

noncomputable section

local notation "Plane" => HeightTestPlane

theorem packet8Refl_zero : packet8Refl (0 : Plane) = 0 := by
  simp [packet8Refl]

theorem norm_packet8Refl_le (p : Plane) : ‖packet8Refl p‖ ≤ ‖p‖ := by
  unfold packet8Refl
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simpa using PiLp.norm_apply_le p 0
  · simpa using PiLp.norm_apply_le p 1

theorem mem_packet8NativeBall_of_mem_ball {r : ℝ} {p : Plane} (hp : p ∈ ball (0 : Plane) r) :
    packet8Refl p ∈ packet8NativeBall r := by
  simpa [packet8NativeBall, packet8ReflInv_packet8Refl] using hp

theorem integrable_test_mul_cont {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {h : Plane → ℂ} (hh : Continuous h) : Integrable fun p => (ψ p : ℂ) * h p := by
  have h1 : HasCompactSupport fun p => (ψ p : ℂ) := hc.comp_left Complex.ofReal_zero
  exact ((Complex.continuous_ofReal.comp hψ).mul hh).integrable_of_hasCompactSupport h1.mul_right

/-- **T4 from the inputs.** See the module docstring for the list of hypotheses. -/
theorem packet8_edgeSpectralExpansion_of_inputs
    {ν : StationaryErgodicLozengeLaw} {Fs : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ}
    (hF : EdgeSpectralDensity ν Fs)
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    {T : Packet8NativeTrajectoryAt hb hx w d} (Mem : Packet8NativeSelectedMemberAt ν T)
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C)
    (hread : Packet9ReferenceRunReadsNative T.native R (R.coupling T.quarticLimit))
    {m : ℝ} (hm0 : 0 < m) (hm : ∀ r, m ≤ coefficientRgLiquidEdgeWeight w r) (hCd : C * d < m)
    (hg : |R.coupling T.quarticLimit| < 4 * Real.pi * (packet7C3Parameters T.native).discriminant)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hW : Packet8WardMultiplierInput T.native (R.coupling T.quarticLimit) (packet8NativeBall r))
    (hUV : Packet8UVMultiplierInput T.native (R.coupling T.quarticLimit) (packet8NativeBall r))
    {Dpl : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (hP5 : Packet8PlaneShellMultiplier T.native (R.coupling T.quarticLimit) (packet8NativeBall r)
      (packet9ChiralityTransport T.native Md.c) Dpl)
    (hP4 : Packet8TwoDensityShell T r Dpl)
    (hL1 : T.ShellSeries) (hL2 : T.ShellPointwise) (hL3 : T.UVPointwise) :
    EdgeSpectralExpansion (fun p a b => Fs a b (momentumTorusPoint p))
      (packet8HeightDispersionOfChart T.native) := by
  have hrπ : r ≤ Real.pi := hr1.trans (by linarith [Real.pi_gt_three])
  set g := R.coupling T.quarticLimit with hgdef
  set c' := packet9ChiralityTransport T.native Md.c with hc'
  obtain ⟨κ, UV, K, hK, hUVm, hUVlip, hplane⟩ := packet8_planeSide_tested c' hW hUV hP5
  obtain ⟨Cw, s, s', Kw, hs, hs', hKw, hanz, hWb⟩ :=
    packet8_hW_of_ward Md hread κ hm0 hm hCd hg
  obtain ⟨Bp, bp, hBp, hbp, hP4'⟩ := hP4
  -- the exponent `b ≤ 1`
  set b : ℝ := min bp 1 with hbdef
  have hb0 : 0 < b := lt_min hbp one_pos
  have hb1 : b ≤ 1 := min_le_right _ _
  set q : ℝ := (2 : ℝ) ^ (-b) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hqbp : ((2 : ℝ) ^ (-bp)) ≤ q :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [min_le_left bp 1])
  have hqbp' : ∀ j : ℕ, ((2 : ℝ) ^ (-bp)) ^ j ≤ q ^ j := fun j =>
    pow_le_pow_left₀ (by positivity) hqbp j
  set dstar : ℝ := T.native.shell.dStar.1 with hdstar
  have hd0 : 0 < dstar := T.native.shell.dStar.property
  -- the data of the decomposition
  set uv : Fin 3 → Fin 3 → ℤ × ℤ → ℂ := fun i t z => T.uvPair ![(z, i), (0, t)] with huv
  set ell : ℕ → Fin 3 → Fin 3 → ℤ × ℤ → ℂ := fun j i t z => T.shellPair j ![(z, i), (0, t)]
    with hell
  set UVc : Fin 3 → Fin 3 → ℝ × ℝ → ℂ := fun i t k =>
    ∑ ω₁, ∑ ω₂, c' i ω₁ * c' t ω₂ * UV ω₁ ω₂ k with hUVc
  set UVd : Fin 3 → Fin 3 → Plane → ℂ := fun i t p =>
    latticeMultiplier (uv i t) p - UVc i t (packet8Refl p) with hUVd
  set Rr : ℕ → Fin 3 → Fin 3 → Plane → ℂ := fun j i t p =>
    latticeMultiplier (ell j i t) p - Dpl j i t (packet8Refl p) with hRr
  set Wf : Fin 3 → Fin 3 → Plane → ℂ := fun i t p =>
    packet8WardCoupled T.native g κ c' i t (packet8Refl p) with hWf
  set a : Fin 3 → ℂ := fun i => s * Md.c i 0 with ha
  set b' : Fin 3 → ℂ := fun i => s' * Md.c i 1 with hb'
  -- lattice kernels
  have huv1 : ∀ i t, Summable fun z => ‖uv i t z‖ := fun i t => (hL3.summable i t).1
  have hell1 : ∀ j i t, Summable fun z => ‖ell j i t z‖ := fun j i t => hL2.summable j i t
  have hLMc : ∀ j i t, Continuous (latticeMultiplier (ell j i t)) := fun j i t =>
    continuous_latticeMultiplier (hell1 j i t)
  have hLMuv : ∀ i t, Continuous (latticeMultiplier (uv i t)) := fun i t =>
    continuous_latticeMultiplier (huv1 i t)
  have hDplc : ∀ j i t, Continuous fun p : Plane => Dpl j i t (packet8Refl p) := fun j i t =>
    (hP5.1 j i t).comp continuous_packet8Refl
  -- plane ultraviolet multiplier: measurability and the variation bound
  have hUVcm : ∀ i t, Measurable fun p : Plane => UVc i t (packet8Refl p) := fun i t => by
    have h := continuous_packet8Refl.measurable
    simp only [hUVc]
    have := fun ω₁ ω₂ => (hUVm ω₁ ω₂).comp h
    fun_prop
  set Cc : Fin 3 → Fin 3 → ℝ := fun i t => ∑ ω₁, ∑ ω₂, ‖c' i ω₁‖ * ‖c' t ω₂‖ with hCc
  have hCc0 : ∀ i t, 0 ≤ Cc i t := fun i t => by positivity
  have hUVcLip : ∀ i t, ∀ p ∈ ball (0 : Plane) r,
      ‖UVc i t (packet8Refl p) - UVc i t (packet8Refl 0)‖ ≤ Cc i t * K * ‖p‖ := by
    intro i t p hp
    have hk := mem_packet8NativeBall_of_mem_ball hp
    rw [packet8Refl_zero]
    have : UVc i t (packet8Refl p) - UVc i t 0 = ∑ ω₁, ∑ ω₂,
        c' i ω₁ * c' t ω₂ * (UV ω₁ ω₂ (packet8Refl p) - UV ω₁ ω₂ 0) := by
      simp only [hUVc, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ω₁, ‖∑ ω₂, c' i ω₁ * c' t ω₂ * (UV ω₁ ω₂ (packet8Refl p) - UV ω₁ ω₂ 0)‖
        ≤ ∑ ω₁, ∑ ω₂, ‖c' i ω₁‖ * ‖c' t ω₂‖ * (K * ‖p‖) := by
          refine Finset.sum_le_sum fun ω₁ _ => (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun ω₂ _ => ?_
          rw [norm_mul, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (hUVlip ω₁ ω₂ _ hk).trans (mul_le_mul_of_nonneg_left (norm_packet8Refl_le p) hK)
      _ = Cc i t * K * ‖p‖ := by
          simp only [hCc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => by ring
  -- first moment of the lattice ultraviolet multiplier
  set DL : Fin 3 → Fin 3 → ℝ := fun i t =>
    ∑' z : ℤ × ℤ, Real.sqrt (((z.1 : ℝ)) ^ 2 + ((z.2 : ℝ)) ^ 2) * ‖uv i t z‖ with hDL
  have hDL0 : ∀ i t, 0 ≤ DL i t := fun i t =>
    tsum_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hUVlat : ∀ i t, ∀ p : Plane,
      ‖latticeMultiplier (uv i t) p - latticeMultiplier (uv i t) 0‖ ≤ DL i t * ‖p‖ := by
    intro i t p
    have := norm_sub_latticeMultiplier_le (huv1 i t) (hL3.summable i t).2 p
    rw [mul_comm]; exact this
  set Dit : Fin 3 → Fin 3 → ℝ := fun i t => DL i t + Cc i t * K with hDit
  set D : ℝ := ∑ i, ∑ t, Dit i t with hD
  have hDit0 : ∀ i t, 0 ≤ Dit i t := fun i t => add_nonneg (hDL0 i t) (mul_nonneg (hCc0 i t) hK)
  have hDit_le : ∀ i t, Dit i t ≤ D := fun i t => by
    refine (Finset.single_le_sum (f := fun t => Dit i t) (fun t _ => hDit0 i t)
      (Finset.mem_univ t)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ t, Dit i t)
      (fun i _ => Finset.sum_nonneg fun t _ => hDit0 i t) (Finset.mem_univ i)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => hDit0 i t
  have hUVvar : ∀ i t, ∀ p ∈ ball (0 : Plane) r, ‖UVd i t p - UVd i t 0‖ ≤ D * ‖p‖ := by
    intro i t p hp
    have h1 : UVd i t p - UVd i t 0 =
        (latticeMultiplier (uv i t) p - latticeMultiplier (uv i t) 0) -
          (UVc i t (packet8Refl p) - UVc i t (packet8Refl 0)) := by
      simp only [hUVd]; ring
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have e1 := hUVlat i t p
    have e2 := hUVcLip i t p hp
    calc _ ≤ DL i t * ‖p‖ + Cc i t * K * ‖p‖ := add_le_add e1 e2
      _ = Dit i t * ‖p‖ := by simp only [hDit]; ring
      _ ≤ D * ‖p‖ := mul_le_mul_of_nonneg_right (hDit_le i t) (norm_nonneg _)
  -- shell differences
  have hRbd : ∀ i t j, ‖Rr j i t 0‖ ≤ Bp * q ^ j ∧
      ∀ p ∈ ball (0 : Plane) r,
        ‖Rr j i t p - Rr j i t 0‖ ≤ Bp * q ^ j * min 1 (‖p‖ / (dstar / 2 ^ j)) := by
    intro i t j
    obtain ⟨h0, h1⟩ := hP4' i t j
    refine ⟨h0.trans (mul_le_mul_of_nonneg_left (hqbp' j) hBp), fun p hp => ?_⟩
    refine (h1 p hp).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hqbp' j) hBp)
      (le_min zero_le_one (div_nonneg (norm_nonneg _) (div_nonneg hd0.le (by positivity))))
  have hRball : ∀ i t j, ∀ p ∈ ball (0 : Plane) r, ‖Rr j i t p‖ ≤ (2 * Bp) * q ^ j := by
    intro i t j p hp
    obtain ⟨h0, h1⟩ := hRbd i t j
    have h2 := h1 p hp
    have hm1 : min 1 (‖p‖ / (dstar / 2 ^ j)) ≤ 1 := min_le_left _ _
    have hBq : 0 ≤ Bp * q ^ j := by positivity
    calc ‖Rr j i t p‖ = ‖Rr j i t 0 + (Rr j i t p - Rr j i t 0)‖ := by ring_nf
      _ ≤ ‖Rr j i t 0‖ + ‖Rr j i t p - Rr j i t 0‖ := norm_add_le _ _
      _ ≤ Bp * q ^ j + Bp * q ^ j * 1 :=
          add_le_add h0 (h2.trans (mul_le_mul_of_nonneg_left hm1 hBq))
      _ = (2 * Bp) * q ^ j := by ring
  have hRm : ∀ i t j, Measurable (Rr j i t) := fun i t j =>
    ((hLMc j i t).sub (hDplc j i t)).measurable
  -- the Ward multiplier
  have hWm : ∀ i t, Measurable (Wf i t) := fun i t =>
    (measurable_packet8WardCoupled T.native g κ c' i t).comp continuous_packet8Refl.measurable
  have hWbd : ∀ i t, ∃ MW : ℝ, ∀ p ∈ ball (0 : Plane) r, ‖Wf i t p‖ ≤ MW := by
    intro i t
    refine ⟨‖Cw i t‖ + ‖a i * a t‖ + ‖b' i * b' t‖ + Kw + ‖Wf i t 0‖, fun p hp => ?_⟩
    by_cases hp0 : p = 0
    · subst hp0
      have : 0 ≤ ‖Cw i t‖ + ‖a i * a t‖ + ‖b' i * b' t‖ + Kw := add_nonneg (by positivity) hKw
      linarith
    · have hp1 : ‖p‖ ≤ 1 := by
        have := mem_ball_zero_iff.1 hp
        linarith
      have h1 := hWb i t p hp0 hp1
      set L := heightComplexForm (packet8HeightDispersionOfChart T.native) p with hL
      set X : ℂ := Cw i t + a i * a t * (conj L / L) + b' i * b' t * (L / conj L) with hX
      have hX1 : ‖X‖ ≤ ‖Cw i t‖ + ‖a i * a t‖ + ‖b' i * b' t‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_conj_div_le_one L)
        · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_div_conj_le_one L)
      have h2 : ‖Wf i t p‖ ≤ Kw * ‖p‖ + ‖X‖ := by
        calc ‖Wf i t p‖ = ‖(Wf i t p - X) + X‖ := by rw [sub_add_cancel]
          _ ≤ ‖Wf i t p - X‖ + ‖X‖ := norm_add_le _ _
          _ ≤ Kw * ‖p‖ + ‖X‖ := add_le_add h1 le_rfl
      have h3 : Kw * ‖p‖ ≤ Kw := mul_le_of_le_one_right hKw hp1
      have h4 := norm_nonneg (Wf i t 0)
      linarith
  have hsub : ball (0 : Plane) r ⊆ heightSpectralSquare := fun p hp k =>
    (PiLp.norm_apply_le p k).trans ((mem_ball_zero_iff.1 hp).le.trans hrπ)
  -- the almost-everywhere decomposition, entry by entry (B4)
  have hall : ∀ i t, ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)),
      Fs i t (momentumTorusPoint p) = UVd i t p + (∑' j, Rr j i t p) + Wf i t p := by
    intro i t
    obtain ⟨MW, hMW⟩ := hWbd i t
    have hUVb : ∀ p ∈ ball (0 : Plane) r, ‖UVd i t p‖ ≤ ‖UVd i t 0‖ + D * r := fun p hp => by
      have h1 := hUVvar i t p hp
      have h2 : ‖p‖ ≤ r := (mem_ball_zero_iff.1 hp).le
      calc ‖UVd i t p‖ = ‖UVd i t 0 + (UVd i t p - UVd i t 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖UVd i t 0‖ + ‖UVd i t p - UVd i t 0‖ := norm_add_le _ _
        _ ≤ ‖UVd i t 0‖ + D * r :=
          add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left h2 hD0))
    have hUVdm : Measurable (UVd i t) := (hLMuv i t).measurable.sub (hUVcm i t)
    refine ae_decomposition_of_tested (r := r) (B := 2 * Bp) (q := q) (MU := ‖UVd i t 0‖ + D * r)
      (MW := MW) hq0 hq1 ?_ hUVdm.aestronglyMeasurable hUVb
      (fun j => (hRm i t j).aestronglyMeasurable) (fun j p hp => hRball i t j p hp)
      (hWm i t).aestronglyMeasurable hMW ?_
    · have h0 : IntegrableOn (fun p : Plane => Fs i t (momentumTorusPoint p)) heightSpectralSquare :=
        (memLp_comp_momentumTorusPoint (hF.memLp i t)).integrable (by norm_num)
      exact h0.mono_set hsub
    · intro ψ hψ hc hs
      have hsb : tsupport ψ ⊆ ball (0 : Plane) r := hs.trans sdiff_subset
      obtain ⟨hlsum, hlat⟩ := packet8_latticeSide_tested hF Mem hL1 hL2 hL3 hrπ i t hψ hc hsb
      obtain ⟨hpsum, hpl⟩ := hplane i t ψ hψ hc hs
      have hlsum' : Summable fun j => ‖∫ p : Plane, (ψ p : ℂ) * latticeMultiplier (ell j i t) p‖ :=
        hlsum
      have hlat' : ∫ p : Plane, (ψ p : ℂ) * Fs i t (momentumTorusPoint p) =
          (∫ p : Plane, (ψ p : ℂ) * latticeMultiplier (uv i t) p) +
            ∑' j, (∫ p : Plane, (ψ p : ℂ) * latticeMultiplier (ell j i t) p) := hlat
      have hpl' : (∑' j, ∫ p : Plane, (ψ p : ℂ) * Dpl j i t (packet8Refl p)) +
          (∫ p : Plane, (ψ p : ℂ) * UVc i t (packet8Refl p)) =
          ∫ p : Plane, (ψ p : ℂ) * Wf i t p := hpl
      have hψc := hψ.continuous
      have iUV := integrable_test_mul_cont hψc hc (hLMuv i t)
      have iDl : ∀ j, Integrable fun p : Plane => (ψ p : ℂ) * latticeMultiplier (ell j i t) p :=
        fun j => integrable_test_mul_cont hψc hc (hLMc j i t)
      have iDp : ∀ j, Integrable fun p : Plane => (ψ p : ℂ) * Dpl j i t (packet8Refl p) :=
        fun j => integrable_test_mul_cont hψc hc (hDplc j i t)
      have iUVc : Integrable fun p : Plane => (ψ p : ℂ) * UVc i t (packet8Refl p) := by
        refine integrable_test_mul hψ hc hsb (hUVcm i t).aestronglyMeasurable
          (M := ‖UVc i t (packet8Refl 0)‖ + Cc i t * K * r) fun p hp => ?_
        have h1 := hUVcLip i t p hp
        have h2 : ‖p‖ ≤ r := (mem_ball_zero_iff.1 hp).le
        calc ‖UVc i t (packet8Refl p)‖
            = ‖UVc i t (packet8Refl 0) + (UVc i t (packet8Refl p) - UVc i t (packet8Refl 0))‖ := by
              rw [add_sub_cancel]
          _ ≤ ‖UVc i t (packet8Refl 0)‖ + ‖UVc i t (packet8Refl p) - UVc i t (packet8Refl 0)‖ :=
              norm_add_le _ _
          _ ≤ ‖UVc i t (packet8Refl 0)‖ + Cc i t * K * r :=
              add_le_add le_rfl (h1.trans (mul_le_mul_of_nonneg_left h2
                (mul_nonneg (hCc0 i t) hK)))
      have iW : Integrable fun p : Plane => (ψ p : ℂ) * Wf i t p :=
        integrable_test_mul hψ hc hsb (hWm i t).aestronglyMeasurable hMW
      have e1 : ∫ p : Plane, (ψ p : ℂ) * UVd i t p =
          (∫ p : Plane, (ψ p : ℂ) * latticeMultiplier (uv i t) p) -
            ∫ p : Plane, (ψ p : ℂ) * UVc i t (packet8Refl p) := by
        simp only [hUVd, mul_sub]; exact integral_sub iUV iUVc
      have e2 : ∀ j, ∫ p : Plane, (ψ p : ℂ) * Rr j i t p =
          (∫ p : Plane, (ψ p : ℂ) * latticeMultiplier (ell j i t) p) -
            ∫ p : Plane, (ψ p : ℂ) * Dpl j i t (packet8Refl p) := fun j => by
        simp only [hRr, mul_sub]; exact integral_sub (iDl j) (iDp j)
      simp only [Complex.real_smul, e1, e2]
      rw [hlsum'.of_norm.tsum_sub hpsum.of_norm]
      linear_combination hlat' + hpl'
  have hdec : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i t : Fin 3,
      Fs i t (momentumTorusPoint p) = UVd i t p + (∑' j, Rr j i t p) + Wf i t p := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro t; exact hall i t
  refine edgeSpectralExpansion_of_pointwiseDecomposition_twoTerm hF
    (packet8HeightDispersionOfChart T.native) UVd Rr Wf Cw a b' (r := r) (d := dstar) (B := Bp)
    (D := D) (K := Kw) (ε := 1) (b := b) (fun i => hanz i) hr hrπ hd0 hBp hD0 hKw one_pos hb0 hb1
    hdec hUVvar (fun i t j => (hRbd i t j).1) (fun i t j => (hRbd i t j).2) ?_
  intro i t p hp hp0
  rw [Real.rpow_one]
  exact hWb i t p hp0 (by have := mem_ball_zero_iff.1 hp; linarith)

end

end TiltedIsing.Impl.RG.Weak51

