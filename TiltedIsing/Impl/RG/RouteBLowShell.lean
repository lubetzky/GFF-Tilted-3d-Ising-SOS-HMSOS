-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TestedMajorantPeriodBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionConclusion
import TiltedIsing.Impl.RG.SampledSourceMass
import TiltedIsing.Impl.RG.EdgeProfileRepresentation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OutgoingScale
import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import Mathlib.Tactic

/-! # Low-shell comparison from two runs -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Test a scalar sector with slot zero in ℓ¹ and the remaining slots in supremum norm. -/
private theorem scalar_test_le {m : ℕ} (U : SourceWord → Raw)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) {v κ b s L M H : ℝ}
    (hv : 0 ≤ v) (hκ : 0 ≤ κ) (hs : 0 < s) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hL : Summable (fun e => ‖A 0 e‖))
    (hmass : ∑' e, ‖A 0 e‖ ≤ L) (hpoint : ∀ i e, ‖A i e‖ ≤ M)
    (hsector : jointSectorMass U κ b s 0 m ≤ ENNReal.ofReal H)
    {z : ℂ} (hz : HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      ((m + 1).factorial : ℂ) * (v : ℂ) *
        U (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)) z) :
    ‖z‖ ≤ (m + 1).factorial * v * (L * M ^ m) * (s ^ (2 - ((m + 1 : ℕ) : ℝ)) * H) := by
  classical
  let d : ℝ := 2 - ((m + 1 : ℕ) : ℝ)
  let row (e : Fin (m + 1) → CoefficientRgEdge) :=
    U (List.ofFn e) 0 Fin.elim0 Fin.elim0
  let f (e : Fin (m + 1) → CoefficientRgEdge) :=
    ((m + 1).factorial : ℂ) * (v : ℂ) * row e * ∏ i, A i (e i)
  let split : (Fin (m + 1) → CoefficientRgEdge) ≃
      (Σ x : CoefficientRgEdge, {e : Fin (m + 1) → CoefficientRgEdge // e 0 = x}) :=
    { toFun := fun e => ⟨e 0, ⟨e, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨x, e, rfl⟩; rfl }
  have hpin (x : CoefficientRgEdge) :
      (∑' e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = x},
        ENNReal.ofReal (‖row e.val‖ * s ^ (-d))) ≤ ENNReal.ofReal H := by
    let incl (e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = x}) :
        {e : Fin (m + 1) → CoefficientRgEdge // anchor (e 0) = anchor x} :=
      ⟨e.val, congrArg anchor e.property⟩
    have hincl : Function.Injective incl := fun a b hab =>
      Subtype.ext (congrArg (fun p => p.val) hab)
    refine le_trans ?_ ((le_iSup _ (anchor x)).trans hsector)
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hincl _)
    apply ENNReal.tsum_le_tsum
    intro e
    refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → JetLeg))
    refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → Pt))
    apply ENNReal.ofReal_le_ofReal
    have hw : 1 ≤ Real.exp (κ * conditionalRGPositionTreeLength s
        (Fin.append (Fin.elim0 : Fin 0 → Pt) (anchor ∘ e.val))) := by
      exact Real.one_le_exp (mul_nonneg hκ (conditionalRGPositionTreeLength_nonneg _ _))
    simpa [row, incl, d, engineeringDimension, jetWordOrder] using
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg (row e.val))
        (Real.rpow_nonneg hs.le _)) hw)
  have hrow (x : CoefficientRgEdge) :
      (∑' e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = x},
        ENNReal.ofReal ‖row e.val‖) ≤ ENNReal.ofReal (s ^ d * H) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    refine le_trans (b := ENNReal.ofReal (s ^ d) *
      ∑' e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = x},
        ENNReal.ofReal (‖row e.val‖ * s ^ (-d))) ?_ (by gcongr; exact hpin x)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro e
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    rw [mul_left_comm, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, mul_one]
  let scale : ℝ := (m + 1).factorial * v * M ^ m
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hL₀ : 0 ≤ L := (tsum_nonneg fun _ => norm_nonneg _).trans hmass
  have hterm (x : CoefficientRgEdge)
      (e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = x}) :
      ‖f e.val‖ ≤ (scale * ‖A 0 x‖) * ‖row e.val‖ := by
    have hp : ‖∏ i : Fin m, A i.succ (e.val i.succ)‖ ≤ M ^ m := by
      rw [norm_prod]
      simpa using (Finset.prod_le_prod₀ (fun i _ => norm_nonneg (A i.succ (e.val i.succ)))
        (fun i _ => hpoint i.succ (e.val i.succ)) :
        (∏ i : Fin m, ‖A i.succ (e.val i.succ)‖) ≤ ∏ _i : Fin m, M)
    dsimp only [f]
    rw [Fin.prod_univ_succ, e.property]
    simp only [norm_mul, Complex.norm_natCast, Complex.norm_of_nonneg hv]
    calc
      _ ≤ ((m + 1).factorial * v * ‖row e.val‖) * (‖A 0 x‖ * M ^ m) := by gcongr
      _ = _ := by dsimp [scale]; ring
  have htest (x : CoefficientRgEdge) :
      (∑' e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = x},
        ‖f e.val‖ₑ) ≤ ENNReal.ofReal (scale * ‖A 0 x‖) * ENNReal.ofReal (s ^ d * H) := by
    refine (ENNReal.tsum_le_tsum (g := fun e => ENNReal.ofReal (scale * ‖A 0 x‖) *
      ENNReal.ofReal ‖row e.val‖) fun e => ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (mul_nonneg hscale (norm_nonneg _)), ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hterm x e)
    · rw [ENNReal.tsum_mul_left]
      gcongr
      exact hrow x
  have hsum : (∑' e, ‖f e‖ₑ) ≤ ENNReal.ofReal (scale * L * (s ^ d * H)) := by
    rw [← split.symm.tsum_eq (fun e => ‖f e‖ₑ), ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum htest).trans ?_
    simp_rw [ENNReal.ofReal_mul hscale]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => norm_nonneg _) hL]
    rw [ENNReal.ofReal_mul (mul_nonneg hscale hL₀), ENNReal.ofReal_mul hscale]
    gcongr
  have hz' : HasSum f z := hz
  have hn := (enorm_tsum_le_tsum_enorm (f := f)).trans hsum
  rw [hz'.tsum_eq, ← ofReal_norm] at hn
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal
    (mul_nonneg (mul_nonneg hscale hL₀) (mul_nonneg (Real.rpow_nonneg hs.le _) hH))] at hle
  unfold scale d at hle
  convert hle using 1
  ring

/-- The two calibrated runs supply the low-shell clause of
`packet9TestedMajorant_of_periodBounds` (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). The common
source rescaling and the activity amplitude are fixed before the profile tests. -/
theorem packet9LowShellPeriodBound_of_f54Runs_uniformPrices
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (G : KernelChart) (hS : G.sampler = jetF54SamplingKernel D) (hD : G.shell = D.shell)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs) :
    ∃ κWide bWide δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (m : ℕ), 3 ≤ m → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ) (lam Q : ℝ),
      0 < lam → 0 ≤ Q →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (Y P : Item5PrescribedExpansion G) (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
          (∀ j, Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
          (∀ j, P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
          (∀ j, P.DifferenceBudget Y κWide bWide ρ c₁ cΓ 1 0 Q
            (fun t => Q * decay (1/32) ^ t) j) →
          ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
          ∀ k : ℕ+,
          let K := ((k : ℕ) : ℝ)
          let A := packet9LatticeProfiles a k
          let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
          let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
          let F := fun (Z : Item5PrescribedExpansion G) j (e : Fin m → CoefficientRgEdge) =>
            (m.factorial : ℂ) * (((lam ^ m)⁻¹ : ℝ) : ℂ) *
              Z.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)
          (∀ j, HasSum (F Y j) (X j) ∧ HasSum (F P j) (packet9PlaneShell D u Jp j)) →
          Packet9PlaneShellLimits D u Jp →
          ∀ J j : ℕ, j < J → ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
            ‖X j - packet9ShellScalarAt D u Jp j L‖ ≤
              C * (K * infraredScale D.shell j) ^ (2 - (m : ℝ)) *
                (2 : ℝ) ^ (-(1/128 : ℝ) * j) + η := by
  obtain ⟨κ, κWide, b, bWide, δ₀, η₀, τ, hκpos, _, _, _, _, hb, _, _, hδ₀, _, hη₀, H⟩ :=
    G.item5_f54 D hS hD c₁ cΓ 1 κ₀ (1/192) ρ Cend Cz Cs
      h₁ hΓ le_rfl hκ (by norm_num) le_rfl hρ hEnd hz hs
  refine ⟨κWide, bWide, δ₀, hδ₀, ?_⟩
  intro m hm ε R S lam Q hlam hQ
  obtain ⟨Cₘ, hCₘ, Hm⟩ := H m (by omega)
  obtain ⟨Cprof, hCprof, Hprof⟩ := packet9LatticeProfiles_sampledMass_and_pointwise (m := m) ε R S
  let r := decay (1/4)
  let t := decay (1/32)
  have hr : 0 < r := decay_pos _
  have ht : 0 < t := decay_pos _
  have hrt : r < t := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let H₀ := (2 : ℝ) ^ ((m : ℝ) - 2) * (Cₘ * Q * (1 + (1 - r / t)⁻¹))
  have hH₀ : 0 ≤ H₀ := by
    have := sub_nonneg.mpr ((div_lt_one ht).mpr hrt).le
    dsimp [H₀]
    positivity
  let v : ℝ := (lam ^ m)⁻¹
  have hv : 0 ≤ v := by dsimp [v]; positivity
  let C : ℝ := m.factorial * v * Cprof ^ m * H₀
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Y P δ hδ hδle hY hP hdiff a ha k K A Jp X F hread hlimits J j _ η hη
  have hscale (n : ℕ) : 0 < infraredScale D.shell n :=
    div_pos D.shell.dStar.property (by positivity)
  let U := item5Difference (Y.connectedOutput j) (P.connectedOutput j)
  have hobs := (Hm P Y δ 0 j Q _ hδ hδle le_rfl hη₀.le (hP j) (hY j) (hdiff j)).2.2.2.1
  change jointSectorMass U (Real.sqrt 2 * κ) ((2 : ℝ) ^ (5/2 : ℝ) * b)
    (infraredScale G.shell (j + 1)) 0 (m - 1) ≤
      ENNReal.ofReal (Cₘ * _ * activities j (1/4) Q (fun n => Q * t ^ n)) at hobs
  rw [hD] at hobs
  have hact : activities j (1/4) Q (fun n => Q * t ^ n) ≤ Q * (1 + (1 - r / t)⁻¹) * t ^ j := by
    unfold activities
    simp only [Packet3.memory, ← decay_pow, Nat.sub_zero]
    rw [show (∑ n ∈ Finset.range (j + 1), r ^ (j - n) * (Q * t ^ n)) =
        Q * ∑ n ∈ Finset.range (j + 1), r ^ (j - n) * t ^ n by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
    calc
      _ ≤ Q * t ^ j + Q * ((1 - r / t)⁻¹ * t ^ j) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt.le _) hQ)
          (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hr.le ht hrt j) hQ)
      _ = _ := by ring
  have hm' : m - 1 + 1 = m := by omega
  have hsector : jointSectorMass U κ b (infraredScale D.shell j) 0 (m - 1) ≤
      ENNReal.ofReal (H₀ * t ^ j) := by
    have hd := item5JointSectorMass_double_le U κ b _ (zero_le_one.trans hb) (hscale (j+1)) 0 (m-1)
    rw [show 2 * infraredScale D.shell (j+1) = infraredScale D.shell j by
      rw [infraredScale_succ]; ring, hm'] at hd
    simp only [mul_zero, zero_mul, Real.rpow_zero, mul_one] at hobs
    refine hd.trans (le_trans (b := ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) - 2)) *
      ENNReal.ofReal (Cₘ * activities j (1/4) Q (fun n => Q * t ^ n))) ?_ ?_)
    · gcongr
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2 : ℝ) ^ ((m : ℝ) - 2) * (Cₘ * (Q * (1 + (1 - r / t)⁻¹) * t ^ j)) := by gcongr
        _ = _ := by dsimp [H₀]; ring
  have hK : 0 < K := by dsimp [K]; exact_mod_cast k.pos
  have hmnorm : 0 ≤ Cprof / K := div_nonneg hCprof hK.le
  have htest : ‖X j - packet9PlaneShell D u Jp j‖ ≤
      m.factorial * v * ((Cprof * K) * (Cprof / K) ^ (m - 1)) *
        (infraredScale D.shell j ^ (2 - (m : ℝ)) * (H₀ * t ^ j)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    simp only [Nat.succ_sub_one] at *
    apply scalar_test_le U A hv hκpos.le (hscale j) hmnorm (by positivity)
    · exact packet9_latticeProfile_summable (a 0) k
    · exact (Hprof a ha k 0).1
    · intro i e
      exact (Hprof a ha k i).2 e
    · exact hsector
    · convert ((hread j).1.sub (hread j).2) using 1
      funext e
      dsimp [U, F, item5Difference]
      ring
  have hpower : K * K⁻¹ ^ (m - 1) = K ^ (2 - (m : ℝ)) := by
    calc
      _ = K ^ (1 : ℝ) * K ^ (-1 * ((m - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_one, Real.rpow_mul_natCast hK.le, Real.rpow_neg_one]
      _ = _ := by
        rw [← Real.rpow_add hK, Nat.cast_sub (by omega : 1 ≤ m)]
        congr 1
        push_cast
        ring
  have hnorm : (Cprof * K) * (Cprof / K) ^ (m - 1) =
      Cprof ^ m * K ^ (2 - (m : ℝ)) := by
    have he : Cprof ^ m = Cprof ^ (m - 1) * Cprof := by
      rw [← pow_succ, hm']
    rw [div_eq_mul_inv, mul_pow, ← hpower, he]
    ring
  have hplane : ‖X j - packet9PlaneShell D u Jp j‖ ≤
      C * (K * infraredScale D.shell j) ^ (2 - (m : ℝ)) * (2 : ℝ) ^ (-(1/128 : ℝ) * j) := by
    refine htest.trans ?_
    rw [hnorm, Real.mul_rpow hK.le (hscale j).le]
    have hrate : t ^ j ≤ (2 : ℝ) ^ (-(1/128 : ℝ) * j) := by
      rw [show t = decay (1/32) from rfl, decay_pow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : 0 ≤ (j : ℝ) := by positivity
      linarith
    calc
      _ = (m.factorial * v * Cprof ^ m * H₀ *
          (K ^ (2 - (m : ℝ)) * infraredScale D.shell j ^ (2 - (m : ℝ)))) * t ^ j := by ring
      _ ≤ _ := by
        have := hscale j
        exact mul_le_mul_of_nonneg_left hrate (by positivity)
  have hnear := Metric.tendsto_nhds.mp (hlimits j) η hη
  filter_upwards [hnear] with L hL
  have herror : ‖packet9PlaneShell D u Jp j - packet9ShellScalarAt D u Jp j L‖ ≤ η := by
    simpa [dist_eq_norm, norm_sub_rev] using hL.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hplane herror)

/-- The low-shell estimate with the test order fixed at the call site. -/
theorem packet9LowShellPeriodBound_of_f54Runs
    {ν : StationaryErgodicLozengeLaw} {B : CoefficientRgBulkSourceResponseData ν}
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (G : KernelChart) (hS : G.sampler = jetF54SamplingKernel D) (hD : G.shell = D.shell)
    {c₁ cΓ κ₀ ρ Cend Cz Cs : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ : 0 < κ₀) (hρ : 0 < ρ) (hEnd : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (m : ℕ) (hm : 3 ≤ m) (ε R : ℝ) (S : ℕ × ℕ → ℝ) (lam Q : ℝ)
    (hlam : 0 < lam) (hQ : 0 ≤ Q) :
    ∃ κWide bWide δ₀ C : ℝ, 0 < δ₀ ∧ 0 ≤ C ∧
      ∀ (Y P : Item5PrescribedExpansion G) (δ : ℝ), 0 ≤ δ → δ ≤ δ₀ →
        (∀ j, Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
        (∀ j, P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
        (∀ j, P.DifferenceBudget Y κWide bWide ρ c₁ cΓ 1 0 Q
          (fun t => Q * decay (1/32) ^ t) j) →
        ∀ (a : Fin m → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles ε R S a →
        ∀ k : ℕ+,
        let K := ((k : ℕ) : ℝ)
        let A := packet9LatticeProfiles a k
        let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
        let X := fun j => packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A
        let F := fun (Z : Item5PrescribedExpansion G) j (e : Fin m → CoefficientRgEdge) =>
          (m.factorial : ℂ) * (((lam ^ m)⁻¹ : ℝ) : ℂ) *
            Z.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)
        (∀ j, HasSum (F Y j) (X j) ∧ HasSum (F P j) (packet9PlaneShell D u Jp j)) →
        Packet9PlaneShellLimits D u Jp →
        ∀ J j : ℕ, j < J → ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
          ‖X j - packet9ShellScalarAt D u Jp j L‖ ≤
            C * (K * infraredScale D.shell j) ^ (2 - (m : ℝ)) *
              (2 : ℝ) ^ (-(1/128 : ℝ) * j) + η := by
  obtain ⟨κWide, bWide, δ₀, hδ₀, hbound⟩ :=
    packet9LowShellPeriodBound_of_f54Runs_uniformPrices (B := B) (u := u) (c := c) G hS hD
      h₁ hΓ hκ hρ hEnd hz hs
  obtain ⟨C, hC, htest⟩ := hbound m hm ε R S lam Q hlam hQ
  exact ⟨κWide, bWide, δ₀, C, hδ₀, hC, htest⟩

/-- In the observation window, the sampled test pays the engineering
power of the anchored sector uniformly over all field degrees. -/
theorem packet9_testedFieldMass_le_of_jointSectorMass
    {m : ℕ} (U : SourceWord → Raw)
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    {B : ℝ} (hB : 0 ≤ B)
    (hMass : (∑' e, ‖packet9LatticeProfiles a k 0 e‖) ≤ B * ((k : ℕ) : ℝ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / ((k : ℕ) : ℝ))
    {κ b s : ℝ} (hs : 0 < s)
    (hb : 0 ≤ b) (hObs : 1 ≤ ((k : ℕ) : ℝ) * s)
    (hObs' : ((k : ℕ) : ℝ) * s < 2)
    {cap : ENNReal} (hSector : (∑' n, jointSectorMass U κ b s n m) ≤ cap) :
    let A := packet9LatticeProfiles a k
    (∑' n : ℕ, ∑' e : Fin (m + 1) → CoefficientRgEdge,
      ∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt,
      ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
        s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
        (∏ i, ‖A i (e i)‖))) ≤ ENNReal.ofReal (2 * B ^ (m + 1)) * cap := by
  classical
  intro A
  let K := ((k : ℕ) : ℝ)
  let d := 2 - ((m + 1 : ℕ) : ℝ)
  have hK : 0 < K := by dsimp [K]; exact_mod_cast k.pos
  let p : ℝ := (B / K) ^ m * s ^ d
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let V (n : ℕ) (e : Fin (m + 1) → CoefficientRgEdge) (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * item5JointWeight κ b s l (Fin.append x (anchor ∘ e)))
  let split : (Fin (m + 1) → CoefficientRgEdge) ≃
      (Σ y : CoefficientRgEdge, {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y}) :=
    { toFun := fun e => ⟨e 0, ⟨e, rfl⟩⟩
      invFun := fun z => z.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨y, e, rfl⟩; rfl }
  have hpin (n : ℕ) (y : CoefficientRgEdge) :
      (∑' e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y},
        ∑' l, ∑' x, V n e.val l x) ≤ jointSectorMass U κ b s n m := by
    let incl (e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y}) :
        {e : Fin (m + 1) → CoefficientRgEdge // anchor (e 0) = anchor y} :=
      ⟨e.val, congrArg anchor e.property⟩
    have hi : Function.Injective incl := fun r w h =>
      Subtype.ext (congrArg (fun q => q.val) h)
    refine (ENNReal.tsum_comp_le_tsum_of_injective hi
      (fun e => ∑' l, ∑' x, V n e.val l x)).trans ?_
    unfold jointSectorMass
    refine le_trans ?_ (le_iSup _ (anchor y))
    apply ENNReal.tsum_le_tsum
    intro e
    apply ENNReal.tsum_le_tsum
    intro l
    apply ENNReal.tsum_le_tsum
    intro x
    simp only [V, item5JointWeight, mul_assoc, le_refl]
  have hw (n : ℕ) (e : Fin (m + 1) → CoefficientRgEdge) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
        s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
        (∏ i, ‖A i (e i)‖)) ≤ ENNReal.ofReal (p * ‖A 0 (e 0)‖) * V n e l x := by
    rw [Fin.prod_univ_succ]
    have hprod : (∏ i : Fin m, ‖A i.succ (e i.succ)‖) ≤ (B / K) ^ m := by
      calc
        _ ≤ ∏ _i : Fin m, B / K :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg (A i.succ (e i.succ)))
            (fun i _ => hPoint i.succ (e i.succ))
        _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [V]
    rw [← ENNReal.ofReal_mul (mul_nonneg hp (norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    unfold p item5JointWeight
    have he : s ^ ((n : ℝ) / 2) = s ^ d * s ^ (-engineeringDimension n (m + 1)) := by
      rw [← Real.rpow_add hs]
      congr 1
      unfold d engineeringDimension
      ring
    rw [he]
    calc
      _ ≤ ‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
          (s ^ d * s ^ (-engineeringDimension n (m + 1))) * s ^ jetWordOrder l *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
          (‖A 0 (e 0)‖ * (B / K) ^ m) := by gcongr
      _ = _ := by ring
  have hProfSum : (∑' y, ENNReal.ofReal (p * ‖A 0 y‖)) ≤ ENNReal.ofReal (2 * B ^ (m + 1)) := by
    have hsum : Summable (fun y => ‖A 0 y‖) := packet9_latticeProfile_summable (a 0) k
    simp_rw [ENNReal.ofReal_mul hp]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum,
      ← ENNReal.ofReal_mul hp]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left hMass hp).trans ?_
    have hpow : K * K⁻¹ ^ m = K ^ d := by
      calc
        _ = K ^ (1 : ℝ) * K ^ (-1 * (m : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_mul_natCast hK.le, Real.rpow_neg_one]
        _ = _ := by rw [← Real.rpow_add hK]; congr 1; unfold d; push_cast; ring
    have hprod : p * (B * K) = B ^ (m + 1) * (K * s) ^ d := by
      rw [Real.mul_rpow hK.le hs.le, pow_succ]
      unfold p
      rw [div_eq_mul_inv, mul_pow, ← hpow]
      ring
    rw [hprod]
    have hpow_obs : (K * s) ^ d ≤ 2 := by
      by_cases hm : m = 0
      · have hd : d = 1 := by norm_num [d, hm]
        rw [hd, Real.rpow_one]
        exact hObs'.le
      · have hd : d ≤ 0 := by
          unfold d
          exact sub_nonpos.mpr (by exact_mod_cast (show 2 ≤ m + 1 by omega))
        exact (Real.rpow_le_one_of_one_le_of_nonpos hObs hd).trans (by norm_num)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hpow_obs (by positivity)
  refine le_trans (b := ENNReal.ofReal (2 * B ^ (m + 1)) *
    ∑' n, jointSectorMass U κ b s n m) ?_ (by gcongr)
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  refine le_trans (b := (∑' y, ENNReal.ofReal (p * ‖A 0 y‖)) *
    jointSectorMass U κ b s n m) ?_ (by gcongr)
  rw [← split.symm.tsum_eq, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro y
  calc
    _ ≤ ∑' e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y},
        ∑' l, ∑' x, ENNReal.ofReal (p * ‖A 0 y‖) * V n e.val l x := by
      apply ENNReal.tsum_le_tsum
      intro e
      apply ENNReal.tsum_le_tsum
      intro l
      apply ENNReal.tsum_le_tsum
      intro x
      have he : split.symm ⟨y, e⟩ = e.val := rfl
      rw [he]
      simpa only [e.property] using hw n e.val l x
    _ = ENNReal.ofReal (p * ‖A 0 y‖) *
        ∑' e : {e : Fin (m + 1) → CoefficientRgEdge // e 0 = y}, ∑' l, ∑' x, V n e.val l x := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr; exact hpin n y

/-- Fully testing the source positions of the incoming fields at the observation
scale preserves the Item 5 difference bound. All field degrees and the spatial
reserve are retained. -/
theorem packet9RouteB_restartFieldMass_le_of_jointMass
    {G : KernelChart} (Y P : Item5PrescribedExpansion G) (j : ℕ)
    {m : ℕ}
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    {B : ℝ} (hB : 0 ≤ B)
    (hMass : (∑' e, ‖packet9LatticeProfiles a k 0 e‖) ≤ B * ((k : ℕ) : ℝ))
    (hPoint : ∀ i e, ‖packet9LatticeProfiles a k i e‖ ≤ B / ((k : ℕ) : ℝ))
    {κ b H : ℝ} {D : AdaptedInfraredCutoffData}
    (hb : 0 ≤ b) (hObs : 1 ≤ ((k : ℕ) : ℝ) * infraredScale D.shell (j + 1))
    (hObs' : ((k : ℕ) : ℝ) * infraredScale D.shell (j + 1) < 2)
    (hSector : (∑' n, jointSectorMass (item5Difference (Y.sourcedRemainder j)
      (P.sourcedRemainder j)) κ b (infraredScale D.shell (j + 1)) n m) ≤ ENNReal.ofReal H) :
    let s := infraredScale D.shell (j + 1)
    let A := packet9LatticeProfiles a k
    let U := item5Difference (Y.sourcedRemainder j) (P.sourcedRemainder j)
    (∑' n : ℕ, ∑' e : Fin (m + 1) → CoefficientRgEdge,
      ∑' l : Fin n → JetLeg, ∑' x : Fin n → Pt,
      ENNReal.ofReal (‖U (List.ofFn e) n l x‖ * (b ^ n / n.factorial) *
        s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
        Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))) *
        (∏ i, ‖A i (e i)‖))) ≤ ENNReal.ofReal (2 * B ^ (m + 1)) * ENNReal.ofReal H := by
  exact packet9_testedFieldMass_le_of_jointSectorMass _ a k hB hMass hPoint
    (div_pos D.shell.dStar.property (by positivity)) hb hObs hObs' hSector

end TiltedIsing.Impl.RG.Weak51
end
