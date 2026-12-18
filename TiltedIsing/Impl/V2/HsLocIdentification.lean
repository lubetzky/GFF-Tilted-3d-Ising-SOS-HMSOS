-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.HsLocInterfaces
import all TiltedIsing.Impl.V2.LocalFieldFourier
import TiltedIsing.Impl.V2.PinnedModeFidi
import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace Set Function
open scoped ENNReal ContDiff Distributions SchwartzMap

namespace TiltedIsing.V2

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "BS(" s ")" => BesselPotentialSpace Plane ℂ (-s) 2
local notation "ModeIndex" => (ℤ × ℤ) × Bool
local notation "Window" => lp (fun _ : ModeIndex ↦ ℝ) 2

private def planeTest (f : Plane → ℝ) (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    PlaneTest :=
  ⟨f, hd, hc, subset_univ _⟩

private theorem exists_plateau {K : Set Plane} (hK : IsCompact K) :
    ∃ ρ : PlaneTest, ∀ x ∈ K, ρ x = 1 := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨f, hfd, -, hf, hf1⟩ := exists_contDiff_support_eq_eq_one_iff
    (Metric.isOpen_ball (x := (0 : Plane)) (ε := r + 1)) hK.isClosed
    (hr.trans (Metric.closedBall_subset_ball (by linarith)))
  refine ⟨planeTest f hfd ?_, fun x hx ↦ (hf1 x).1 hx⟩
  exact (isCompact_closedBall (0 : Plane) (r + 1)).of_isClosed_subset
    isClosed_closure (closure_minimal (hf ▸ Metric.ball_subset_closedBall) Metric.isClosed_closedBall)

private theorem plateau_mul {ρ φ : PlaneTest} (h : ∀ x ∈ tsupport φ, ρ x = 1) (x : Plane) :
    φ x = ρ x * φ x := by
  by_cases hx : x ∈ support φ
  · rw [h x (subset_closure hx), one_mul]
  · rw [notMem_support.mp hx, mul_zero]

private theorem part_spec {s : ℝ} (u : HsLoc s) (η : PlaneTest) :
    IsTemperedLocalization u.1 η (u.part η).toDistr :=
  Classical.choose_spec (u.2 η)

private theorem loc_eq (h1 : HsLocS1Interface) {s : ℝ} {u : PlaneDistribution}
    {η : PlaneTest} {b c : BS(s)} (hb : IsTemperedLocalization u η b.toDistr)
    (hc : IsTemperedLocalization u η c.toDistr) : b = c :=
  BesselPotentialSpace.ext (h1.2.1 u η _ _ hb hc)

private theorem loc_sub {s : ℝ} {u v : PlaneDistribution} {η : PlaneTest} {b c : BS(s)}
    (hb : IsTemperedLocalization u η b.toDistr) (hc : IsTemperedLocalization v η c.toDistr) :
    IsTemperedLocalization (u - v) η (b - c).toDistr := by
  intro φ ηφ Φ hmul hΦ
  rw [BesselPotentialSpace.toDistr_sub, sub_apply, hb φ ηφ Φ hmul hΦ,
    hc φ ηφ Φ hmul hΦ, sub_apply, Complex.ofReal_sub]

private theorem continuous_part {s : ℝ} (η : PlaneTest) :
    Continuous fun u : HsLoc s ↦ u.part η :=
  (continuous_apply η).comp (show Continuous (fun u : HsLoc s ↦
    fun θ : PlaneTest ↦ u.part θ) from continuous_induced_dom)

private theorem part_eval {s : ℝ} {ρ φ : PlaneTest}
    (hρ : ∀ x ∈ tsupport φ, ρ x = 1) {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)}
    (hJ : ∀ φ x, J φ x = (φ x : ℂ)) (u : HsLoc s) :
    ((u.part ρ).toDistr (J φ)).re = u.1 φ := by
  rw [part_spec u ρ φ φ (J φ) (plateau_mul hρ) (hJ φ)]
  rfl

private theorem continuous_pairing {s : ℝ} (h1 : HsLocS1Interface) (φ : PlaneTest) :
    Continuous fun u : HsLoc s ↦ u.1 φ := by
  obtain ⟨J, hJ⟩ := h1.1
  obtain ⟨ρ, hρ⟩ := exists_plateau φ.hasCompactSupport
  have hc : Continuous (fun u : HsLoc s ↦ ((u.part ρ).toDistr (J φ)).re) :=
    Complex.continuous_re.comp ((h1.2.2 s).1 (J φ) |>.comp (continuous_part ρ))
  simpa only [part_eval hρ hJ] using hc

private def regular (g : Plane → ℝ) : PlaneDistribution :=
  Distribution.ofFun ⊤ g volume ⊤

private theorem regular_apply {g : Plane → ℝ} (hg : Continuous g) (φ : PlaneTest) :
    regular g φ = ∫ x, φ x * g x := by
  exact Distribution.ofFun_apply (hg.locallyIntegrable.locallyIntegrableOn Set.univ)

private theorem regular_sub {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    regular (f - g) = regular f - regular g := by
  unfold regular
  rw [sub_eq_add_neg, Distribution.ofFun_add (hf.locallyIntegrable.locallyIntegrableOn _)
    (hg.neg.locallyIntegrable.locallyIntegrableOn _), Distribution.ofFun_neg, sub_eq_add_neg]

private theorem window_test {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) (i : ModeIndex) :
    ContDiff ℝ ∞ (windowMode χ j i) := by
  have hphase : ContDiff ℝ ∞ (fun u : Plane ↦
      2 * Real.pi * ((i.1.1 : ℝ) * u 0 + (i.1.2 : ℝ) * u 1) / (4 * ((j : ℝ) + 2))) := by
    fun_prop
  unfold windowMode
  cases i.2
  · exact (hχ j).1.mul (Real.contDiff_cos.comp hphase)
  · exact (hχ j).1.mul (Real.contDiff_sin.comp hphase)

private def modeTest {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) (i : ModeIndex) :
    PlaneTest :=
  planeTest (windowMode χ j i) (window_test hχ j i) (hasCompactSupport_windowMode hχ j i)

private theorem modeTest_support {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ)
    (i : ModeIndex) : tsupport (modeTest hχ j i) ⊆ tsupport (χ j) :=
  tsupport_mul_subset_left

private theorem exists_sample {s : ℝ} (hs : 0 < s) (h2 : HsLocS2Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ)
    (J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)) (hJ : ∀ φ x, J φ x = (φ x : ℂ)) :
    ∃ C > 0, ∀ v : BS(s), ∃ a : Window, ‖a‖ ≤ C * ‖v‖ ∧
      ∀ i, a i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re := by
  obtain ⟨C, hC, h⟩ := h2 s hs χ hχ j
  refine ⟨C, hC, fun v ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := h v
  refine ⟨a, ha, fun i ↦ ?_⟩
  obtain ⟨Φ, hΦ, hi⟩ := he i
  have : Φ = J (modeTest hχ j i) := DFunLike.ext _ _ fun x ↦ (hΦ x).trans (hJ (modeTest hχ j i) x).symm
  simpa only [this] using hi

private def sampleHom {s : ℝ} {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ)
    (J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)) (C : ℝ)
    (h : ∀ v : BS(s), ∃ a : Window, ‖a‖ ≤ C * ‖v‖ ∧
      ∀ i, a i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re) :
    NormedAddGroupHom BS(s) Window := by
  let A (v : BS(s)) := Classical.choose (h v)
  have hA (v : BS(s)) : ‖A v‖ ≤ C * ‖v‖ ∧
      ∀ i, A v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re :=
    Classical.choose_spec (h v)
  refine ⟨A, ?_, C, fun v ↦ (hA v).1⟩
  · intro v w
    apply lp.ext
    funext i
    simp only [lp.coeFn_add, Pi.add_apply, (hA _).2,
      BesselPotentialSpace.toDistr_add, add_apply, Complex.add_re, mul_add]

private theorem sampleHom_apply {s : ℝ} {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ)
    (J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)) (C : ℝ)
    (h : ∀ v : BS(s), ∃ a : Window, ‖a‖ ≤ C * ‖v‖ ∧
      ∀ i, a i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re)
    (v : BS(s)) (i : ModeIndex) :
    sampleHom hχ j J C h v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re :=
  (Classical.choose_spec (h v)).2 i

private theorem exists_sampler {s : ℝ} (hs : 0 < s) (h2 : HsLocS2Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)) (hJ : ∀ φ x, J φ x = (φ x : ℂ)) :
    ∃ A : ℕ → NormedAddGroupHom BS(s) Window, ∀ j v i,
      A j v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re := by
  have h j := exists_sample hs h2 hχ j J hJ
  choose C hC H using h
  exact ⟨fun j ↦ sampleHom hχ j J (C j) (H j),
    fun j ↦ sampleHom_apply hχ j J (C j) (H j)⟩

private def windowPlateau {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) : PlaneTest :=
  Classical.choose (exists_plateau (hasCompactSupport_cutoff hχ j))

private theorem windowPlateau_spec {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (j : ℕ) :
    ∀ x ∈ tsupport (χ j), windowPlateau hχ j x = 1 :=
  Classical.choose_spec (exists_plateau (hasCompactSupport_cutoff hχ j))

private def allSamples {s : ℝ} {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (A : ℕ → NormedAddGroupHom BS(s) Window) (u : HsLoc s) : WindowArrays :=
  fun j ↦ A j (u.part (windowPlateau hχ j))

private theorem continuous_allSamples {s : ℝ} {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    (A : ℕ → NormedAddGroupHom BS(s) Window) : Continuous (allSamples hχ A) :=
  continuous_pi fun j ↦ (A j).continuous.comp (continuous_part (windowPlateau hχ j))

private theorem allSamples_apply {s : ℝ} {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    {A : ℕ → NormedAddGroupHom BS(s) Window}
    (hA : ∀ j v i, A j v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re)
    (u : HsLoc s) (j : ℕ) (i : ModeIndex) (φ : PlaneTest) (hφ : ∀ x, φ x = windowMode χ j i x) :
    allSamples hχ A u j i = modeWeight s i.1 * u.1 φ := by
  have he : φ = modeTest hχ j i := DFunLike.ext _ _ hφ
  subst φ
  rw [allSamples, hA]
  congr 1
  rw [part_spec u _ _ _ _ (plateau_mul (fun x hx ↦
    windowPlateau_spec hχ j x (modeTest_support hχ j i hx))) (hJ _)]
  rfl

private theorem mem_regular {s : ℝ} (hs : 0 < s) (h3 : HsLocS3Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (g : PlaneTest) :
    MemHsLoc s (regular g) := by
  intro η
  obtain ⟨j, C, -, h⟩ := h3 s hs χ hχ η
  obtain ⟨a, b, -, hb, -⟩ := h g
  exact ⟨b, hb⟩

private def regularHs {s : ℝ} (hs : 0 < s) (h3 : HsLocS3Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) (g : PlaneTest) : HsLoc s :=
  ⟨regular g, mem_regular hs h3 hχ g⟩

private theorem integral_schwartz_re {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)}
    (hJ : ∀ φ x, J φ x = (φ x : ℂ)) (f : 𝓢(Plane, ℂ)) (φ : PlaneTest) :
    ((f : 𝓢'(Plane, ℂ)) (J φ)).re = ∫ x, φ x * (f x).re := by
  have hint : Integrable (fun x ↦ J φ x • f x) := by
    simpa only [SchwartzMap.smulLeftCLM_apply (J φ).hasTemperateGrowth] using
      (SchwartzMap.smulLeftCLM ℂ (J φ) f).integrable
  rw [SchwartzMap.coe_apply]
  change Complex.reCLM (∫ x, J φ x • f x) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  congr 1
  funext x
  rw [hJ]
  simp [Complex.mul_re]

private theorem exists_approximation {s : ℝ} (h1 : HsLocS1Interface) (u : HsLoc s) :
    ∃ ρ : ℕ → PlaneTest, ∃ f : ℕ → 𝓢(Plane, ℂ), ∃ b : ℕ → BS(s),
      (∀ (n : ℕ) (x : Plane), x ∈ Metric.closedBall 0 (n : ℝ) → ρ n x = 1) ∧
      (∀ n, (b n).toDistr = (f n : 𝓢'(Plane, ℂ))) ∧
      Tendsto (fun n ↦ b n - u.part (ρ n)) atTop (𝓝 0) := by
  have hcut (n : ℕ) := exists_plateau (isCompact_closedBall (0 : Plane) (n : ℝ))
  choose ρ hρ using hcut
  have hnear (n : ℕ) : ∃ (f : 𝓢(Plane, ℂ)) (b : BS(s)),
      b.toDistr = (f : 𝓢'(Plane, ℂ)) ∧ ‖b - u.part (ρ n)‖ < 1 / ((n : ℝ) + 1) := by
    obtain ⟨F, Bn, hB, ht⟩ := (h1.2.2 s).2 (u.part (ρ n))
    have he : ∀ᶠ k in atTop, dist (Bn k) (u.part (ρ n)) < 1 / ((n : ℝ) + 1) :=
      (Metric.tendsto_atTop.mp ht _ (by positivity) |> fun ⟨k, hk⟩ ↦ eventually_atTop.2 ⟨k, hk⟩)
    obtain ⟨k, hk⟩ := he.exists
    exact ⟨F k, Bn k, hB k, by simpa [dist_eq_norm] using hk⟩
  choose f b hb herr using hnear
  refine ⟨ρ, f, b, hρ, hb, ?_⟩
  apply squeeze_zero_norm (fun n ↦ (herr n).le)
  simpa [Nat.cast_succ] using (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private def cutApprox (ρ : PlaneTest) (f : 𝓢(Plane, ℂ)) : PlaneTest :=
  planeTest (fun x ↦ ρ x * (f x).re) (ρ.contDiff.mul (Complex.reCLM.contDiff.comp (f.smooth _)))
    ρ.hasCompactSupport.mul_right

private theorem eventually_support_closedBall {K : Set Plane} (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, K ⊆ Metric.closedBall 0 (n : ℝ) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge r
  exact eventually_atTop.2 ⟨N, fun n hn ↦
    hr.trans (Metric.closedBall_subset_closedBall (hN.trans (Nat.cast_le.mpr hn)))⟩

private theorem cutApprox_integral (ρ φ : PlaneTest) (f : 𝓢(Plane, ℂ))
    (hρ : ∀ x ∈ tsupport φ, ρ x = 1) :
    regular (cutApprox ρ f) φ = ∫ x, φ x * (f x).re := by
  rw [regular_apply (cutApprox ρ f).contDiff.continuous]
  apply integral_congr_ae
  filter_upwards with x
  change φ x * (ρ x * (f x).re) = _
  rw [← mul_assoc, mul_comm (φ x) (ρ x), ← plateau_mul hρ]

/-- Cut Schwartz approximants off on expanding balls while keeping each fixed window and test. -/
private theorem approximation_converges {s : ℝ} (h1 : HsLocS1Interface)
    (hs : 0 < s) (h3 : HsLocS3Interface) {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    {A : ℕ → NormedAddGroupHom BS(s) Window}
    (hA : ∀ j v i, A j v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re)
    (u : HsLoc s) :
    ∃ g : ℕ → PlaneTest, Tendsto (fun n ↦ allSamples hχ A (regularHs hs h3 hχ (g n)))
      atTop (𝓝 (allSamples hχ A u)) ∧
      ∀ φ : PlaneTest, Tendsto (fun n ↦ regular (g n) φ) atTop (𝓝 (u.1 φ)) := by
  obtain ⟨ρ, f, b, hρ, hb, ht⟩ := exists_approximation h1 u
  refine ⟨fun n ↦ cutApprox (ρ n) (f n), tendsto_pi_nhds.2 ?_, fun φ ↦ ?_⟩
  · intro j
    have hc := (A j).continuous.tendsto (0 : BS(s)) |>.comp ht
    rw [map_zero] at hc
    have he : ∀ᶠ n in atTop, A j (b n - u.part (ρ n)) =
        allSamples hχ A (regularHs hs h3 hχ (cutApprox (ρ n) (f n))) j - allSamples hχ A u j := by
      filter_upwards [eventually_support_closedBall (hasCompactSupport_cutoff hχ j)] with n hn
      have hp (i : ModeIndex) : ∀ x ∈ tsupport (modeTest hχ j i), ρ n x = 1 :=
        fun x hx ↦ hρ n x (hn (modeTest_support hχ j i hx))
      apply lp.ext
      funext i
      rw [map_sub, lp.coeFn_sub, lp.coeFn_sub]
      change A j (b n) i - A j (u.part (ρ n)) i =
        allSamples hχ A (regularHs hs h3 hχ (cutApprox (ρ n) (f n))) j i - allSamples hχ A u j i
      rw [allSamples_apply hχ hJ hA _ _ _ (modeTest hχ j i) (fun _ ↦ rfl),
        allSamples_apply hχ hJ hA _ _ _ (modeTest hχ j i) (fun _ ↦ rfl),
        hA, hA, hb, part_eval (hp i) hJ, integral_schwartz_re hJ]
      rw [regularHs, cutApprox_integral _ _ _ (hp i)]
    have hz := (hc.congr' he).add (tendsto_const_nhds (x := allSamples hχ A u j))
    simpa only [zero_add, sub_add_cancel] using hz
  · have hc := (Complex.continuous_re.comp ((h1.2.2 s).1 (J φ))).tendsto (0 : BS(s)) |>.comp ht
    have he : ∀ᶠ n in atTop, ((b n - u.part (ρ n)).toDistr (J φ)).re =
        regular (cutApprox (ρ n) (f n)) φ - u.1 φ := by
      filter_upwards [eventually_support_closedBall φ.hasCompactSupport] with n hn
      have hp : ∀ x ∈ tsupport φ, ρ n x = 1 := fun x hx ↦ hρ n x (hn hx)
      rw [BesselPotentialSpace.toDistr_sub, sub_apply, Complex.sub_re, hb, part_eval hp hJ,
        integral_schwartz_re hJ, cutApprox_integral _ _ _ hp]
    have hz := (hc.congr' he).add (tendsto_const_nhds (x := u.1 φ))
    simpa [Function.comp_def] using hz

private theorem exists_synthesis_bound {s : ℝ} (h1 : HsLocS1Interface)
    (hs : 0 < s) (h3 : HsLocS3Interface) {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    {A : ℕ → NormedAddGroupHom BS(s) Window}
    (hA : ∀ j v i, A j v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re)
    (η : PlaneTest) :
    ∃ j C, 0 < C ∧ ∀ g f : PlaneTest,
      dist ((regularHs hs h3 hχ g).part η) ((regularHs hs h3 hχ f).part η) ≤
        C * dist (allSamples hχ A (regularHs hs h3 hχ g) j)
          (allSamples hχ A (regularHs hs h3 hχ f) j) := by
  obtain ⟨j, C, hC, h⟩ := h3 s hs χ hχ η
  refine ⟨j, C, hC, fun g f ↦ ?_⟩
  obtain ⟨a, v, ha, hv, hnorm⟩ := h (g - f)
  have hre : regular (g - f : PlaneTest) = regular g - regular f :=
    regular_sub g.contDiff.continuous f.contDiff.continuous
  change IsTemperedLocalization (regular (g - f : PlaneTest)) η v.toDistr at hv
  rw [hre] at hv
  have hv' := loc_eq h1 hv (loc_sub (part_spec (regularHs hs h3 hχ g) η)
    (part_spec (regularHs hs h3 hχ f) η))
  have ha' : a = allSamples hχ A (regularHs hs h3 hχ g) j -
      allSamples hχ A (regularHs hs h3 hχ f) j := by
    apply lp.ext
    funext i
    rw [lp.coeFn_sub, Pi.sub_apply, ha,
      allSamples_apply hχ hJ hA _ _ _ (modeTest hχ j i) (fun _ ↦ rfl),
      allSamples_apply hχ hJ hA _ _ _ (modeTest hχ j i) (fun _ ↦ rfl)]
    have he := congrArg (fun w : PlaneDistribution ↦ w (modeTest hχ j i)) hre
    change regular (g - f : PlaneTest) (modeTest hχ j i) = _ at he
    rw [sub_apply, regular_apply (g - f).contDiff.continuous] at he
    change (∫ x, windowMode χ j i x * (g - f : PlaneTest) x) =
      regular g (modeTest hχ j i) - regular f (modeTest hχ j i) at he
    rw [he, mul_sub]
    rfl
  rwa [hv', ha', ← dist_eq_norm, ← dist_eq_norm] at hnorm

private theorem exists_generator_sequence {s : ℝ} (hs : 0 < s) (h3 : HsLocS3Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    {A : ℕ → NormedAddGroupHom BS(s) Window}
    (hA : ∀ j v i, A j v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re)
    (z : LocalField s χ) :
    ∃ g : ℕ → PlaneTest, Tendsto (fun n ↦ allSamples hχ A (regularHs hs h3 hχ (g n)))
      atTop (𝓝 z.1) := by
  obtain ⟨y, hy, hz⟩ := mem_closure_iff_seq_limit.mp z.2
  choose f hd hc hcoord using hy
  refine ⟨fun n ↦ planeTest (f n) (hd n) (hc n), ?_⟩
  convert hz using 1
  funext n j
  apply lp.ext
  funext i
  rw [allSamples_apply hχ hJ hA _ _ _ (modeTest hχ j i) (fun _ ↦ rfl), hcoord]
  change modeWeight s i.1 * regular (f n) (modeTest hχ j i) = _
  rw [regular_apply (hd n).continuous]
  rfl

private theorem cauchy_parts {s : ℝ} (hs : 0 < s) (h3 : HsLocS3Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) {A : ℕ → NormedAddGroupHom BS(s) Window}
    {g : ℕ → PlaneTest} {z : WindowArrays}
    (hg : Tendsto (fun n ↦ allSamples hχ A (regularHs hs h3 hχ (g n))) atTop (𝓝 z))
    (η : PlaneTest) (j : ℕ) (C : ℝ) (hC : 0 < C)
    (h : ∀ g f : PlaneTest,
      dist ((regularHs hs h3 hχ g).part η) ((regularHs hs h3 hχ f).part η) ≤
        C * dist (allSamples hχ A (regularHs hs h3 hχ g) j)
          (allSamples hχ A (regularHs hs h3 hχ f) j)) :
    CauchySeq fun n ↦ (regularHs hs h3 hχ (g n)).part η := by
  have hj := ((tendsto_pi_nhds.1 hg j).cauchySeq)
  rw [Metric.cauchySeq_iff] at hj ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hj (ε / C) (div_pos hε hC)
  refine ⟨N, fun n hn m hm ↦ (h (g n) (g m)).trans_lt ?_⟩
  rw [← lt_div_iff₀' hC]
  exact hN n hn m hm

/-- On each compact stage one plateau identifies the limit pairing on every test. -/
private theorem from_part_limits {s : ℝ} (h1 : HsLocS1Interface) (hs : 0 < s)
    (h3 : HsLocS3Interface) {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    (g : ℕ → PlaneTest) (b : PlaneTest → BS(s))
    (hb : ∀ η, Tendsto (fun n ↦ (regularHs hs h3 hχ (g n)).part η) atTop (𝓝 (b η))) :
    ∃ u : HsLoc s, (∀ η, u.part η = b η) ∧
      ∀ φ : PlaneTest, Tendsto (fun n ↦ regular (g n) φ) atTop (𝓝 (u.1 φ)) := by
  have hp (K : Compacts Plane) := exists_plateau K.isCompact
  choose ρ hρ using hp
  let ev (η : PlaneTest) (φ : PlaneTest) : ℝ := ((b η).toDistr (J φ)).re
  have hlim (η φ : PlaneTest) (hη : ∀ x ∈ tsupport φ, η x = 1) :
      Tendsto (fun n ↦ regular (g n) φ) atTop (𝓝 (ev η φ)) := by
    have he := (Complex.continuous_re.comp ((h1.2.2 s).1 (J φ))).tendsto (b η) |>.comp (hb η)
    exact he.congr fun n ↦ part_eval hη hJ (regularHs hs h3 hχ (g n))
  let val (φ : PlaneTest) : ℝ := ev (ρ ⟨tsupport φ, φ.hasCompactSupport⟩) φ
  have hval (φ : PlaneTest) : Tendsto (fun n ↦ regular (g n) φ) atTop (𝓝 (val φ)) :=
    hlim _ φ (hρ ⟨tsupport φ, φ.hasCompactSupport⟩)
  let T (K : Compacts Plane) (hK : (K : Set Plane) ⊆ (⊤ : Opens Plane)) :=
    (Complex.reCLM.comp (((b (ρ K)).toDistr).restrictScalars ℝ)).comp
      (J.comp (TestFunction.ofSupportedInCLM ℝ hK))
  have hT (K : Compacts Plane) (hK : (K : Set Plane) ⊆ (⊤ : Opens Plane)) (φ : 𝓓_{K}(Plane, ℝ)) :
      val (TestFunction.ofSupportedIn hK φ) = T K hK φ := by
    have hη : ∀ x ∈ tsupport (TestFunction.ofSupportedIn hK φ), ρ K x = 1 :=
      fun x hx ↦ hρ K x (φ.tsupport_subset hx)
    exact tendsto_nhds_unique (hval _) (hlim _ _ hη)
  let u : PlaneDistribution := TestFunction.limitCLM ℝ val T hT
  have hu (φ : PlaneTest) : u φ = val φ := rfl
  have hl (η : PlaneTest) : IsTemperedLocalization u η (b η).toDistr := by
    intro φ ηφ Φ hmul hΦ
    have hJeq : Φ = J φ := DFunLike.ext _ _ fun x ↦ (hΦ x).trans (hJ φ x).symm
    subst Φ
    apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := fun n ↦ (regular (g n) ηφ : ℂ))
    · exact (((h1.2.2 s).1 (J φ)).tendsto (b η) |>.comp (hb η)).congr fun n ↦
        part_spec (regularHs hs h3 hχ (g n)) η φ ηφ (J φ) hmul (hJ φ)
    · exact (Complex.continuous_ofReal.tendsto (u ηφ)).comp (by simpa only [hu] using hval ηφ)
  let U : HsLoc s := ⟨u, fun η ↦ ⟨b η, hl η⟩⟩
  exact ⟨U, fun η ↦ loc_eq h1 (part_spec U η) (hl η), fun φ ↦ hval φ⟩

/-- The synthesis estimate passes to the limits of two independently chosen generator sequences. -/
private theorem part_limit_bound {s : ℝ} (hs : 0 < s) (h3 : HsLocS3Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ) {A : ℕ → NormedAddGroupHom BS(s) Window}
    {g f : ℕ → PlaneTest} {z w : WindowArrays}
    (hg : Tendsto (fun n ↦ allSamples hχ A (regularHs hs h3 hχ (g n))) atTop (𝓝 z))
    (hf : Tendsto (fun n ↦ allSamples hχ A (regularHs hs h3 hχ (f n))) atTop (𝓝 w))
    (η : PlaneTest) (j : ℕ) (C : ℝ)
    (h : ∀ g f : PlaneTest,
      dist ((regularHs hs h3 hχ g).part η) ((regularHs hs h3 hχ f).part η) ≤
        C * dist (allSamples hχ A (regularHs hs h3 hχ g) j)
          (allSamples hχ A (regularHs hs h3 hχ f) j))
    {b c : BS(s)}
    (hb : Tendsto (fun n ↦ (regularHs hs h3 hχ (g n)).part η) atTop (𝓝 b))
    (hc : Tendsto (fun n ↦ (regularHs hs h3 hχ (f n)).part η) atTop (𝓝 c)) :
    dist b c ≤ C * dist (z j) (w j) :=
  le_of_tendsto_of_tendsto (hb.dist hc)
    (((tendsto_pi_nhds.1 hg j).dist (tendsto_pi_nhds.1 hf j)).const_mul C)
    (Eventually.of_forall fun n ↦ h (g n) (f n))

private theorem parts_separate {s : ℝ}
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    {u v : HsLoc s} (h : ∀ η, u.part η = v.part η) : u = v := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨ρ, hρ⟩ := exists_plateau φ.hasCompactSupport
  calc
    u.1 φ = ((u.part ρ).toDistr (J φ)).re := (part_eval hρ hJ u).symm
    _ = ((v.part ρ).toDistr (J φ)).re := by rw [h]
    _ = v.1 φ := part_eval hρ hJ v

private theorem limit_of_generators {s : ℝ} (h1 : HsLocS1Interface) (hs : 0 < s)
    (h3 : HsLocS3Interface) {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    {A : ℕ → NormedAddGroupHom BS(s) Window}
    (hA : ∀ j v i, A j v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re)
    {g : ℕ → PlaneTest} {z : WindowArrays}
    (hg : Tendsto (fun n ↦ allSamples hχ A (regularHs hs h3 hχ (g n))) atTop (𝓝 z)) :
    ∃ U : HsLoc s, (∀ η, Tendsto (fun n ↦ (regularHs hs h3 hχ (g n)).part η) atTop
        (𝓝 (U.part η))) ∧
      (∀ φ : PlaneTest, Tendsto (fun n ↦ regular (g n) φ) atTop (𝓝 (U.1 φ))) ∧
      allSamples hχ A U = z := by
  have hex (η : PlaneTest) : ∃ b, Tendsto (fun n ↦ (regularHs hs h3 hχ (g n)).part η)
      atTop (𝓝 b) := by
    obtain ⟨j, C, hC, h⟩ := exists_synthesis_bound h1 hs h3 hχ hJ hA η
    exact cauchySeq_tendsto_of_complete (cauchy_parts hs h3 hχ hg η j C hC h)
  choose b hb using hex
  obtain ⟨U, hU, hpair⟩ := from_part_limits h1 hs h3 hχ hJ g b hb
  refine ⟨U, fun η ↦ by rw [hU]; exact hb η, hpair, ?_⟩
  apply tendsto_nhds_unique _ hg
  apply tendsto_pi_nhds.2
  intro j
  exact ((A j).continuous.tendsto _).comp (by rw [hU]; exact hb _)

private theorem samples_mem_closure {s : ℝ} (hs : 0 < s) (h3 : HsLocS3Interface)
    {χ : ℕ → Plane → ℝ} (hχ : IsWindowCutoff χ)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ))
    {A : ℕ → NormedAddGroupHom BS(s) Window}
    (hA : ∀ j v i, A j v i = modeWeight s i.1 * (v.toDistr (J (modeTest hχ j i))).re)
    {u : HsLoc s} {g : ℕ → PlaneTest}
    (hg : Tendsto (fun n ↦ allSamples hχ A (regularHs hs h3 hχ (g n)))
      atTop (𝓝 (allSamples hχ A u))) :
    allSamples hχ A u ∈ closure {z : WindowArrays | ∃ f : Plane → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ∀ j i, z j i = modeWeight s i.1 * ∫ x, windowMode χ j i x * f x} := by
  refine mem_closure_iff_seq_limit.mpr ⟨_, ?_, hg⟩
  intro n
  refine ⟨g n, (g n).contDiff, (g n).hasCompactSupport, fun j i ↦ ?_⟩
  rw [allSamples_apply hχ hJ hA _ _ _ (modeTest hχ j i) (fun _ ↦ rfl)]
  change modeWeight s i.1 * regular (g n) (modeTest hχ j i) = _
  rw [regular_apply (g n).contDiff.continuous]
  rfl

private theorem window_identification {s : ℝ} (h1 : HsLocS1Interface) (hs : 0 < s)
    (h2 : HsLocS2Interface) (h3 : HsLocS3Interface) {χ : ℕ → Plane → ℝ}
    (hχ : IsWindowCutoff χ) :
    ∃ e : HsLoc s ≃ₜ LocalField s χ,
      ∀ (u : HsLoc s) (j : ℕ) (i : ModeIndex) (φ : PlaneTest),
        (∀ x, φ x = windowMode χ j i x) → (e u).coord j i = modeWeight s i.1 * u.1 φ := by
  obtain ⟨J, hJ⟩ := h1.1
  obtain ⟨A, hA⟩ := exists_sampler hs h2 hχ J hJ
  have hAppro (u : HsLoc s) := approximation_converges h1 hs h3 hχ hJ hA u
  let F (u : HsLoc s) : LocalField s χ := ⟨allSamples hχ A u, by
    obtain ⟨g, hg, -⟩ := hAppro u
    exact samples_mem_closure hs h3 hχ hJ hA hg⟩
  have hF (u : HsLoc s) : (F u).1 = allSamples hχ A u := rfl
  have hgen (z : LocalField s χ) := exists_generator_sequence hs h3 hχ hJ hA z
  choose g hg using hgen
  have hex (z : LocalField s χ) := limit_of_generators h1 hs h3 hχ hJ hA (hg z)
  choose G hG hgpair hright using hex
  have hbound (η : PlaneTest) : ∃ j C, 0 < C ∧ ∀ (z w : LocalField s χ),
      dist ((G z).part η) ((G w).part η) ≤ C * dist (z.1 j) (w.1 j) := by
    obtain ⟨j, C, hC, h⟩ := exists_synthesis_bound h1 hs h3 hχ hJ hA η
    exact ⟨j, C, hC, fun z w ↦ part_limit_bound hs h3 hχ (hg z) (hg w) η j C h
      (hG z η) (hG w η)⟩
  have hleft (u : HsLoc s) : G (F u) = u := by
    obtain ⟨f, hf, hpair⟩ := hAppro u
    obtain ⟨U, hU, hUpair, -⟩ := limit_of_generators h1 hs h3 hχ hJ hA hf
    have he : G (F u) = U := by
      apply parts_separate hJ
      intro η
      obtain ⟨j, C, -, h⟩ := exists_synthesis_bound h1 hs h3 hχ hJ hA η
      have hh := part_limit_bound hs h3 hχ (hg (F u)) hf η j C h (hG (F u) η) (hU η)
      rw [hF, dist_self, mul_zero] at hh
      exact dist_le_zero.mp hh
    rw [he]
    exact Subtype.ext (ContinuousLinearMap.ext fun φ ↦ tendsto_nhds_unique (hUpair φ) (hpair φ))
  have hcontF : Continuous F := by
    apply continuous_induced_rng.2
    change Continuous (fun u : HsLoc s ↦ (F u).1)
    simp_rw [hF]
    exact continuous_allSamples hχ A
  have hcontG : Continuous G := by
    apply continuous_induced_rng.2
    apply continuous_pi
    intro η
    obtain ⟨j, C, -, h⟩ := hbound η
    apply continuous_iff_continuousAt.2
    intro z
    apply tendsto_iff_dist_tendsto_zero.2
    apply squeeze_zero (fun _ ↦ dist_nonneg) (fun w ↦ h w z)
    have hc : Continuous (fun w : LocalField s χ ↦ w.1 j) :=
      (continuous_apply j).comp continuous_subtype_val
    simpa only [dist_self, mul_zero] using ((hc.tendsto z).dist (tendsto_const_nhds (x := z.1 j))).const_mul C
  let e : HsLoc s ≃ₜ LocalField s χ :=
    ⟨⟨F, G, hleft, fun z ↦ Subtype.ext ((hF (G z)).trans (hright z))⟩, hcontF, hcontG⟩
  refine ⟨e, fun u j i φ hφ ↦ ?_⟩
  change (F u).1 j i = _
  rw [hF]
  exact allSamples_apply hχ hJ hA u j i φ hφ

private theorem one_localization {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)}
    (hJ : ∀ φ x, J φ x = (φ x : ℂ)) (η : PlaneTest) :
    IsTemperedLocalization (regular (fun _ ↦ 1)) η (J η : 𝓢'(Plane, ℂ)) := by
  intro φ ηφ Φ hmul hΦ
  rw [SchwartzMap.coe_apply, regular_apply continuous_const]
  simp only [mul_one]
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  rw [hΦ, hJ, hmul, smul_eq_mul, Complex.ofReal_mul, mul_comm]

private def constantPart (s : ℝ) (J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)) (η : PlaneTest) : BS(s) :=
  ((J η).memSobolev : ((J η : 𝓢(Plane, ℂ)) : 𝓢'(Plane, ℂ)).MemSobolev (-s) 2).toBesselPotentialSpace

private theorem loc_smul {s : ℝ} {u : PlaneDistribution} {η : PlaneTest} {b : BS(s)}
    (hb : IsTemperedLocalization u η b.toDistr) (c : ℝ) :
    IsTemperedLocalization (c • u) η ((c : ℂ) • b).toDistr := by
  intro φ ηφ Φ hmul hΦ
  rw [BesselPotentialSpace.toDistr_smul, smul_apply, hb φ ηφ Φ hmul hΦ,
    smul_apply]
  simp only [smul_eq_mul, Complex.ofReal_mul]

private theorem constantPart_spec {s : ℝ} {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)}
    (hJ : ∀ φ x, J φ x = (φ x : ℂ)) (η : PlaneTest) :
    IsTemperedLocalization (regular (fun _ ↦ 1)) η (constantPart s J η).toDistr := by
  simpa only [constantPart, TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr] using
    one_localization hJ η

private def pinField {s : ℝ} {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)}
    (hJ : ∀ φ x, J φ x = (φ x : ℂ)) (ψ : PlaneTest) (u : HsLoc s) : HsLoc s :=
  ⟨u.1 - u.1 ψ • regular (fun _ ↦ 1), fun η ↦
    ⟨u.part η - (u.1 ψ : ℂ) • constantPart s J η,
      loc_sub (part_spec u η) (loc_smul (constantPart_spec hJ η) (u.1 ψ))⟩⟩

private theorem pinField_apply {s : ℝ} {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)}
    (hJ : ∀ φ x, J φ x = (φ x : ℂ)) (ψ : PlaneTest) (u : HsLoc s) (φ : PlaneTest) :
    (pinField hJ ψ u).1 φ = u.1 φ - u.1 ψ * ∫ x, φ x := by
  rw [pinField]
  change (u.1 - u.1 ψ • regular (fun _ ↦ 1)) φ = _
  rw [sub_apply, smul_apply, regular_apply continuous_const]
  simp

private theorem continuous_pinField {s : ℝ} (h1 : HsLocS1Interface)
    {J : PlaneTest →L[ℝ] 𝓢(Plane, ℂ)} (hJ : ∀ φ x, J φ x = (φ x : ℂ)) (ψ : PlaneTest) :
    Continuous (pinField (s := s) hJ ψ) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro η
  have he (u : HsLoc s) : (pinField hJ ψ u).part η = u.part η - (u.1 ψ : ℂ) • constantPart s J η := by
    apply loc_eq h1 (part_spec _ _)
    rw [pinField]
    exact loc_sub (part_spec u η) (loc_smul (constantPart_spec hJ η) (u.1 ψ))
  change Continuous (fun u : HsLoc s ↦ (pinField hJ ψ u).part η)
  simp_rw [he]
  exact (continuous_part η).sub ((Complex.continuous_ofReal.comp (continuous_pairing h1 ψ)).smul continuous_const)

/-- Assemble the local Sobolev identification from test, sampling and synthesis interfaces. -/
theorem sobolevPackageV2_2_of_interfaces (h1 : HsLocS1Interface) (h2 : HsLocS2Interface)
    (h3 : HsLocS3Interface) : SobolevPackageV2_2 := by
  intro s hs
  obtain ⟨J, hJ⟩ := h1.1
  refine ⟨fun u η v hv ↦ loc_eq h1 hv (part_spec u η), continuous_pairing h1,
    pinField hJ, fun ψ _ ↦ ⟨continuous_pinField h1 hJ ψ, pinField_apply hJ ψ⟩, ?_, ?_⟩
  · intro ψ ψ' _ hψ' u
    refine ⟨?_, u.1 ψ' - u.1 ψ, fun φ ↦ ?_⟩
    · apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro φ
      change (pinField hJ ψ' (pinField hJ ψ u)).1 φ = (pinField hJ ψ' u).1 φ
      simp only [pinField_apply, hψ', mul_one]
      ring
    · simp only [pinField_apply]
      ring
  · intro χ hχ
    obtain ⟨e, he⟩ := window_identification h1 hs h2 h3 hχ
    refine ⟨e, he, fun ψ _ u j i φ hφ ↦ ?_⟩
    let mode := modeTest hχ j i
    have heq : φ = modeWeight s i.1 • (mode - (∫ x, mode x) • ψ) := by
      apply DFunLike.ext
      intro x
      exact hφ x
    rw [he _ j i mode (fun _ ↦ rfl), pinField_apply, heq, map_smul, map_sub, map_smul]
    simp only [smul_eq_mul, mul_comm (u.1 ψ)]

end
end TiltedIsing.V2
