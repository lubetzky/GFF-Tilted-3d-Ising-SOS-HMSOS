-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPrecision
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.Real.Irrational

/-! # Isolation of the central winding atom -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter Set ProbabilityTheory TiltedIsing.Impl.Lozenge
open scoped ENNReal Topology Classical

noncomputable section

private def atomicMeasure {ι : Type*} (X : ι → ℝ) (w : ι → ℝ) : Measure ℝ :=
  Measure.sum fun p => ENNReal.ofReal (w p) • Measure.dirac (X p)

private theorem atomicMeasure_finite {ι : Type*} {X : ι → ℝ} {w : ι → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hs : Summable w) : IsFiniteMeasure (atomicMeasure X w) := by
  constructor
  simp [atomicMeasure, Measure.sum_apply _ MeasurableSet.univ,
    ← ENNReal.ofReal_tsum_of_nonneg hw hs]

private theorem atomicMeasure_mgf {ι : Type*} [Countable ι] {X : ι → ℝ} {w : ι → ℝ}
    (hw : ∀ p, 0 ≤ w p) (t : ℝ) :
    mgf id (atomicMeasure X w) t = ∑' p, w p * Real.exp (t * X p) := by
  unfold mgf atomicMeasure
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (hw _), id_eq, smul_eq_mul]

private theorem atomicMeasure_zero {ι : Type*} {X : ι → ℝ} {w : ι → ℝ} {o : ι}
    (hX : ∀ p, X p = 0 ↔ p = o) :
    atomicMeasure X w {0} = ENNReal.ofReal (w o) := by
  rw [atomicMeasure, Measure.sum_apply _ (measurableSet_singleton 0)]
  rw [tsum_eq_single o]
  · simp [hX o |>.2 rfl]
  · intro p hp
    have hn : X p ∉ ({0} : Set ℝ) := fun h => hp ((hX p).mp h)
    simp [Measure.smul_apply, hn]

private theorem projected_zero_eq {ι : Type*} [Countable ι] {X : ι → ℝ} {o : ι}
    (hX : ∀ p, X p = 0 ↔ p = o) {w v : ι → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hv : ∀ p, 0 ≤ v p) {d : ℝ} (hd : 0 < d)
    (hs : ∀ t ∈ Ioo (-d) d, Summable (fun p => w p * Real.exp (t * X p)) ∧
      Summable (fun p => v p * Real.exp (t * X p)))
    (heq : ∀ t ∈ Ioo (-d) d,
      (∑' p, w p * Real.exp (t * X p)) = ∑' p, v p * Real.exp (t * X p)) :
    w o = v o := by
  have h0 : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd, hd⟩
  have h_integrable {a : ι → ℝ} (ha : ∀ p, 0 ≤ a p) {t : ℝ}
      (ht : Summable (fun p => a p * Real.exp (t * X p))) :
      t ∈ integrableExpSet id (atomicMeasure X a) := by
    apply integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (ha _), id_eq, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)] using ht
  have h_interior {a : ι → ℝ} (ha : ∀ p, 0 ≤ a p)
      (ht : ∀ t ∈ Ioo (-d) d, Summable (fun p => a p * Real.exp (t * X p))) :
      Ioo (-d) d ⊆ interior (integrableExpSet id (atomicMeasure X a)) :=
    interior_maximal (fun t ht' => h_integrable ha (ht t ht')) isOpen_Ioo
  let strip : Set ℂ := Complex.reCLM ⁻¹' Ioo (-d) d
  have hanalytic {a : ι → ℝ} (ha : ∀ p, 0 ≤ a p)
      (ht : ∀ t ∈ Ioo (-d) d, Summable (fun p => a p * Real.exp (t * X p))) :
      AnalyticOnNhd ℂ (complexMGF id (atomicMeasure X a)) strip :=
    fun z hz => analyticAt_complexMGF (h_interior ha ht hz)
  have hstrip : IsPreconnected strip :=
    ((convex_Ioo (-d) d).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hzero : (0 : ℂ) ∈ strip := by simpa [strip] using h0
  have hfrequent : ∃ᶠ z in 𝓝[≠] (0 : ℂ),
      complexMGF id (atomicMeasure X w) z = complexMGF id (atomicMeasure X v) z := by
    have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa only [Complex.ofReal_zero] using
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    apply htend.frequently
    apply Filter.Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h0)] with t ht
    rw [complexMGF_ofReal, complexMGF_ofReal, atomicMeasure_mgf hw, atomicMeasure_mgf hv, heq t ht]
  have heq_complex :=
    (hanalytic hw fun t ht => (hs t ht).1).eqOn_of_preconnected_of_frequently_eq
      (hanalytic hv fun t ht => (hs t ht).2) hstrip hzero hfrequent
  have := atomicMeasure_finite (X := X) hw (by simpa using (hs 0 h0).1)
  have := atomicMeasure_finite (X := X) hv (by simpa using (hs 0 h0).2)
  have hmeas : atomicMeasure X w = atomicMeasure X v := by
    apply Measure.ext_of_charFun
    funext t
    rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
    apply heq_complex
    simpa [strip, Complex.mul_re] using h0
  have hm := congrArg (fun μ : Measure ℝ => μ {0}) hmeas
  rw [atomicMeasure_zero hX, atomicMeasure_zero hX] at hm
  simpa [ENNReal.toReal_ofReal (hw o), ENNReal.toReal_ofReal (hv o)] using
    congrArg ENNReal.toReal hm

/-- Two sequences of lattice masses with a common summable exponential envelope
cannot have different limiting central atoms and the same limiting real Laplace
transforms. The projection need only isolate the origin. -/
private theorem centralAtom_of_projectedLaplace {ι : Type*} [Countable ι]
    (X : ι → ℝ) (o : ι) (hX : ∀ p, X p = 0 ↔ p = o)
    (w v : ℕ → ι → ℝ) (env : ι → ℝ) {d : ℝ} (hd : 0 < d)
    (hw : ∀ n p, w n p ∈ Icc 0 (env p)) (hv : ∀ n p, v n p ∈ Icc 0 (env p))
    (hEnv : ∀ t ∈ Ioo (-d) d, Summable (fun p => env p * Real.exp (t * X p)))
    (hLaplace : ∀ t ∈ Ioo (-d) d,
      Tendsto (fun n => (∑' p, w n p * Real.exp (t * X p)) -
        (∑' p, v n p * Real.exp (t * X p))) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hmass : ∀ n, c ≤ v n o - w n o) : False := by
  let S : Set (ι → ℝ) := univ.pi (fun p => Icc 0 (env p))
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨⟨a, b⟩, hab, φ, hφ, hlim⟩ :=
    (hS.prod hS).tendsto_subseq (x := fun n => (w n, v n))
      (fun n => ⟨fun p _ => hw n p, fun p _ => hv n p⟩)
  have ha : ∀ p, a p ∈ Icc 0 (env p) := fun p => hab.1 p (mem_univ p)
  have hb : ∀ p, b p ∈ Icc 0 (env p) := fun p => hab.2 p (mem_univ p)
  have hl : Tendsto (fun n => (w (φ n), v (φ n))) atTop (𝓝 (a, b)) := hlim
  have hlimw' : Tendsto (fun n => w (φ n)) atTop (𝓝 a) := by
    simpa only [Function.comp_def] using (continuous_fst.tendsto (a, b)).comp hl
  have hlimv' : Tendsto (fun n => v (φ n)) atTop (𝓝 b) := by
    simpa only [Function.comp_def] using (continuous_snd.tendsto (a, b)).comp hl
  have hlimw (p : ι) : Tendsto (fun n => w (φ n) p) atTop (𝓝 (a p)) :=
    tendsto_pi_nhds.mp hlimw' p
  have hlimv (p : ι) : Tendsto (fun n => v (φ n) p) atTop (𝓝 (b p)) :=
    tendsto_pi_nhds.mp hlimv' p
  have htsum (u : ℕ → ι → ℝ) (l : ι → ℝ) (hu : ∀ n p, u n p ∈ Icc 0 (env p))
      (hl : ∀ p, Tendsto (fun n => u (φ n) p) atTop (𝓝 (l p))) {t : ℝ}
      (ht : t ∈ Ioo (-d) d) :
      Tendsto (fun n => ∑' p, u (φ n) p * Real.exp (t * X p)) atTop
        (𝓝 (∑' p, l p * Real.exp (t * X p))) := by
    apply tendsto_tsum_of_dominated_convergence (hEnv t ht)
      (fun p => (hl p).mul_const (Real.exp (t * X p)))
    exact .of_forall fun n p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu (φ n) p).1 (Real.exp_nonneg _))]
      gcongr
      exact (hu (φ n) p).2
  have hsum (l : ι → ℝ) (hl : ∀ p, l p ∈ Icc 0 (env p)) (t : ℝ) (ht : t ∈ Ioo (-d) d) :
      Summable (fun p => l p * Real.exp (t * X p)) :=
    (hEnv t ht).of_nonneg_of_le (fun p => mul_nonneg (hl p).1 (Real.exp_nonneg _))
      (fun p => mul_le_mul_of_nonneg_right (hl p).2 (Real.exp_nonneg _))
  have hzero : a o = b o := projected_zero_eq hX (fun p => (ha p).1) (fun p => (hb p).1)
    hd (fun t ht => ⟨hsum a ha t ht, hsum b hb t ht⟩) (fun t ht => by
      apply sub_eq_zero.mp
      exact tendsto_nhds_unique ((htsum w a hw hlimw ht).sub (htsum v b hv hlimv ht))
        ((hLaplace t ht).comp hφ.tendsto_atTop))
  have hle : c ≤ b o - a o :=
    ge_of_tendsto' ((hlimv o).sub (hlimw o)) (fun n => hmass (φ n))
  linarith

private def latticeSize (p : HexCoord) : ℝ := |(p.1 : ℝ)| + |(p.2 : ℝ)|

private def latticeTilt (t : ℝ × ℝ) (p : HexCoord) : ℝ := t.1 * p.1 + t.2 * p.2

private theorem latticeSize_nonneg (p : HexCoord) : 0 ≤ latticeSize p := by
  unfold latticeSize
  positivity

private theorem latticeTilt_le {a : ℝ} {t : ℝ × ℝ} (ht : ‖t‖ ≤ a) (p : HexCoord) :
    latticeTilt t p ≤ a * latticeSize p := by
  obtain ⟨ht₁, ht₂⟩ := norm_prod_le_iff.mp ht
  simp only [Real.norm_eq_abs] at ht₁ ht₂
  unfold latticeTilt latticeSize
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ |t.1 * (p.1 : ℝ)| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ht₁ (abs_nonneg _)
  · calc
      _ ≤ |t.2 * (p.2 : ℝ)| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right ht₂ (abs_nonneg _)

private theorem latticeTilt_attain (a : ℝ) (ha : 0 ≤ a) (p : HexCoord) :
    ∃ t : ℝ × ℝ, ‖t‖ ≤ a ∧ latticeTilt t p = a * latticeSize p := by
  have hs (z : ℤ) :
      ‖(if 0 ≤ z then a else -a)‖ ≤ a ∧
        (if 0 ≤ z then a else -a) * (z : ℝ) = a * |(z : ℝ)| := by
    split_ifs with h
    · simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg (Int.cast_nonneg h)]
    · have hz : (z : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_not_ge h)
      simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonpos hz]
  let t : ℝ × ℝ := (if 0 ≤ p.1 then a else -a, if 0 ≤ p.2 then a else -a)
  refine ⟨t, norm_prod_le_iff.mpr ⟨(hs p.1).1, (hs p.2).1⟩, ?_⟩
  dsimp [t, latticeTilt, latticeSize]
  rw [mul_add, (hs p.1).2, (hs p.2).2]

private theorem summable_latticeExp {a : ℝ} (ha : 0 < a) :
    Summable (fun p : HexCoord => Real.exp (-a * latticeSize p)) := by
  have h1 : Summable (fun z : ℤ => Real.exp (-a * |(z : ℝ)|)) := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have hn : Summable (fun n : ℕ => Real.exp ((n : ℝ) * -a)) :=
      Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)
    constructor
    · simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm] using hn
    · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm] using hn
  simpa only [latticeSize, mul_add, Real.exp_add] using
    h1.mul_of_nonneg h1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)

private theorem latticeSize_le_sq (p : HexCoord) :
    latticeSize p ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  have hz (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
    by_cases h : z = 0
    · simp [h]
    have hi : (1 : ℤ) ≤ |z| := Int.add_one_le_iff.mpr (abs_pos.mpr h)
    have hr : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hi
    calc
      _ ≤ |(z : ℝ)| * |(z : ℝ)| := le_mul_of_one_le_right (abs_nonneg _) hr
      _ = (z : ℝ) ^ 2 := by rw [abs_mul_abs_self, sq]
  exact add_le_add (hz p.1) (hz p.2)

private def originProjection (p : HexCoord) : ℝ := latticeTilt (1, Real.sqrt 2) p

private theorem originProjection_zero (p : HexCoord) : originProjection p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    change 1 * (p.1 : ℝ) + Real.sqrt 2 * (p.2 : ℝ) = 0 at hp
    have h₂ : p.2 = 0 := by
      by_contra h
      have h' : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
      apply irrational_sqrt_two.ne_rational (-p.1) p.2
      rw [Int.cast_neg, eq_div_iff h']
      linarith
    have h₁ : p.1 = 0 := by simpa [h₂] using hp
    exact Prod.ext h₁ h₂
  · rintro rfl
    simp [originProjection, latticeTilt]

private theorem projectionTilt_norm_le {a t : ℝ} (ha : 0 < a)
    (ht : t ∈ Ioo (-(a / 4)) (a / 4)) : ‖(t, t * Real.sqrt 2)‖ ≤ a / 2 := by
  have habs : |t| ≤ a / 4 := (abs_lt.mpr ht).le
  have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).2 (by norm_num)
  apply norm_prod_le_iff.mpr
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨habs.trans (by linarith), (mul_le_mul habs hs (Real.sqrt_nonneg _) (by positivity)).trans
    (by ring_nf; rfl)⟩

private theorem originProjection_tilt (t : ℝ) (p : HexCoord) :
    t * originProjection p = latticeTilt (t, t * Real.sqrt 2) p := by
  unfold originProjection latticeTilt
  ring

open scoped BigOperators Matrix

local instance freeSectorAtomMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

private theorem exists_centeredIndex {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {counts : Fin 3 → ℕ}
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (hρ : ∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T)
    (M : RGTorusPerfectEdgeMatching T) :
    ∃ p : HexCoord, realHex p =
      freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) - freeSectorCenter T ρ := by
  rw [freeSectorHomologyStatement.2.2 T counts ρ hρ]
  obtain ⟨target, rfl⟩ := hk
  obtain ⟨p, hp⟩ := freeSectorHomologyStatement.1 T M
  obtain ⟨q, hq⟩ := freeSectorHomologyStatement.1 T target
  exact ⟨p - q, by rw [hp, hq]; simp [realHex]⟩

private def centeredMass {T : RGTorusShape} (ρ : OpenDensitySimplex)
    {counts : Fin 3 → ℕ}
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (hρ : ∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T)
    (p : HexCoord) : ℝ :=
  ∑ M : RGTorusPerfectEdgeMatching T,
    if (exists_centeredIndex hk hρ M).choose = p then
      (freeSectorMatchingLaw ρ T (hk.elim fun M _ => ⟨M⟩) M).toReal else 0

private theorem centeredMass_nonneg {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {counts : Fin 3 → ℕ} {hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = counts}
    {hρ : ∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T} (p : HexCoord) :
    0 ≤ centeredMass ρ hk hρ p := by
  exact Finset.sum_nonneg fun M _ => by split_ifs <;> positivity

private theorem centeredMass_zero {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {counts : Fin 3 → ℕ}
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (hρ : ∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) :
    centeredMass ρ hk hρ 0 =
      coefficientRgPMFEventMass (freeSectorMatchingLaw ρ T (hk.elim fun M _ => ⟨M⟩))
        (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) := by
  let P := freeSectorMatchingLaw ρ T (hk.elim fun M _ => ⟨M⟩)
  unfold centeredMass coefficientRgPMFEventMass
  rw [ENNReal.toReal_sum (fun M _ => by
    change (if _ then P M else 0) ≠ ∞
    split_ifs
    · exact P.apply_ne_top M
    · exact ENNReal.zero_ne_top)]
  apply Finset.sum_congr rfl
  intro M _
  have hequiv : (exists_centeredIndex hk hρ M).choose = 0 ↔
      rgTorusPerfectMatchingOrientationCounts M = counts := by
    let p := (exists_centeredIndex hk hρ M).choose
    have heq : realHex p = _ := (exists_centeredIndex hk hρ M).choose_spec
    obtain ⟨target, htarget⟩ := hk
    have htargetρ (i : Fin 3) :
        ρ.1 i = (rgTorusPerfectMatchingOrientationCounts target i.rev : ℝ) /
          freeSectorVolume T := by rw [htarget]; exact hρ i
    have hsq := freeSectorCounts_eq_iff_centeredSquare M target ρ htargetρ
    change _ ↔ |(freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) -
        freeSectorCenter T ρ).1| < 1 / 2 ∧
      |(freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) -
        freeSectorCenter T ρ).2| < 1 / 2 at hsq
    rw [← heq] at hsq
    have hz (x : ℤ) (hx : |(x : ℝ)| < 1 / 2) : x = 0 := by
      by_contra hn
      have hi : (1 : ℤ) ≤ |x| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
      have hr : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hi
      linarith
    change p = 0 ↔ _
    constructor
    · intro hp
      exact (hsq.mpr (by simp [hp, realHex])).trans htarget
    · intro hM
      obtain ⟨hp₁, hp₂⟩ := hsq.mp (hM.trans htarget.symm)
      exact Prod.ext (hz p.1 hp₁) (hz p.2 hp₂)
  change (if (exists_centeredIndex hk hρ M).choose = 0 then (P M).toReal else 0) =
    (if rgTorusPerfectMatchingOrientationCounts M = counts then P M else 0).toReal
  by_cases hp : (exists_centeredIndex hk hρ M).choose = 0
  · rw [ite_eq_left hp, ite_eq_left (hequiv.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hequiv.mpr h)), ENNReal.toReal_zero]

private theorem centeredMass_laplace {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {counts : Fin 3 → ℕ}
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (hρ : ∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) (t : ℝ × ℝ) :
    HasSum (fun p => centeredMass ρ hk hρ p * Real.exp (latticeTilt t p))
      (freeSectorCenteredLaplace T ρ (hk.elim fun M _ => ⟨M⟩) t) := by
  unfold centeredMass freeSectorCenteredLaplace
  simp_rw [Finset.sum_mul]
  apply hasSum_sum
  intro M _
  let p := (exists_centeredIndex hk hρ M).choose
  have hp := (exists_centeredIndex hk hρ M).choose_spec
  change realHex p = _ at hp
  let m := (freeSectorMatchingLaw ρ T (hk.elim fun M _ => ⟨M⟩) M).toReal
  have htilt : t.1 * (freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) -
      freeSectorCenter T ρ).1 + t.2 * (freeSectorHomology T
      (rgTorusPerfectMatchingOrientationCounts M) - freeSectorCenter T ρ).2 = latticeTilt t p := by
    rw [← hp]
    rfl
  change HasSum (fun q => (if p = q then m else 0) * Real.exp (latticeTilt t q)) (m * _)
  rw [htilt]
  convert hasSum_ite_eq p (m * Real.exp (latticeTilt t p)) using 1
  funext q
  by_cases hq : q = p
  · simp [hq]
  · simp [hq, Ne.symm hq]

private def gaussianKernel (T : RGTorusShape) (ρ : OpenDensitySimplex) (p : HexCoord) : ℝ :=
  let x : Fin 2 → ℝ := ![(p.1 : ℝ), (p.2 : ℝ)]
  Real.exp (-(x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x)) / 2)

private def gaussianMass (T : RGTorusShape) (ρ : OpenDensitySimplex) (p : HexCoord) : ℝ :=
  gaussianKernel T ρ p / (∑' q, gaussianKernel T ρ q)

private theorem gaussianKernel_zero (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    gaussianKernel T ρ 0 = 1 := by
  simp [gaussianKernel, dotProduct, Fin.sum_univ_two]

private theorem gaussianKernel_tilt_bound {T : RGTorusShape} {ρ : OpenDensitySimplex}
    {c a : ℝ} (hprec : ∀ x : Fin 2 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x))
    (ha : 0 < a) (hac : a ≤ c / 4) {t : ℝ × ℝ} (ht : ‖t‖ ≤ a) (p : HexCoord) :
    gaussianKernel T ρ p * Real.exp (latticeTilt t p) ≤ Real.exp (-a * latticeSize p) := by
  have h := hprec ![(p.1 : ℝ), (p.2 : ℝ)]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hsize := latticeSize_le_sq p
  have hs := latticeSize_nonneg p
  have htilt := latticeTilt_le ht p
  unfold gaussianKernel
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -(c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) / 2 + a * latticeSize p := by
      rw [sq, sq]
      linarith
    _ ≤ -a * latticeSize p := by
      have hc : 0 ≤ c := by linarith
      have h₁ := mul_le_mul_of_nonneg_left hsize hc
      have h₂ := mul_le_mul_of_nonneg_right hac hs
      linarith

private theorem gaussianMass_laplace (T : RGTorusShape) (ρ : OpenDensitySimplex) (t : ℝ × ℝ) :
    (∑' p, gaussianMass T ρ p * Real.exp (latticeTilt t p)) =
      freeSectorGaussianLaplace T ρ t := by
  unfold freeSectorGaussianLaplace
  simp only [gaussianMass, gaussianKernel, div_mul_eq_mul_div, tsum_div_const, latticeTilt,
    ← Real.exp_add]
  congr 1
  apply tsum_congr
  intro p
  congr 1
  ring

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`], with the remaining Laplace-transform
obligation from the proof of Lemma 5.41 [`lem:free-central-sector`]. The constants are chosen for the prescribed
compact density set and shape bound before the scale, torus and counts.
The conclusion is the mass of the prescribed count fiber under the
density-matched free law. The real Laplace limit is identified on a scalar
projection that maps only the origin of the period lattice to zero. -/
theorem freeCentralSectorMassStatement_of_inputs (inputs : FreeCentralSectorProofInputs) :
    FreeCentralSectorMassStatement := by
  intro K hK R
  obtain ⟨c, _, hc, _, hprec⟩ := freeSectorPrecisionStatement K hK R
  obtain ⟨r, hr, hlap⟩ := inputs.laplace K hK R
  let a := min r (c / 4)
  have ha : 0 < a := lt_min hr (by positivity)
  have har : a ≤ r := min_le_left _ _
  have hac : a ≤ c / 4 := min_le_right _ _
  let env : HexCoord → ℝ := fun p => Real.exp (-a * latticeSize p)
  have hs : Summable env := summable_latticeExp ha
  let S : ℝ := ∑' p, env p
  have hS : 1 ≤ S := by
    simpa [S, env, latticeSize, show (0 : HexCoord).1 = 0 from rfl,
      show (0 : HexCoord).2 = 0 from rfl] using
      hs.le_tsum (0 : HexCoord) (fun p _ => Real.exp_nonneg _)
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hb (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ R) (ρ : OpenDensitySimplex)
      (hρ : ρ ∈ K) :
      (∀ t : ℝ × ℝ, ‖t‖ ≤ a → freeSectorGaussianLaplace T ρ t ≤ S) ∧
      (∀ p, gaussianMass T ρ p ∈ Icc 0 (env p)) ∧ 1 / S ≤ gaussianMass T ρ 0 := by
    have h {t : ℝ × ℝ} (ht : ‖t‖ ≤ a) (p : HexCoord) :=
      gaussianKernel_tilt_bound (fun x => (hprec T hT ρ hρ x).1) ha hac ht p
    have h0 : ‖(0 : ℝ × ℝ)‖ ≤ a := by simpa using ha.le
    have hg : ∀ p, gaussianKernel T ρ p ≤ env p := by
      intro p
      simpa [env, latticeTilt] using h h0 p
    have hsg : Summable (gaussianKernel T ρ) :=
      hs.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hg
    have hD : 1 ≤ ∑' p, gaussianKernel T ρ p := by
      simpa only [gaussianKernel_zero] using
        hsg.le_tsum (0 : HexCoord) (fun p _ => Real.exp_nonneg _)
    have hDpos : 0 < ∑' p, gaussianKernel T ρ p := zero_lt_one.trans_le hD
    have hm (t : ℝ × ℝ) (ht : ‖t‖ ≤ a) (p : HexCoord) :
        gaussianMass T ρ p * Real.exp (latticeTilt t p) ∈ Icc 0 (env p) := by
      rw [gaussianMass, div_mul_eq_mul_div]
      have hnonneg : 0 ≤ gaussianKernel T ρ p * Real.exp (latticeTilt t p) :=
        mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
      exact ⟨div_nonneg hnonneg hDpos.le, (div_le_self hnonneg hD).trans (h ht p)⟩
    refine ⟨fun t ht => ?_, fun p => ?_, ?_⟩
    · rw [← gaussianMass_laplace]
      have ht' := hs.of_nonneg_of_le (fun p => (hm t ht p).1) fun p => (hm t ht p).2
      exact ht'.tsum_le_tsum (fun p => (hm t ht p).2) hs
    · simpa [latticeTilt] using hm 0 h0 p
    · rw [gaussianMass, gaussianKernel_zero]
      exact one_div_le_one_div_of_le hDpos (hsg.tsum_le_tsum hg hs)
  obtain ⟨N₁, hN₁⟩ := hlap 1 zero_lt_one
  refine ⟨1 / (2 * S), by positivity, ?_⟩
  by_contra! h
  have hbad (n : ℕ) := h (n + N₁)
  choose N hN T hscale hshape counts hk ρ hρ hmatched hmass using hbad
  have hlarge (n : ℕ) : n + N₁ ≤ ((T n).scale : ℕ) := (hN n).trans_eq (hscale n).symm
  let w (n : ℕ) := centeredMass (ρ n) (hk n) (hmatched n)
  let v (n : ℕ) := gaussianMass (T n) (ρ n)
  have hw (n : ℕ) (p : HexCoord) : w n p ∈ Icc 0 ((S + 1) * env p) := by
    refine ⟨centeredMass_nonneg p, ?_⟩
    obtain ⟨t, ht, htp⟩ := latticeTilt_attain a ha.le p
    have hl := hN₁ (T n) (Nat.le_add_left N₁ n |>.trans (hlarge n)) (hshape n)
      (counts n) (hk n) (ρ n) (hρ n) (hmatched n) t (ht.trans har)
    have hgauss := (hb (T n) (hshape n) (ρ n) (hρ n)).1 t ht
    have hsum := centeredMass_laplace (hk n) (hmatched n) t
    have hp := hsum.summable.le_tsum p
      (fun q _ => mul_nonneg (centeredMass_nonneg q) (Real.exp_nonneg _))
    rw [hsum.tsum_eq, htp] at hp
    have hwe : w n p * Real.exp (a * latticeSize p) ≤ S + 1 :=
      hp.trans (by linarith [(abs_le.mp hl).2])
    have hmul := mul_le_mul_of_nonneg_right hwe (Real.exp_nonneg (-a * latticeSize p))
    rwa [mul_assoc, ← Real.exp_add, show a * latticeSize p + -a * latticeSize p = 0 by ring,
      Real.exp_zero, mul_one] at hmul
  have hv (n : ℕ) (p : HexCoord) : v n p ∈ Icc 0 ((S + 1) * env p) := by
    have hm := (hb (T n) (hshape n) (ρ n) (hρ n)).2.1 p
    refine ⟨hm.1, hm.2.trans ?_⟩
    exact le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith)
  refine centralAtom_of_projectedLaplace originProjection 0 originProjection_zero w v
    (fun p => (S + 1) * env p) (show 0 < a / 4 by positivity) hw hv ?_ ?_
    (c := 1 / (2 * S)) (by positivity) ?_
  · intro t ht
    apply ((summable_latticeExp (show 0 < a / 2 by positivity)).mul_left (S + 1)).of_nonneg_of_le
    · intro p
      dsimp [env]
      positivity
    · intro p
      dsimp [env]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [originProjection_tilt]
      linarith [latticeTilt_le (projectionTilt_norm_le ha ht) p]
  · intro t ht
    let s : ℝ × ℝ := (t, t * Real.sqrt 2)
    have hst : ‖s‖ ≤ a := (projectionTilt_norm_le ha ht).trans (by linarith)
    have htilt (p : HexCoord) : t * originProjection p = latticeTilt s p :=
      originProjection_tilt t p
    simp_rw [htilt]
    have hsum (n : ℕ) := (centeredMass_laplace (hk n) (hmatched n) s).tsum_eq
    have hrewrite (n : ℕ) :
        (∑' p, w n p * Real.exp (latticeTilt s p)) -
          (∑' p, v n p * Real.exp (latticeTilt s p)) =
        freeSectorCenteredLaplace (T n) (ρ n) ((hk n).elim fun M _ => ⟨M⟩) s -
          freeSectorGaussianLaplace (T n) (ρ n) s := by
      dsimp only [w, v]
      rw [hsum n, gaussianMass_laplace]
    simp_rw [hrewrite]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hlap (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hscale' : N₀ ≤ ((T n).scale : ℕ) :=
      (hn.trans (Nat.le_add_right _ _)).trans (hlarge n)
    rw [Real.dist_eq, sub_zero]
    exact (hN₀ (T n) hscale' (hshape n) (counts n) (hk n) (ρ n) (hρ n) (hmatched n)
      s (hst.trans har)).trans_lt (by linarith)
  · intro n
    have hv0 := (hb (T n) (hshape n) (ρ n) (hρ n)).2.2
    have hw0 : w n 0 < 1 / (2 * S) := by
      dsimp only [w]
      rw [centeredMass_zero]
      exact hmass n
    have htwo : 1 / S = 2 * (1 / (2 * S)) := by field_simp
    change 1 / (2 * S) ≤ gaussianMass (T n) (ρ n) 0 - w n 0
    linarith

end

end TiltedIsing.Impl.RG

end
