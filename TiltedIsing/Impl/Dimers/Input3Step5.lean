-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Variance

import Mathlib.Tactic

/-!
# Step (5): convergence of the free torus pattern masses

The free torus mass of a pattern cylinder converges along the full sequence of sides to the real
part of its determinantal value (`tendsto_freePatternMass`). The proof is the following variance argument:

* the finite variance inequality `sq_sub_le_three_mul_variance` (`Input3Variance`), applied to the
 indicators of `m` translates of the pattern set, whose `P`-masses coincide by translation
 invariance of the finite law (`sum_squareTorusPatternSet_translate`, from
 `freeSquareTorusPMF_toReal_translate`), gives
 `|P_N(C) - ℓ|^2 ≤ 3 E_{Q_N} (A - ℓ)^2` for `A` the average of the `m` indicators;
* as `N → ∞` the `Q`-masses of the pattern sets and of the pairwise intersections of the translates
 converge (step (3), `tendsto_reweightedPatternMass`, and the pattern-set algebra of
 `squareTorusPatternSet_append`), to `ℓ` and to the pair value of the translation difference;
* as the translations leave every finite set the pair value tends to `ℓ^2` (step (4),
 `tendsto_squareTorusPairValue_re`), whence the limit of the right-hand side is at most
 `3 (ℓ - ℓ^2) / m`, which is small for `m` large.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- A torus matching lies in the pattern set exactly when its plane lift has orientation `o i`
at the black vertex `b i`. -/
theorem mem_squareTorusPatternSet_iff (n : ℕ) {k : ℕ} (b : Fin k → HexCoord) (o : Fin k → Fin 3)
    (M : SquareTorusOrientationMatching n) :
    M ∈ squareTorusPatternSet n b o ↔
      ∀ i, (squareTorusPlaneLift n M).val (blackVertex (b i)) = o i := by
  simp only [squareTorusPatternSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun i => ?_
  rw [squareTorusPlaneLift_black, squareTorusOrientationMatchingPerm_apply_eq_iff,
    squareTorusBlackRow_eq_reflected, Equiv.symm_apply_apply]

/-- Translating a torus matching by the class of `t` translates the plane lift by `t`. -/
theorem squareTorusPlaneLift_translate (n : ℕ) (t p : HexCoord) (M : SquareTorusOrientationMatching n) :
    (squareTorusPlaneLift n (squareTorusTranslateMatching n (QuotientAddGroup.mk t) M)).val
        (blackVertex p) =
      (squareTorusPlaneLift n M).val (blackVertex (p - t)) := by
  rw [squareTorusPlaneLift_black, squareTorusPlaneLift_black]
  change M.val (QuotientAddGroup.mk p - QuotientAddGroup.mk t, true) =
    M.val (QuotientAddGroup.mk (p - t), true)
  rw [QuotientAddGroup.mk_sub]

/-- **Translation invariance of the pattern mass.** The free torus mass of the pattern set of a
translated pattern equals that of the pattern. -/
theorem sum_squareTorusPatternSet_translate (n : ℕ) (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) (t : HexCoord) :
    ∑ M ∈ squareTorusPatternSet n (fun i => b i + t) o, (freeSquareTorusPMF n w M).toReal =
      ∑ M ∈ squareTorusPatternSet n b o, (freeSquareTorusPMF n w M).toReal := by
  symm
  refine Finset.sum_equiv (squareTorusTranslateEquiv n (QuotientAddGroup.mk t)) (fun M => ?_)
    (fun M _ => (freeSquareTorusPMF_toReal_translate n w _ M).symm)
  rw [mem_squareTorusPatternSet_iff, mem_squareTorusPatternSet_iff]
  refine forall_congr' fun i => ?_
  change _ = _ ↔ (squareTorusPlaneLift n (squareTorusTranslateMatching n (QuotientAddGroup.mk t) M)).val
    (blackVertex (b i + t)) = o i
  rw [squareTorusPlaneLift_translate, add_sub_cancel_right]

/-! ### The variance inequality for translated patterns -/

theorem sum_mul_ite_mem {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (R : Ω → ℝ) (E : Finset Ω) :
    ∑ ω, R ω * (if ω ∈ E then (1 : ℝ) else 0) = ∑ ω ∈ E, R ω := by
  simp [mul_ite, Finset.sum_ite_mem]

theorem sum_mul_ite_mem_mul {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (R : Ω → ℝ)
    (E E' : Finset Ω) :
    ∑ ω, R ω * ((if ω ∈ E then (1 : ℝ) else 0) * (if ω ∈ E' then (1 : ℝ) else 0)) =
      ∑ ω ∈ E ∩ E', R ω := by
  have : ∀ ω, R ω * ((if ω ∈ E then (1 : ℝ) else 0) * (if ω ∈ E' then (1 : ℝ) else 0)) =
      R ω * (if ω ∈ E ∩ E' then (1 : ℝ) else 0) := by
    intro ω
    by_cases h : ω ∈ E <;> by_cases h' : ω ∈ E' <;> simp [h, h']
  simp only [this]
  exact sum_mul_ite_mem R (E ∩ E')

/-- **Variance inequality for translated patterns.** For every `n`, every number `m ≥ 1` of
translations `t j`, and every real `ℓ`, the squared deviation of the free torus mass of the pattern
from `ℓ` is at most three times the `Q`-variance of the average of the indicators of the translated
pattern sets, expanded in `Q`-masses of the pattern sets and of their pairwise intersections. -/
theorem squareTorusFreePatternMass_sub_sq_le (n : ℕ) (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) {m : ℕ} (hm : 0 < m) (t : Fin m → HexCoord)
    (ℓ : ℝ) :
    (∑ M ∈ squareTorusPatternSet n b o, (freeSquareTorusPMF n w M).toReal - ℓ) ^ 2 ≤
      3 * ((1 / (m : ℝ) ^ 2) * ∑ j, ∑ j',
          ∑ M ∈ squareTorusPatternSet n (fun i => b i + t j) o ∩
            squareTorusPatternSet n (fun i => b i + t j') o,
              squareTorusReweightedProb n w (squareTorusBadSeam w n) M -
        (2 * ℓ / m) * ∑ j, ∑ M ∈ squareTorusPatternSet n (fun i => b i + t j) o,
              squareTorusReweightedProb n w (squareTorusBadSeam w n) M + ℓ ^ 2) := by
  classical
  have h := sq_sub_le_three_mul_variance
    (fun M : SquareTorusOrientationMatching n => (freeSquareTorusPMF n w M).toReal)
    (fun M : SquareTorusOrientationMatching n =>
      squareTorusReweightedProb n w (squareTorusBadSeam w n) M)
    (sum_freeSquareTorusPMF_toReal n w) (freeSquareTorusPMF_toReal_nonneg n w)
    (sum_squareTorusReweightedProb n w _)
    (freeSquareTorusPMF_toReal_le_three_mul_reweightedProb n w _) hm
    (fun j M => if M ∈ squareTorusPatternSet n (fun i => b i + t j) o then (1 : ℝ) else 0)
    (∑ M ∈ squareTorusPatternSet n b o, (freeSquareTorusPMF n w M).toReal) ℓ
    (fun j => by
      rw [sum_mul_ite_mem, sum_squareTorusPatternSet_translate])
  simpa only [sum_mul_ite_mem, sum_mul_ite_mem_mul] using h

/-! ### Limits of the `Q`-masses -/

/-- The determinantal value of the pattern `(b, o)`, with the white endpoints `b i + offset (o i)`. -/
noncomputable def squareTorusPatternValue (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) : ℂ :=
  squareTorusPatternDeterminant w b (fun i => b i + honeycombOffset (o i))

/-- **Step (3) in real form.** The `Q`-mass of the pattern set of an injective pattern converges to
the real part of its determinantal value, which is real. -/
theorem tendsto_reweightedPatternMass (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) (hb : Function.Injective b) :
    (squareTorusPatternValue w b o).im = 0 ∧
      Tendsto (fun n : ℕ => ∑ M ∈ squareTorusPatternSet n b o,
        squareTorusReweightedProb n w (squareTorusBadSeam w n) M) atTop
        (𝓝 (squareTorusPatternValue w b o).re) := by
  have h := reweightedPatternLimit_holds w k b _ o hb (fun i => rfl)
  have hre := (Complex.continuous_re.tendsto _).comp h
  have him := (Complex.continuous_im.tendsto _).comp h
  simp only [Function.comp_def, Complex.ofReal_re, Complex.ofReal_im] at hre him
  refine ⟨(tendsto_nhds_unique him tendsto_const_nhds).symm ▸ rfl, hre⟩

/-- The value of a pattern is invariant under translation of its base points. -/
theorem squareTorusPatternValue_translate (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) (t : HexCoord) :
    squareTorusPatternValue w (fun i => b i + t) o = squareTorusPatternValue w b o := by
  unfold squareTorusPatternValue
  rw [← squareTorusPatternDeterminant_translate w b (fun i => b i + honeycombOffset (o i)) t]
  congr 1
  funext i
  exact add_right_comm _ _ _

/-- The `Q`-mass of a translated pattern converges to the same limit. -/
theorem tendsto_reweightedPatternMass_translate (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) (hb : Function.Injective b) (t : HexCoord) :
    Tendsto (fun n : ℕ => ∑ M ∈ squareTorusPatternSet n (fun i => b i + t) o,
        squareTorusReweightedProb n w (squareTorusBadSeam w n) M) atTop
      (𝓝 (squareTorusPatternValue w b o).re) := by
  have h := (tendsto_reweightedPatternMass w (fun i => b i + t) o
    (fun i j hij => hb (add_right_cancel hij))).2
  rwa [squareTorusPatternValue_translate] at h

/-- The value of the concatenation of a pattern with a translate of itself. -/
noncomputable def squareTorusPairValue (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) (r : HexCoord) : ℂ :=
  squareTorusPatternValue w (Fin.append b fun i => b i + r) (Fin.append o o)

/-- **Limit of the `Q`-mass of an intersection of two translated pattern sets.** If the two
translates are disjoint, the `Q`-mass of the intersection of the pattern sets converges to the real
part of the pair value at the difference of the translations. -/
theorem tendsto_reweightedPatternMass_inter (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) (hb : Function.Injective b) (t t' : HexCoord)
    (hd : ∀ i i', b i + t ≠ b i' + t') :
    Tendsto (fun n : ℕ => ∑ M ∈ squareTorusPatternSet n (fun i => b i + t) o ∩
        squareTorusPatternSet n (fun i => b i + t') o,
        squareTorusReweightedProb n w (squareTorusBadSeam w n) M) atTop
      (𝓝 (squareTorusPairValue w b o (t' - t)).re) := by
  have hinj : Function.Injective (Fin.append (fun i => b i + t) (fun i => b i + t')) :=
    injective_append_of_disjoint (fun i j hij => hb (add_right_cancel hij))
      (fun i j hij => hb (add_right_cancel hij)) hd
  have h := (tendsto_reweightedPatternMass w _ (Fin.append o o) hinj).2
  have hset : ∀ n : ℕ, squareTorusPatternSet n (fun i => b i + t) o ∩
      squareTorusPatternSet n (fun i => b i + t') o =
      squareTorusPatternSet n (Fin.append (fun i => b i + t) (fun i => b i + t'))
        (Fin.append o o) := fun n => (squareTorusPatternSet_append n _ _ _ _).symm
  simp only [hset]
  have hval : squareTorusPatternValue w (Fin.append (fun i => b i + t) fun i => b i + t')
      (Fin.append o o) = squareTorusPairValue w b o (t' - t) := by
    unfold squareTorusPairValue squareTorusPatternValue
    have e1 : (Fin.append (fun i => b i + t) fun i => b i + t') =
        fun i => (Fin.append b fun i => b i + (t' - t)) i + t := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
        abel
    have e2 : (fun i => (Fin.append (fun i => b i + t) (fun i => b i + t')) i +
          honeycombOffset ((Fin.append o o) i)) =
        fun i => (fun i => (Fin.append b fun i => b i + (t' - t)) i +
          honeycombOffset ((Fin.append o o) i)) i + t := by
      funext i
      rw [e1]
      exact add_right_comm _ _ _
    rw [e2, e1]
    exact squareTorusPatternDeterminant_translate w _ _ t
  rwa [hval] at h

/-- As the translation leaves every finite set, the pair value tends to the square of the value
of the pattern, and in particular its real part tends to the square of the real part. -/
theorem tendsto_squareTorusPairValue_re (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) (hb : Function.Injective b) :
    Tendsto (fun r : HexCoord => (squareTorusPairValue w b o r).re) cofinite
      (𝓝 ((squareTorusPatternValue w b o).re ^ 2)) := by
  have h := tendsto_squareTorusPatternDeterminant_append w b (fun i => b i + honeycombOffset (o i))
    b (fun i => b i + honeycombOffset (o i))
  have hre := (Complex.continuous_re.tendsto _).comp h
  have him := (tendsto_reweightedPatternMass w b o hb).1
  have hval : ∀ r : HexCoord, squareTorusPairValue w b o r =
      squareTorusPatternDeterminant w (Fin.append b fun i => b i + r)
        (Fin.append (fun i => b i + honeycombOffset (o i))
          fun i => (b i + honeycombOffset (o i)) + r) := by
    intro r
    unfold squareTorusPairValue squareTorusPatternValue
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      abel
  have hL : (squareTorusPatternValue w b o * squareTorusPatternValue w b o).re =
      (squareTorusPatternValue w b o).re ^ 2 := by
    rw [Complex.mul_re, him]
    ring
  have h' : Tendsto (fun r : HexCoord => (squareTorusPairValue w b o r).re) cofinite
      (𝓝 ((squareTorusPatternValue w b o * squareTorusPatternValue w b o).re)) :=
    hre.congr fun r => by simp [hval r]
  rwa [hL] at h'

/-! ### Assembly: convergence of the free pattern masses -/

/-- If, for every `m ≥ 1`, along a non-trivial filter there are bounds `(a n - ℓ)^2 ≤ 3 V n` with
`V n → V₀ < 2 / m`, then `a n → ℓ`. -/
theorem tendsto_of_sq_le_three_mul {ι : Type*} (l : Filter ι) [l.NeBot] (a : ℕ → ℝ) (ℓ : ℝ)
    (H : ∀ m : ℕ, 0 < m → ∀ᶠ _ in l, ∃ (V : ℕ → ℝ) (V₀ : ℝ), V₀ < 2 / m ∧
      (∀ n, (a n - ℓ) ^ 2 ≤ 3 * V n) ∧ Tendsto V atTop (𝓝 V₀)) :
    Tendsto a atTop (𝓝 ℓ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 9 / ε ^ 2 < m := exists_nat_gt _
  have hmpos : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hm0 : 0 < m := Nat.cast_pos.mp hmpos
  obtain ⟨_, V, V₀, hV₀, hV, hlim⟩ := (H m hm0).exists
  have hev : ∀ᶠ n in atTop, V n < V₀ + 1 / m :=
    hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 : V n < 3 / m := by
    have := hN n hn
    have e : (2 : ℝ) / m + 1 / m = 3 / m := by ring
    linarith
  have h2 : (a n - ℓ) ^ 2 < ε ^ 2 := by
    have h3 : 9 / (m : ℝ) < ε ^ 2 := by
      rw [div_lt_iff₀ hmpos]
      rw [div_lt_iff₀ (by positivity)] at hm
      linarith
    have h4 : 3 * V n < 9 / m := by
      have : 3 * (3 / (m : ℝ)) = 9 / m := by ring
      linarith
    linarith [hV n]
  exact abs_lt_of_sq_lt_sq h2 hε.le

/-- Multiplication by a nonzero integer is injective on `ℤ × ℤ`. -/
theorem smul_right_injective_hexCoord {c : ℤ} (hc : c ≠ 0) :
    Function.Injective (fun s : HexCoord => c • s) := by
  intro s s' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  exact Prod.ext (mul_left_cancel₀ hc h1) (mul_left_cancel₀ hc h2)

/-- **Step (5).** For every injective pattern, the free torus mass of its pattern set converges,
along the full sequence of sides, to the real part of its determinantal value. -/
theorem tendsto_freePatternMass (w : LiquidHoneycombWeights) {k : ℕ} (b : Fin k → HexCoord)
    (o : Fin k → Fin 3) (hb : Function.Injective b) :
    Tendsto (fun n : ℕ => ∑ M ∈ squareTorusPatternSet n b o, (freeSquareTorusPMF n w M).toReal)
      atTop (𝓝 (squareTorusPatternValue w b o).re) := by
  classical
  set ℓ : ℝ := (squareTorusPatternValue w b o).re with hℓ
  refine tendsto_of_sq_le_three_mul (cofinite : Filter HexCoord) _ ℓ fun m hm => ?_
  set t : HexCoord → Fin m → HexCoord := fun s j => ((j : ℕ) : ℤ) • s with ht
  have hc : ∀ j j' : Fin m, j ≠ j' → (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)) ≠ 0 := by
    intro j j' hjj h
    apply hjj
    apply Fin.ext
    have := sub_eq_zero.mp h
    exact_mod_cast this.symm
  have hdiff : ∀ (s : HexCoord) (j j' : Fin m),
      t s j' - t s j = (((j' : ℕ) : ℤ) - ((j : ℕ) : ℤ)) • s := fun s j j' => by
    simp only [ht, sub_smul]
  -- eventual disjointness of the translates
  have hdisj : ∀ᶠ s in (cofinite : Filter HexCoord), ∀ j j' : Fin m, j ≠ j' →
      ∀ i i', b i + t s j ≠ b i' + t s j' := by
    refine Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun j' => ?_
    by_cases hjj : j = j'
    · exact Eventually.of_forall fun s h => absurd hjj h
    · have hinj := smul_right_injective_hexCoord (hc j j' hjj)
      filter_upwards [hinj.tendsto_cofinite.eventually (eventually_disjoint_translate b b)]
        with s hs _ i i' h
      apply hs i i'
      have : b i = b i' + t s j' - t s j := by
        rw [eq_sub_iff_add_eq]
        exact h
      rw [this, add_sub_assoc, hdiff]
  -- the limiting expectations
  set lam : HexCoord → Fin m → Fin m → ℝ := fun s j j' =>
    if j = j' then ℓ else (squareTorusPairValue w b o (t s j' - t s j)).re with hlam
  set μ : Fin m → Fin m → ℝ := fun j j' => if j = j' then ℓ else ℓ ^ 2 with hμ
  set W : HexCoord → ℝ := fun s => (1 / (m : ℝ) ^ 2) * ∑ j, ∑ j', lam s j j' - ℓ ^ 2 with hW
  have hlamlim : ∀ j j', Tendsto (fun s => lam s j j') cofinite (𝓝 (μ j j')) := by
    intro j j'
    by_cases hjj : j = j'
    · simp only [hlam, hμ, hjj, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hlam, hμ, hjj, ↓reduceIte]
      have hinj := smul_right_injective_hexCoord (hc j j' hjj)
      have := (tendsto_squareTorusPairValue_re w b o hb).comp hinj.tendsto_cofinite
      refine this.congr fun s => ?_
      simp only [Function.comp_apply, hdiff]
  have hsum : ∑ j, ∑ j', μ j j' = (m : ℝ) ^ 2 * ℓ ^ 2 + m * (ℓ - ℓ ^ 2) := by
    have : ∀ j j', μ j j' = ℓ ^ 2 + (if j = j' then ℓ - ℓ ^ 2 else 0) := by
      intro j j'
      by_cases h : j = j' <;> simp [hμ, h]
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
    ring
  have hWlim : Tendsto W cofinite (𝓝 ((ℓ - ℓ ^ 2) / m)) := by
    have h := ((tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun j' _ => hlamlim j j').const_mul
      (1 / (m : ℝ) ^ 2)).sub_const (ℓ ^ 2)
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    convert h using 2
    rw [hsum]
    field_simp
    ring
  have hW2 : ∀ᶠ s in (cofinite : Filter HexCoord), W s < 2 / m := by
    refine hWlim.eventually (gt_mem_nhds ?_)
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [div_lt_div_iff_of_pos_right hmR]
    nlinarith [sq_nonneg (ℓ - 1 / 2)]
  filter_upwards [hdisj, hW2] with s hs hW2s
  refine ⟨fun n => (1 / (m : ℝ) ^ 2) * ∑ j, ∑ j',
      ∑ M ∈ squareTorusPatternSet n (fun i => b i + t s j) o ∩
        squareTorusPatternSet n (fun i => b i + t s j') o,
          squareTorusReweightedProb n w (squareTorusBadSeam w n) M -
    (2 * ℓ / m) * ∑ j, ∑ M ∈ squareTorusPatternSet n (fun i => b i + t s j) o,
          squareTorusReweightedProb n w (squareTorusBadSeam w n) M + ℓ ^ 2, W s, hW2s,
    fun n => squareTorusFreePatternMass_sub_sq_le n w b o hm (t s) ℓ, ?_⟩
  have hq : ∀ j, Tendsto (fun n : ℕ => ∑ M ∈ squareTorusPatternSet n (fun i => b i + t s j) o,
      squareTorusReweightedProb n w (squareTorusBadSeam w n) M) atTop (𝓝 ℓ) := fun j =>
    tendsto_reweightedPatternMass_translate w b o hb (t s j)
  have hqq : ∀ j j', Tendsto (fun n : ℕ => ∑ M ∈ squareTorusPatternSet n (fun i => b i + t s j) o ∩
      squareTorusPatternSet n (fun i => b i + t s j') o,
        squareTorusReweightedProb n w (squareTorusBadSeam w n) M) atTop (𝓝 (lam s j j')) := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      simp only [hlam, ↓reduceIte, Finset.inter_self]
      exact hq j
    · simp only [hlam, hjj, ↓reduceIte]
      exact tendsto_reweightedPatternMass_inter w b o hb _ _ (hs j j' hjj)
  have h := (((tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun j' _ => hqq j j').const_mul
      (1 / (m : ℝ) ^ 2)).sub ((tendsto_finsetSum Finset.univ fun j _ => hq j).const_mul
      (2 * ℓ / m))).add_const (ℓ ^ 2)
  convert h using 2
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Full-sequence convergence of every cylinder probability.** For every finite set `S` of
triangles (of either colour) and every orientation assignment `η` on it, the free torus
probability of the cylinder converges along the full sequence of sides. -/
theorem exists_tendsto_freeSquareTorusMeasure_cylinder (w : LiquidHoneycombWeights)
    (S : Finset HexVertex) (η : S → Fin 3) :
    ∃ c : ℝ, Tendsto (fun n : ℕ =>
      (freeSquareTorusMeasure n w {M | ∀ v : S, M.val v.1 = η v}).toReal) atTop (𝓝 c) := by
  rcases freeSquareTorusMeasure_cylinder_toReal_cases w S η with h | ⟨k, b, o, hb, h⟩
  · exact ⟨0, by simp only [h]; exact tendsto_const_nhds⟩
  · exact ⟨_, by simp only [h]; exact tendsto_freePatternMass w b o hb⟩

end TiltedIsing.Impl.Dimers

end
