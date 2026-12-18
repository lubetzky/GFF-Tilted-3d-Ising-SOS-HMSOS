-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning
import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Tactic

/-! # The compact moving-weight chart for fixed-zero tuning -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Transfer

private noncomputable def fixedZeroPhase (ρ : OpenDensitySimplex) (i : Fin 2) : ℂ :=
  freeFermiPhase (openDensitySimplexReverse ρ) i

private noncomputable def fixedZeroPhaseDet (ρ : OpenDensitySimplex) : ℝ :=
  (fixedZeroPhase ρ 0).re * (fixedZeroPhase ρ 1).im -
    (fixedZeroPhase ρ 0).im * (fixedZeroPhase ρ 1).re

private theorem fixedZeroPhaseDet_pos (ρ : OpenDensitySimplex) :
    0 < fixedZeroPhaseDet ρ := by
  rw [fixedZeroPhaseDet, fixedZeroPhase, fixedZeroPhase, freeFermiPhase_determinant]
  exact freeFermiPhase_determinant_pos _

/-- The inverse phase matrix in the oriented density coordinates of the
fixed-zero tuning proof (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). Its argument is the value
of the symbol at the prescribed momentum. -/
private noncomputable def fixedZeroWeightShift (ρ : OpenDensitySimplex) (z : ℂ) : ℝ × ℝ :=
  ((z.re * (fixedZeroPhase ρ 1).im - z.im * (fixedZeroPhase ρ 1).re) / fixedZeroPhaseDet ρ,
    ((fixedZeroPhase ρ 0).re * z.im - (fixedZeroPhase ρ 0).im * z.re) / fixedZeroPhaseDet ρ)

private theorem fixedZeroWeightShift_eval (ρ : OpenDensitySimplex) (z : ℂ) :
    let v := fixedZeroWeightShift ρ z
    (v.1 : ℂ) * fixedZeroPhase ρ 0 + (v.2 : ℂ) * fixedZeroPhase ρ 1 = z := by
  intro v
  apply Complex.ext
  all_goals
    simp only [v, fixedZeroWeightShift, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (div_eq_iff (fixedZeroPhaseDet_pos ρ).ne').mpr
    unfold fixedZeroPhaseDet
    ring

private theorem fixedZeroReverse_continuous :
    Continuous openDensitySimplexReverse := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (Fin.rev i)).comp continuous_subtype_val

private theorem fixedZeroWeightShift_continuous :
    Continuous (fun t : OpenDensitySimplex × ℂ => fixedZeroWeightShift t.1 t.2) := by
  have hp (i : Fin 2) :
      Continuous (fun t : OpenDensitySimplex × ℂ => fixedZeroPhase t.1 i) :=
    (continuous_freeFermiPhase i).comp (fixedZeroReverse_continuous.comp continuous_fst)
  have hr (i : Fin 2) := Complex.continuous_re.comp (hp i)
  have hi (i : Fin 2) := Complex.continuous_im.comp (hp i)
  have hz := Complex.continuous_re.comp (continuous_snd : Continuous (Prod.snd :
      OpenDensitySimplex × ℂ → ℂ))
  have hzi := Complex.continuous_im.comp (continuous_snd : Continuous (Prod.snd :
      OpenDensitySimplex × ℂ → ℂ))
  have hd : Continuous (fun t : OpenDensitySimplex × ℂ => fixedZeroPhaseDet t.1) :=
    ((hr 0).mul (hi 1)).sub ((hi 0).mul (hr 1))
  have hne (t : OpenDensitySimplex × ℂ) := (fixedZeroPhaseDet_pos t.1).ne'
  exact (((hz.mul (hi 1)).sub (hzi.mul (hr 1))).div hd hne).prodMk
    ((((hr 0).mul hzi).sub ((hi 0).mul hz)).div hd hne)

private theorem fixedZeroBaseWeight_continuous (i : Fin 3) :
    Continuous (fun ρ : OpenDensitySimplex =>
      coefficientRgLiquidEdgeWeight (coefficientRgOrientedFreeWeights ρ) i) := by
  have hs (j : Fin 3) : Continuous (fun ρ : OpenDensitySimplex => densitySineWeight ρ j) :=
    Real.continuous_sin.comp (continuous_const.mul ((continuous_apply j).comp continuous_subtype_val))
  have hm : Continuous densitySineMaximum := (hs 0).max ((hs 1).max (hs 2))
  simp only [coefficientRgOrientedFreeWeights_edge]
  exact (hs i).div (hm.comp fixedZeroReverse_continuous)
    (fun ρ => (densitySineMaximum_pos (openDensitySimplexReverse ρ)).ne')

/-- Scale the free triple along its ray before adding the two weight
shifts. The smallest of the three ratios is the scale at which the
shifted triple has maximum one (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`], in the normalization
of the matched carrier). -/
private noncomputable def fixedZeroWeightScale (w : LiquidHoneycombWeights) (v : ℝ × ℝ) : ℝ :=
  min (1 / w.a) (min ((1 - v.1) / w.b) ((1 - v.2) / w.c))

private noncomputable def fixedZeroWeightTriple (ρ : OpenDensitySimplex) (z : ℂ) :
    ℝ × ℝ × ℝ :=
  let w := coefficientRgOrientedFreeWeights ρ
  let v := fixedZeroWeightShift ρ z
  let t := fixedZeroWeightScale w v
  (t * w.a, t * w.b + v.1, t * w.c + v.2)

private theorem fixedZeroWeightScale_zero (w : LiquidHoneycombWeights) :
    fixedZeroWeightScale w 0 = 1 := by
  have hA : w.a ≤ 1 := (le_max_left _ _).trans_eq w.max_eq_one
  have hB : w.b ≤ 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans_eq w.max_eq_one
  have hC : w.c ≤ 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans_eq w.max_eq_one
  simp only [fixedZeroWeightScale, Prod.fst_zero, Prod.snd_zero, sub_zero]
  have ha : 1 ≤ 1 / w.a := (le_div_iff₀ w.a_pos).mpr (by simpa using hA)
  have hb : 1 ≤ 1 / w.b := (le_div_iff₀ w.b_pos).mpr (by simpa using hB)
  have hc : 1 ≤ 1 / w.c := (le_div_iff₀ w.c_pos).mpr (by simpa using hC)
  refine le_antisymm ?_ (le_min ha (le_min hb hc))
  rcases max_choice w.a (max w.b w.c) with he | he
  · have h := he.symm.trans w.max_eq_one
    exact (min_le_left _ _).trans (by simp [h])
  · rcases max_choice w.b w.c with h | h
    · have h' := h.symm.trans (he.symm.trans w.max_eq_one)
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by simp [h'])
    · have h' := h.symm.trans (he.symm.trans w.max_eq_one)
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by simp [h'])

private theorem fixedZeroWeightTriple_zero (ρ : OpenDensitySimplex) :
    fixedZeroWeightTriple ρ 0 =
      ((coefficientRgOrientedFreeWeights ρ).a, (coefficientRgOrientedFreeWeights ρ).b,
        (coefficientRgOrientedFreeWeights ρ).c) := by
  have hzero : fixedZeroWeightShift ρ 0 = 0 := by
    simp [fixedZeroWeightShift]
  simp [fixedZeroWeightTriple, hzero, fixedZeroWeightScale_zero]

private theorem fixedZeroWeightTriple_continuous :
    Continuous (fun t : OpenDensitySimplex × ℂ => fixedZeroWeightTriple t.1 t.2) := by
  have ha := (fixedZeroBaseWeight_continuous 2).comp
    (continuous_fst : Continuous (Prod.fst : OpenDensitySimplex × ℂ → OpenDensitySimplex))
  have hb := (fixedZeroBaseWeight_continuous 1).comp
    (continuous_fst : Continuous (Prod.fst : OpenDensitySimplex × ℂ → OpenDensitySimplex))
  have hc := (fixedZeroBaseWeight_continuous 0).comp
    (continuous_fst : Continuous (Prod.fst : OpenDensitySimplex × ℂ → OpenDensitySimplex))
  have hα (t : OpenDensitySimplex × ℂ) := (coefficientRgOrientedFreeWeights t.1).a_pos.ne'
  have hβ (t : OpenDensitySimplex × ℂ) := (coefficientRgOrientedFreeWeights t.1).b_pos.ne'
  have hγ (t : OpenDensitySimplex × ℂ) := (coefficientRgOrientedFreeWeights t.1).c_pos.ne'
  have hx := fixedZeroWeightShift_continuous.fst
  have hy := fixedZeroWeightShift_continuous.snd
  have hs : Continuous (fun t : OpenDensitySimplex × ℂ =>
      fixedZeroWeightScale (coefficientRgOrientedFreeWeights t.1)
        (fixedZeroWeightShift t.1 t.2)) :=
    (continuous_const.div ha hα).min
      (((continuous_const.sub hx).div hb hβ).min ((continuous_const.sub hy).div hc hγ))
  exact (hs.mul ha).prodMk (((hs.mul hb).add hx).prodMk ((hs.mul hc).add hy))

private theorem fixedZeroWeightTriple_max (ρ : OpenDensitySimplex) (z : ℂ) :
    let u := fixedZeroWeightTriple ρ z
    max u.1 (max u.2.1 u.2.2) = 1 := by
  let w := coefficientRgOrientedFreeWeights ρ
  let v := fixedZeroWeightShift ρ z
  let a := 1 / w.a
  let b := (1 - v.1) / w.b
  let c := (1 - v.2) / w.c
  let t := min a (min b c)
  intro u
  change max (t * w.a) (max (t * w.b + v.1) (t * w.c + v.2)) = 1
  have ha (h : t ≤ a) : t * w.a ≤ 1 := (le_div_iff₀ w.a_pos).mp h
  have hb (h : t ≤ b) : t * w.b + v.1 ≤ 1 := by
    have h' := (le_div_iff₀ w.b_pos).mp h
    linarith
  have hc (h : t ≤ c) : t * w.c + v.2 ≤ 1 := by
    have h' := (le_div_iff₀ w.c_pos).mp h
    linarith
  refine le_antisymm (max_le (ha (min_le_left _ _))
    (max_le (hb ((min_le_right _ _).trans (min_le_left _ _)))
      (hc ((min_le_right _ _).trans (min_le_right _ _))))) ?_
  rcases min_cases a (min b c) with ⟨ht, _⟩ | ⟨ht, _⟩
  · exact (by rw [show t = a from ht, div_mul_cancel₀ _ w.a_pos.ne'] :
        1 ≤ t * w.a).trans (le_max_left _ _)
  · rcases min_cases b c with ⟨ht', _⟩ | ⟨ht', _⟩
    · have he : 1 ≤ t * w.b + v.1 := by
        rw [show t = b from ht.trans ht', div_mul_cancel₀ _ w.b_pos.ne']
        linarith
      exact he.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have he : 1 ≤ t * w.c + v.2 := by
        rw [show t = c from ht.trans ht', div_mul_cancel₀ _ w.c_pos.ne']
        linarith
      exact he.trans ((le_max_right _ _).trans (le_max_right _ _))

private def FixedZeroLiquidTriple (u : ℝ × ℝ × ℝ) : Prop :=
  0 < u.1 ∧ 0 < u.2.1 ∧ 0 < u.2.2 ∧
    u.1 < u.2.1 + u.2.2 ∧ u.2.1 < u.1 + u.2.2 ∧ u.2.2 < u.1 + u.2.1

private theorem fixedZeroLiquidTriple_isOpen :
    IsOpen {u | FixedZeroLiquidTriple u} := by
  have ha : Continuous (fun u : ℝ × ℝ × ℝ => u.1) := continuous_fst
  have hb : Continuous (fun u : ℝ × ℝ × ℝ => u.2.1) := continuous_snd.fst
  have hc : Continuous (fun u : ℝ × ℝ × ℝ => u.2.2) := continuous_snd.snd
  exact (isOpen_lt continuous_const ha).inter ((isOpen_lt continuous_const hb).inter
    ((isOpen_lt continuous_const hc).inter ((isOpen_lt ha (hb.add hc)).inter
      ((isOpen_lt hb (ha.add hc)).inter (isOpen_lt hc (ha.add hb))))))

private noncomputable def fixedZeroLiquidWeights (ρ : OpenDensitySimplex) (z : ℂ)
    (h : FixedZeroLiquidTriple (fixedZeroWeightTriple ρ z)) : LiquidHoneycombWeights :=
  let u := fixedZeroWeightTriple ρ z
  ⟨u.1, u.2.1, u.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
    fixedZeroWeightTriple_max ρ z⟩

private theorem fixedZeroLiquidWeights_eval (ρ : OpenDensitySimplex) (z : ℂ)
    (h : FixedZeroLiquidTriple (fixedZeroWeightTriple ρ z)) :
    kasteleynSymbol (fixedZeroLiquidWeights ρ z h) (coefficientRgOrientedFermiMomentum ρ) = z := by
  let w := coefficientRgOrientedFreeWeights ρ
  let v := fixedZeroWeightShift ρ z
  let t := fixedZeroWeightScale w v
  let P := coefficientRgOrientedFermiMomentum ρ
  have hphase₀ : Complex.exp (Complex.I * (P.1 : ℂ)) = fixedZeroPhase ρ 0 := by
    simp [P, coefficientRgOrientedFermiMomentum_eq, fixedZeroPhase, freeFermiPhase, mul_comm]
  have hphase₁ : Complex.exp (Complex.I * (P.2 : ℂ)) = fixedZeroPhase ρ 1 := by
    simp [P, coefficientRgOrientedFermiMomentum_eq, fixedZeroPhase, freeFermiPhase, mul_comm]
  have hbase : kasteleynSymbol w P = 0 := by
    have hroot : liquidRootPlus w = P := (coefficientRgOrientedFreeWeights_roots ρ).1
    rw [← hroot]
    exact kasteleynSymbol_liquidRootPlus_zero w
  change (↑(t * w.a) : ℂ) + (↑(t * w.b + v.1) : ℂ) * _ +
    (↑(t * w.c + v.2) : ℂ) * _ = z
  conv_rhs => rw [show z = _ from (fixedZeroWeightShift_eval ρ z).symm]
  rw [← hphase₀, ← hphase₁]
  push_cast
  unfold kasteleynSymbol at hbase
  linear_combination (t : ℂ) * hbase

private theorem liquidWeights_eq_of_triple {w v : LiquidHoneycombWeights}
    (h : (w.a, w.b, w.c) = (v.a, v.b, v.c)) : w = v := by
  cases w
  cases v
  simp_all

private theorem fixedZeroLiquidWeights_zero (ρ : OpenDensitySimplex)
    (h : FixedZeroLiquidTriple (fixedZeroWeightTriple ρ 0)) :
    fixedZeroLiquidWeights ρ 0 h = coefficientRgOrientedFreeWeights ρ := by
  apply liquidWeights_eq_of_triple
  change fixedZeroWeightTriple ρ 0 = _
  exact fixedZeroWeightTriple_zero ρ

private theorem fixedZeroLiquidWeights_coordinates (ρ : OpenDensitySimplex) (z : ℂ)
    (h : FixedZeroLiquidTriple (fixedZeroWeightTriple ρ z)) (i : Fin 3) :
    coefficientRgLiquidWeightCoordinates (fixedZeroLiquidWeights ρ z h) i =
      let u := fixedZeroWeightTriple ρ z
      if i = 0 then u.1 else if i = 1 then u.2.1 else u.2.2 := rfl

private theorem fixedZeroLiquidWeights_continuous (K : Set OpenDensitySimplex) (r : ℝ)
    (h : ∀ t : K × Metric.closedBall (0 : ℂ) r,
      FixedZeroLiquidTriple (fixedZeroWeightTriple t.1 t.2)) :
    Continuous (fun t : K × Metric.closedBall (0 : ℂ) r =>
      coefficientRgLiquidWeightCoordinates (fixedZeroLiquidWeights t.1 t.2 (h t))) := by
  have hj : Continuous (fun t : K × Metric.closedBall (0 : ℂ) r =>
      ((t.1 : OpenDensitySimplex), (t.2 : ℂ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have ht := fixedZeroWeightTriple_continuous.comp hj
  apply continuous_pi
  intro i
  simp only [fixedZeroLiquidWeights_coordinates]
  fin_cases i
  · exact ht.fst
  · exact ht.snd.fst
  · exact ht.snd.snd

private theorem uniform_closedBall_of_isOpen {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (D : Set (X × ℂ)) (hD : IsOpen D)
    (hsub : K ×ˢ ({0} : Set ℂ) ⊆ D) :
    ∃ r : ℝ, 0 < r ∧ K ×ˢ Metric.closedBall (0 : ℂ) r ⊆ D := by
  obtain ⟨U, V, _, hV, hU, hzero, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hD hsub
  have hz : (0 : ℂ) ∈ V := hzero (mem_singleton 0)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz)
  refine ⟨r / 2, by positivity, ?_⟩
  rintro ⟨x, z⟩ hz
  have hx : x ∈ K := hz.1
  have hz' : dist z 0 ≤ r / 2 := Metric.mem_closedBall.mp hz.2
  exact hUV ⟨hU hx, hrV (Metric.mem_ball.mpr (hz'.trans_lt (by linarith)))⟩

private theorem fixedZeroLiquidTriple_uniform (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧
      ∀ t : K × Metric.closedBall (0 : ℂ) r,
        FixedZeroLiquidTriple (fixedZeroWeightTriple t.1 t.2) := by
  let D : Set (OpenDensitySimplex × ℂ) :=
    {v | FixedZeroLiquidTriple (fixedZeroWeightTriple v.1 v.2)}
  have hD : IsOpen D := fixedZeroLiquidTriple_isOpen.preimage fixedZeroWeightTriple_continuous
  have hsub : K ×ˢ ({0} : Set ℂ) ⊆ D := by
    rintro ⟨ρ, z⟩ ⟨_, hz⟩
    change z ∈ ({0} : Set ℂ) at hz
    rw [mem_singleton_iff] at hz
    subst z
    let w := coefficientRgOrientedFreeWeights ρ
    change FixedZeroLiquidTriple (fixedZeroWeightTriple ρ 0)
    rw [fixedZeroWeightTriple_zero]
    exact ⟨w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt⟩
  obtain ⟨r, hr, hb⟩ := uniform_closedBall_of_isOpen K hK D hD hsub
  refine ⟨r, hr, fun t => ?_⟩
  change ((t.1 : OpenDensitySimplex), (t.2 : ℂ)) ∈ D
  exact hb ⟨t.1.property, t.2.property⟩

/-- The fixed-zero chart has one positive radius on any compact density
set. Its liquid weights are jointly continuous in the density and the
symbol value, equal the free weights at zero, and give exactly that
symbol value at the prescribed momentum. Thus a parameter with
`s₀ y₀` in the ball can enter the physical inverse chart in its existing
max normalization (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgFixedZeroWeightChart_of_isCompact
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ (r : ℝ) (hr : 0 < r),
      ∃ W : K × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights,
        Continuous (fun t => coefficientRgLiquidWeightCoordinates (W t)) ∧
        (∀ ρ : K, W (ρ, ⟨0, Metric.mem_closedBall_self hr.le⟩) =
          coefficientRgOrientedFreeWeights ρ) ∧
        ∀ t, kasteleynSymbol (W t) (coefficientRgOrientedFermiMomentum t.1) = t.2 := by
  obtain ⟨r, hr, h⟩ := fixedZeroLiquidTriple_uniform K hK
  let W (t : K × Metric.closedBall (0 : ℂ) r) := fixedZeroLiquidWeights t.1 t.2 (h t)
  refine ⟨r, hr, W, fixedZeroLiquidWeights_continuous K r h, ?_, ?_⟩
  · intro ρ
    exact fixedZeroLiquidWeights_zero ρ.val (h (ρ, ⟨0, Metric.mem_closedBall_self hr.le⟩))
  · intro t
    exact fixedZeroLiquidWeights_eval t.1 t.2 (h t)

end TiltedIsing.Impl.RG
