-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBilinearSupport
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementLine
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBilinearSupport
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourierProjection
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopFourier
import all TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import all TiltedIsing.Impl.Reference.GMT17NativeLineMajorant
import all TiltedIsing.Impl.Reference.GMT17PrintedMixedModes
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

/-! # Mixed-color bilinear localization on the relative placements

The sum of the two incident packet factors vanishes at each pair of
distinct Majorana labels. The packet class includes both a remaining
slow field and a first-inner-shell line to a fixed other vertex.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory UnitAddTorus TiltedIsing.Impl.RG
open scoped ComplexConjugate ContDiff

noncomputable local instance mixedUnitCircleMeasureSpace : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance mixedUnitCircleHaar : Measure.IsAddHaarMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance mixedUnitCircleProbability : IsProbabilityMeasure
    (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private noncomputable def packetUnit (b : Packet 1) (q : Fin 2 → ℝ) : ℂ :=
  b.density ((2 * Real.pi) • (q 0, q 1))

private theorem packetUnit_abs_lt (b : Packet 1) {q : Fin 2 → ℝ}
    (h : packetUnit b q ≠ 0) (i : Fin 2) : |q i| < 1 / 6 := by
  have ha := inner_allowedModes_abs_lt 0 (b.supported h)
  fin_cases i
  · have h₀ : |(2 * Real.pi) * q 0| < Real.pi / 3 := ha.1
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h₀
    by_contra! hn
    change 1 / 6 ≤ |q 0| at hn
    have hm := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * Real.pi)
    linarith only [h₀, hm]
  · have h₁ : |(2 * Real.pi) * q 1| < Real.pi / 3 := ha.2
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h₁
    by_contra! hn
    change 1 / 6 ≤ |q 1| at hn
    have hm := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * Real.pi)
    linarith only [h₁, hm]

private theorem packetUnit_zero (b : Packet 1) (q : Fin 2 → ℝ)
    (hq : ∃ i, 1 / 2 ≤ |q i|) : packetUnit b q = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := hq
  have ht := packetUnit_abs_lt b h i
  linarith

private noncomputable def packetTorus (b : Packet 1) :
    C(UnitAddTorus (Fin 2), ℂ) :=
  ⟨infraredCentralTorusLift (packetUnit b),
    infraredCentralTorusLift_continuous
      (b.smooth.continuous.comp (by fun_prop)) (packetUnit_zero b)⟩

private theorem packetTorus_coeff (b : Packet 1) (x : Fin 2 → ℤ) :
    mFourierCoeff (packetTorus b) x = packetAt b (x 0, x 1) := by
  let F (p : ℝ × ℝ) := positionCharacter (-p) (x 0, x 1) * b.density p
  change mFourierCoeff (infraredCentralTorusLift (packetUnit b)) x = _
  rw [infraredCentralTorusLift_fourierCoeff _ (packetUnit_zero b)]
  simp_rw [topHorizontal_fourier_character, smul_eq_mul]
  change (∫ q : Fin 2 → ℝ, F ((2 * Real.pi) • (q 0, q 1))) = _
  have hprod : (∫ q : Fin 2 → ℝ, F ((2 * Real.pi) • (q 0, q 1))) =
      ∫ q : ℝ × ℝ, F ((2 * Real.pi) • q) :=
    (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding (fun q : ℝ × ℝ => F ((2 * Real.pi) • q))
  rw [hprod]
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := by positivity), hdim]
  simp [F, packetAt, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

private theorem packetTorus_norm_lt (b : Packet 1) {t : UnitAddTorus (Fin 2)}
    (ht : packetTorus b t ≠ 0) (i : Fin 2) : ‖t i‖ < 1 / 6 := by
  let q (i : Fin 2) := infraredCentralRep (t i)
  have h := packetUnit_abs_lt b (q := q) ht i
  have hq : ((q i : ℝ) : UnitAddCircle) = t i :=
    (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply (t i)
  rw [← hq, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by
    norm_num
    linarith)]
  exact h

private noncomputable def bilinearFermiShift (γ δ : Fin 4) : UnitAddTorus (Fin 2) :=
  let p := fermiPoint γ + fermiPoint δ
  fun i => ((![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)] i : ℝ) : UnitAddCircle)

private theorem bilinearFermiShift_half {γ δ : Fin 4} (hγδ : γ ≠ δ) :
    ∃ i, bilinearFermiShift γ δ i = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hp : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by field_simp [Real.pi_ne_zero]
  fin_cases γ <;> fin_cases δ <;>
    first
    | exact False.elim (hγδ rfl)
    | refine ⟨0, ?_⟩; simp [bilinearFermiShift, fermiPoint, hp]; done
    | refine ⟨1, ?_⟩; simp [bilinearFermiShift, fermiPoint, hp]; done

private theorem bilinearFermiShift_character (γ δ : Fin 4) (x : Fin 2 → ℤ) :
    mFourier x (bilinearFermiShift γ δ) =
      fermiPhase γ (x 0, x 1) * fermiPhase δ (x 0, x 1) := by
  let p := fermiPoint γ + fermiPoint δ
  let q : Fin 2 → ℝ := ![p.1 / (2 * Real.pi), p.2 / (2 * Real.pi)]
  change mFourier x (fun i => (q i : UnitAddCircle)) = _
  have h := topHorizontal_fourier_character (-x) q
  rw [neg_neg] at h
  have hp : (2 * Real.pi) • (q 0, q 1) = p := by
    apply Prod.ext <;> simp [q] <;> field_simp [Real.pi_ne_zero]
  rw [h, hp]
  simp only [Pi.neg_apply, positionCharacter, fermiPhase, p, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg, Int.cast_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem mFourierCoeff_conj_neg (F : C(UnitAddTorus (Fin 2), ℂ)) (x : Fin 2 → ℤ) :
    mFourierCoeff (fun t => star (F (-t))) x = star (mFourierCoeff F x) := by
  letI mixedTorusNeg : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := by
    constructor
    exact (measurePreserving_pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle))
      (fun _ : Fin 2 => (volume : Measure UnitAddCircle))
      (fun _ => Measure.measurePreserving_neg (volume : Measure UnitAddCircle))).map_eq
  have h (t : UnitAddTorus (Fin 2)) :
      mFourier (-x) t * star (F (-t)) = star (mFourier (-x) (-t) * F (-t)) := by
    have he := mFourier_add_argument (-x) t (-t)
    rw [add_neg_cancel, show mFourier (-x) (0 : UnitAddTorus (Fin 2)) = 1 by
      simp [mFourier]] at he
    have ht : mFourier (-x) (-t) = mFourier x t := by
      have h₁ : mFourier (-x) t * mFourier x t = 1 := by
        rw [← mFourier_add, neg_add_cancel, mFourier_zero, ContinuousMap.one_apply]
      exact mul_left_cancel₀ (by simp [mFourier]) (he.symm.trans h₁.symm)
    have hstar : star (mFourier x t) = mFourier (-x) t := (mFourier_neg (n := x) (x := t)).symm
    rw [ht, star_mul', hstar]
  simp only [mFourierCoeff, smul_eq_mul]
  calc
    _ = ∫ t : UnitAddTorus (Fin 2), star (mFourier (-x) (-t) * F (-t)) :=
      integral_congr_ae (Filter.Eventually.of_forall h)
    _ = _ := by
      change (∫ t : UnitAddTorus (Fin 2), conj (mFourier (-x) (-t) * F (-t))) =
        conj (∫ t : UnitAddTorus (Fin 2), mFourier (-x) t * F t)
      rw [integral_conj]
      exact congrArg conj (integral_neg_eq_self
        (fun t : UnitAddTorus (Fin 2) => mFourier (-x) t * F t) volume)

/-- Absolute Fourier orthogonality of distinct-color first-inner
packet factors on their common placement lattice. This is the
placement sum used to remove the mixed quadratic projection in
Claim 1, pp. 49–50. -/
theorem secondMixedPacket_hasSum_zero {γ δ : Fin 4} (hγδ : γ ≠ δ) (b g : Packet 1) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) * (packetAt b x * packetAt g x)) 0 := by
  let a := bilinearFermiShift γ δ
  let F : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun t => star (packetTorus b (-t)), by fun_prop⟩
  let G : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun t => packetTorus g (t + a), by fun_prop⟩
  have hzero (t : UnitAddTorus (Fin 2)) : star (F t) * G t = 0 := by
    by_contra hh
    obtain ⟨i, hi⟩ := bilinearFermiShift_half hγδ
    have h₁ : packetTorus b (-t) ≠ 0 := by
      intro hz
      exact hh (by simp [F, hz])
    have h₂ : packetTorus g (t + a) ≠ 0 := by
      intro hz
      exact hh (by simp [G, hz])
    have h₁' := packetTorus_norm_lt b h₁ i
    have h₂' := packetTorus_norm_lt g h₂ i
    have hA : ‖a i‖ = 1 / 2 := by
      change ‖bilinearFermiShift γ δ i‖ = _
      rw [hi]
      simpa using (AddCircle.norm_half_period_eq (p := (1 : ℝ)))
    have hn := norm_add_le ((-t) i) ((t + a) i)
    have he : (-t) i + (t + a) i = a i := by simp
    rw [he, hA] at hn
    linarith only [hn, h₁', h₂']
  have hf := F.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin 2)))
  have hg := G.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus (Fin 2)))
  have h := hasSum_prod_mFourierCoeff (F.toLp 2 volume ℂ) (G.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  change HasSum (fun x => star (mFourierCoeff F x) * mFourierCoeff G x)
    (∫ t : UnitAddTorus (Fin 2), star (F.toLp 2 volume ℂ t) * G.toLp 2 volume ℂ t) at h
  have hI : (∫ t : UnitAddTorus (Fin 2), star (F.toLp 2 volume ℂ t) * G.toLp 2 volume ℂ t) = 0 :=
    calc
      _ = ∫ _ : UnitAddTorus (Fin 2), (0 : ℂ) := by
        apply integral_congr_ae
        filter_upwards [hf, hg] with t hft hgt
        simpa only [hft, hgt] using hzero t
      _ = _ := integral_zero _ _
  rw [hI] at h
  apply ((finTwoArrowEquiv ℤ).hasSum_iff).mp
  refine h.congr_fun fun x => ?_
  change _ = star (mFourierCoeff (fun t => star (packetTorus b (-t))) x) *
    mFourierCoeff (fun t => packetTorus g (t + a)) x
  rw [mFourierCoeff_conj_neg, star_star, mFourierCoeff_translate, packetTorus_coeff,
    packetTorus_coeff, bilinearFermiShift_character]
  change (fermiPhase γ (x 0, x 1) * fermiPhase δ (x 0, x 1)) *
      (packetAt b (x 0, x 1) * packetAt g (x 0, x 1)) = _
  ring

private noncomputable def translatedInnerPacket (b : Packet 1) (y : Position) : Packet 1 where
  density p := positionCharacter (-p) y * b.density p
  smooth := by
    have h : ContDiff ℝ ∞ (fun p : Momentum => positionCharacter (-p) y) := by
      unfold positionCharacter
      have hL : ContDiff ℝ ∞
          (fun p : Momentum => (-p).1 * (y.1 : ℝ) + (-p).2 * (y.2 : ℝ)) :=
        (((contDiff_fst (𝕜 := ℝ) (n := ∞)).neg).mul contDiff_const).add
          (((contDiff_snd (𝕜 := ℝ) (n := ∞)).neg).mul contDiff_const)
      exact ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
        ((Complex.ofRealCLM.contDiff.comp hL).mul contDiff_const)
    exact h.mul b.smooth
  supported := fun p hp => b.supported (fun hz => hp (by simp [hz]))

private theorem packetAt_translatedInnerPacket (b : Packet 1) (x y : Position) :
    packetAt (translatedInnerPacket b y) x = packetAt b (x + y) := by
  simp only [packetAt, translatedInnerPacket, positionCharacter_add, mul_assoc]

/-- Mixed-color cancellation holds with arbitrary stencil offsets at
the bilinear child and arbitrary translated endpoints of its incident
lines. The Fermi character depends on the child translation. -/
theorem secondMixedShiftedPacket_hasSum_zero {γ δ : Fin 4} (hγδ : γ ≠ δ)
    (b g : Packet 1) (y u : Position) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) * (packetAt b (x + y) * packetAt g (x + u))) 0 := by
  simpa only [packetAt_translatedInnerPacket] using
    secondMixedPacket_hasSum_zero hγδ (translatedInnerPacket b y) (translatedInnerPacket g u)

/-- Every dressed first-inner-shell line is a relative inner packet.
It can therefore occupy either slot of the mixed-color convolution. -/
noncomputable def firstInnerLinePacket (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (γ : Fin 4) : Packet 1 where
  density := covarianceLift 1 (z : ℂ) γ
  smooth := covarianceLift_contDiff_of_dressingDefined hD hZ γ
  supported := fun _ h => secondFast_mem_firstInner h

theorem firstInnerLinePacket_at (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (γ : Fin 4) (x y : Position) :
    packetAt (firstInnerLinePacket z hD hZ γ) (x - y) = dressedLine 1 z (x, γ) (y, γ) := by
  simp [packetAt, firstInnerLinePacket, dressedLine, planeCovariance]

/-- Two dressed fast lines incident to a translated mixed bilinear
give zero after the relative translation is summed. -/
theorem secondMixedTwoFastLines_hasSum_zero {γ δ : Fin 4} (hγδ : γ ≠ δ)
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (y u Y U : Position) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) *
        (dressedLine 1 z (x + y, γ) (Y, γ) * dressedLine 1 z (x + u, δ) (U, δ))) 0 := by
  have h := secondMixedShiftedPacket_hasSum_zero hγδ
    (firstInnerLinePacket z hD hZ γ) (firstInnerLinePacket z hD hZ δ) (y - Y) (u - U)
  exact h.congr_fun fun x => by
    rw [← add_sub_assoc, ← add_sub_assoc, firstInnerLinePacket_at, firstInnerLinePacket_at]

/-- A dressed fast line and a retained outgoing packet have the
same mixed-color cancellation. -/
theorem secondMixedFastSlow_hasSum_zero {γ δ : Fin 4} (hγδ : γ ≠ δ)
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (g : Packet 2)
    (y u Y : Position) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) *
        (dressedLine 1 z (x + y, γ) (Y, γ) * packetAt g (x + u))) 0 := by
  let b : Packet 1 := ⟨g.density, g.smooth, fun _ hg => secondSlow_mem_firstInner (g.supported hg)⟩
  have h := secondMixedShiftedPacket_hasSum_zero hγδ (firstInnerLinePacket z hD hZ γ) b (y - Y) u
  exact h.congr_fun fun x => by
    rw [← add_sub_assoc, firstInnerLinePacket_at]
    rfl

/-- The mixed bilinear vanishes against a retained active plane wave
before the conserving torus integral. The other slot has an absolutely
summable position packet, as for a dressed shell line. -/
theorem secondMixedWave_hasSum_zero_of_summable {γ δ : Fin 4} (hγδ : γ ≠ δ)
    (b : Packet 1) (hb : Summable (packetAt b)) {k : Momentum} (hk : k ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) * (packetAt b x * positionCharacter (-k) x)) 0 := by
  let q : Fin 2 → ℝ := ![k.1 / (2 * Real.pi), k.2 / (2 * Real.pi)]
  let t : UnitAddTorus (Fin 2) := fun i => (q i : UnitAddCircle)
  let a := bilinearFermiShift γ δ
  have hk' := inner_allowedModes_abs_lt 1 hk
  have hq (i : Fin 2) : |q i| < 1 / 6 := by
    have h (v : ℝ) (hv : |v| < Real.pi / 3) : |v / (2 * Real.pi)| < 1 / 6 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_lt_iff₀ (by positivity)]
      linarith only [hv]
    fin_cases i
    · exact h _ hk'.1
    · exact h _ hk'.2
  have ht (i : Fin 2) : ‖t i‖ < 1 / 6 := by
    change ‖(q i : UnitAddCircle)‖ < 1 / 6
    rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by linarith only [hq i])]
    exact hq i
  have hz : packetTorus b (a - t) = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := bilinearFermiShift_half hγδ
    have h₁ := packetTorus_norm_lt b hn i
    have h₂ := norm_add_le ((a - t) i) (t i)
    have he : (a - t) i + t i = a i := by simp
    have hA : ‖a i‖ = 1 / 2 := by
      change ‖bilinearFermiShift γ δ i‖ = _
      rw [hi]
      simpa using (AddCircle.norm_half_period_eq (p := (1 : ℝ)))
    rw [he, hA] at h₂
    linarith only [h₁, h₂, ht i]
  have hs : Summable (mFourierCoeff (packetTorus b)) := by
    rw [show mFourierCoeff (packetTorus b) = fun x => packetAt b (x 0, x 1) from
      funext (packetTorus_coeff b)]
    exact ((finTwoArrowEquiv ℤ).summable_iff).mpr hb
  have h := hasSum_mFourier_series_apply_of_summable (f := packetTorus b) hs (a - t)
  rw [hz] at h
  apply ((finTwoArrowEquiv ℤ).hasSum_iff).mp
  refine h.congr_fun fun x => ?_
  have ht' : -t = (fun i => ((-q i : ℝ) : UnitAddCircle)) := by
    funext i
    simp [t, AddCircle.coe_neg]
  have hp : (2 * Real.pi) • (-q 0, -q 1) = -k := by
    apply Prod.ext <;> simp [q] <;> field_simp [Real.pi_ne_zero]
  have hchar : mFourier x (-t) = positionCharacter (-k) (x 0, x 1) := by
    have hh := topHorizontal_fourier_character (-x) (fun i => -q i)
    rw [neg_neg] at hh
    change mFourier x (fun i => ((-q i : ℝ) : UnitAddCircle)) =
      positionCharacter (-((2 * Real.pi) • (-q 0, -q 1))) (-x 0, -x 1) at hh
    rw [ht', hh, hp, neg_neg]
    simp only [positionCharacter, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul, mul_neg]
  change (fermiPhase γ (x 0, x 1) * fermiPhase δ (x 0, x 1)) *
      (packetAt b (x 0, x 1) * positionCharacter (-k) (x 0, x 1)) =
      mFourierCoeff (packetTorus b) x * mFourier x (a - t)
  rw [sub_eq_add_neg, mFourier_add_argument, bilinearFermiShift_character, hchar, packetTorus_coeff]
  ring

/-- Mixed-color cancellation for one fast line and an active outgoing
Fourier leg, with the other endpoint of the fast line held fixed. -/
theorem secondMixedFastWave_hasSum_zero {γ δ : Fin 4} (hγδ : γ ≠ δ)
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (y Y : Position) {k : Momentum} (hk : k ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) *
        (dressedLine 1 z (x + y, γ) (Y, γ) * positionCharacter (-k) x)) 0 := by
  let b := firstInnerLinePacket z hD hZ γ
  obtain ⟨C, hC, H⟩ := dressedLine_power_bound_of_dressingDefined hD hZ 4
  have hs : Summable (packetAt b) := by
    apply Summable.of_norm
    refine (summable_inverse_fourth.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_
    have hw : 0 < 1 + ‖realPosition x‖ := by positivity
    have h := H (x, γ) (0, γ)
    rw [show ((x, γ) : Leg).1 - ((0, γ) : Leg).1 = x by simp] at h
    have h' := (le_div_iff₀ (pow_pos hw 4)).mpr h
    rw [show packetAt b x = dressedLine 1 z (x, γ) (0, γ) by
      simpa only [sub_zero] using firstInnerLinePacket_at z hD hZ γ x 0]
    simpa only [div_eq_mul_inv] using h'
  let bp := translatedInnerPacket b (y - Y)
  have hbp : Summable (packetAt bp) := by
    rw [show packetAt bp = fun x => packetAt b (x + (y - Y)) from
      funext fun x => packetAt_translatedInnerPacket b x (y - Y)]
    exact ((Equiv.addRight (y - Y)).summable_iff).mpr hs
  exact (secondMixedWave_hasSum_zero_of_summable hγδ bp hbp hk).congr_fun fun x => by
    rw [show packetAt bp x = packetAt b (x + (y - Y)) from packetAt_translatedInnerPacket b _ _,
      ← add_sub_assoc, firstInnerLinePacket_at]

end TiltedIsing.Impl.Reference.GMT17Printed
