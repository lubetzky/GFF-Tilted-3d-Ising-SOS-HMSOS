-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyFinite
public import TiltedIsing.Impl.Dimers.TorusPressureFourier
public import TiltedIsing.External.Defs.FreeSquareTorusPMF
public import TiltedIsing.External.Defs.FreeSquareTorusMeasure
public import TiltedIsing.External.Defs.IsFreeTorusLocalLimit
public import TiltedIsing.External.Defs.IsTranslationInvariant
public import TiltedIsing.Impl.Dimers.EntropySpecific
public import TiltedIsing.Impl.Dimers.TorusPressureMatchingEquiv

import Mathlib.Tactic

/-!
# The finite Gibbs entropy identity on square honeycomb tori

The identity `log Z = H + E(log weight)` is established for the unconditioned positive torus
law from §5.1 [`sec:fat-determinant`], and the frozen `freeSquareTorusPMF`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open MeasureTheory Filter
open scoped BigOperators

/-- Translate a torus orientation matching by a quotient-lattice vector. -/
noncomputable def squareTorusTranslateMatching (n : ℕ)
    (t : HexCoord ⧸ squareHoneycombPeriod n)
    (M : SquareTorusOrientationMatching n) : SquareTorusOrientationMatching n := by
  classical
  refine ⟨fun v => M.val (v.1 - t, v.2), ?_⟩
  intro v
  have hm := M.property (v.1 - t, v.2)
  simp only [quotientNeighbor] at hm ⊢
  have hcoord : v.1 + (if v.2 then
      QuotientAddGroup.mk (honeycombOffset (M.val (v.1 - t, v.2)))
    else -QuotientAddGroup.mk (honeycombOffset (M.val (v.1 - t, v.2)))) - t =
      (v.1 - t) + (if v.2 then
        QuotientAddGroup.mk (honeycombOffset (M.val (v.1 - t, v.2)))
      else -QuotientAddGroup.mk (honeycombOffset (M.val (v.1 - t, v.2)))) := by
    abel
  rw [hcoord]
  exact hm

/-- Translation acts by a bijection on the finite set of square-torus matchings. -/
noncomputable def squareTorusTranslateEquiv (n : ℕ)
    (t : HexCoord ⧸ squareHoneycombPeriod n) :
    SquareTorusOrientationMatching n ≃ SquareTorusOrientationMatching n where
  toFun := squareTorusTranslateMatching n t
  invFun := squareTorusTranslateMatching n (-t)
  left_inv M := by
    apply Subtype.ext
    funext v
    change M.val ((v.1 - (-t)) - t, v.2) = M.val (v.1, v.2)
    congr 1
    abel
  right_inv M := by
    apply Subtype.ext
    funext v
    change M.val ((v.1 - t) - (-t), v.2) = M.val (v.1, v.2)
    congr 1
    abel

/-- Translating a matching preserves its product of orientation weights. -/
theorem squareTorusMatchingWeight_translate (n : ℕ) (w : LiquidHoneycombWeights)
    (t : HexCoord ⧸ squareHoneycombPeriod n) (M : SquareTorusOrientationMatching n) :
    squareTorusMatchingWeight w (squareTorusTranslateMatching n t M) =
      squareTorusMatchingWeight w M := by
  classical
  let e : (HexCoord ⧸ squareHoneycombPeriod n) ≃
      (HexCoord ⧸ squareHoneycombPeriod n) :=
    { toFun := fun q => q - t
      invFun := fun q => q + t
      left_inv := by intro q; simp
      right_inv := by intro q; simp }
  unfold squareTorusMatchingWeight
  change (∏ q : HexCoord ⧸ squareHoneycombPeriod n,
      planeOrientationWeight w (M.val (q - t, true))) =
    ∏ q : HexCoord ⧸ squareHoneycombPeriod n, planeOrientationWeight w (M.val (q, true))
  exact Equiv.prod_comp e (fun q : HexCoord ⧸ squareHoneycombPeriod n =>
    planeOrientationWeight w (M.val (q, true)))

/-- Orientation mass at one black vertex under the finite torus Boltzmann law. -/
noncomputable def squareTorusOrientationMass (n : ℕ) (w : LiquidHoneycombWeights)
    (q : HexCoord ⧸ squareHoneycombPeriod n) (i : Fin 3) : ℝ := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  exact ∑ M : SquareTorusOrientationMatching n,
    if M.val (q, true) = i then ((freeSquareTorusPMF n w) M).toReal else 0

/-- Entropy of the positive unconditioned square-torus Boltzmann law, in nats. -/
noncomputable def squareTorusMatchingEntropy (n : ℕ) (w : LiquidHoneycombWeights) : ℝ := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  exact shannonEntropy fun M : SquareTorusOrientationMatching n =>
    ((freeSquareTorusPMF n w) M).toReal

/-- A torus matching is determined by the orientations at its black vertices.
Each white vertex is paired to the black endpoint selected by its own orientation. -/
theorem squareTorusOrientationMatching_ext_black (n : ℕ)
    (M N : SquareTorusOrientationMatching n)
    (h : ∀ q : HexCoord ⧸ squareHoneycombPeriod n,
      M.val (q, true) = N.val (q, true)) : M = N := by
  apply Subtype.ext
  funext v
  rcases v with ⟨q, color⟩
  cases color with
  | true => exact h q
  | false =>
    let v : QuotientHexVertex (squareHoneycombPeriod n) := (q, false)
    let i := M.val v
    let b := quotientNeighbor (squareHoneycombPeriod n) v i
    have hbcolor : b.2 = true := by simp [b, v, quotientNeighbor]
    have hMb : M.val (b.1, true) = i := by
      have hm := M.property v
      simpa [b, v, i, quotientNeighbor] using hm
    have hNb : N.val (b.1, true) = i := by
      rw [← h b.1]
      exact hMb
    have hback : quotientNeighbor (squareHoneycombPeriod n) (b.1, true) i = v := by
      have hb_eq : b = (b.1, true) := Prod.ext rfl hbcolor
      have hinv := quotientNeighbor_involutive (squareHoneycombPeriod n) i v
      change quotientNeighbor (squareHoneycombPeriod n)
        (quotientNeighbor (squareHoneycombPeriod n) v i) i = v at hinv
      rw [← hb_eq]
      simpa [b, v] using hinv
    have hn := N.property (b.1, true)
    rw [hNb, hback] at hn
    exact (show M.val v = i from rfl).trans hn.symm

/-- A finite positive Boltzmann law has entropy plus mean log-weight equal to `log Z`.
This elementary identity is used for the unconditioned torus law. -/
theorem finiteBoltzmannEntropy_identity {α : Type*} [Fintype α]
    [Nonempty α]
    (W : α → ℝ) (hW : ∀ x, 0 < W x) :
    shannonEntropy (fun x => W x / ∑ y, W y) +
      ∑ x, (W x / ∑ y, W y) * Real.log (W x) = Real.log (∑ y, W y) := by
  classical
  let Z : ℝ := ∑ y, W y
  let p : α → ℝ := fun x => W x / Z
  have hZ : 0 < Z := by
    dsimp [Z]
    exact Finset.sum_pos (fun x _ => hW x) Finset.univ_nonempty
  have hp : ∀ x, 0 < p x := fun x => div_pos (hW x) hZ
  have hpsum : ∑ x, p x = 1 := by
    calc
      ∑ x, p x = (∑ x, W x) / Z := by
        simp only [p]
        rw [← Finset.sum_div]
      _ = Z / Z := by rfl
      _ = 1 := div_self hZ.ne'
  have hterm (x : α) : Real.negMulLog (p x) + p x * Real.log (W x) =
      p x * Real.log Z := by
    rw [Real.negMulLog, Real.log_div (ne_of_gt (hW x)) (ne_of_gt hZ)]
    ring
  have hsum : shannonEntropy p + ∑ x, p x * Real.log (W x) =
      (∑ x, p x) * Real.log Z := by
    unfold shannonEntropy
    rw [← Finset.sum_add_distrib]
    calc
      (∑ x, (Real.negMulLog (p x) + p x * Real.log (W x))) =
          ∑ x, p x * Real.log Z := Finset.sum_congr rfl (fun x _ => hterm x)
      _ = (∑ x, p x) * Real.log Z := by rw [Finset.sum_mul]
  simpa [p, Z, hpsum] using hsum

/-- Real-valued masses of the frozen torus PMF are the matching weights divided by the
finite partition function. -/
theorem freeSquareTorusPMF_toReal_eq_weight_div (n : ℕ) (w : LiquidHoneycombWeights)
    (M : SquareTorusOrientationMatching n) :
    ((freeSquareTorusPMF n w) M).toReal =
      squareTorusMatchingWeight w M / squareTorusPartitionFunction n w := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  letI : Nonempty (SquareTorusOrientationMatching n) :=
    ⟨squareTorusConstantMatching n⟩
  have hden :
      (∑' N : SquareTorusOrientationMatching n,
        ENNReal.ofReal (squareTorusMatchingWeight w N)).toReal =
        squareTorusPartitionFunction n w := by
    rw [tsum_fintype, ENNReal.toReal_sum]
    · simp_rw [ENNReal.toReal_ofReal (le_of_lt (squareTorusMatchingWeight_pos w _))]
      rfl
    · intro N hN
      exact ENNReal.ofReal_ne_top
  rw [freeSquareTorusPMF, PMF.normalize_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (le_of_lt (squareTorusMatchingWeight_pos w M)), ENNReal.toReal_inv, hden]
  rw [div_eq_mul_inv]

/-- The finite Gibbs identity for the frozen positive square-torus law. -/
theorem squareTorusMatchingEntropy_gibbsIdentity (n : ℕ) (w : LiquidHoneycombWeights) :
    squareTorusMatchingEntropy n w +
      ∑ M : SquareTorusOrientationMatching n,
        ((freeSquareTorusPMF n w) M).toReal *
          Real.log (squareTorusMatchingWeight w M) =
      Real.log (squareTorusPartitionFunction n w) := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  letI : Nonempty (SquareTorusOrientationMatching n) :=
    ⟨squareTorusConstantMatching n⟩
  have hprob (M : SquareTorusOrientationMatching n) :
      ((freeSquareTorusPMF n w) M).toReal =
        squareTorusMatchingWeight w M / squareTorusPartitionFunction n w :=
    freeSquareTorusPMF_toReal_eq_weight_div n w M
  rw [show squareTorusMatchingEntropy n w =
      shannonEntropy (fun M : SquareTorusOrientationMatching n =>
        squareTorusMatchingWeight w M / squareTorusPartitionFunction n w) by
        unfold squareTorusMatchingEntropy
        congr 1
        funext M
        exact hprob M]
  simp_rw [hprob]
  exact finiteBoltzmannEntropy_identity (squareTorusMatchingWeight w)
    (squareTorusMatchingWeight_pos w)

/-- The finite torus PMF is translation invariant. -/
theorem freeSquareTorusPMF_toReal_translate (n : ℕ) (w : LiquidHoneycombWeights)
    (t : HexCoord ⧸ squareHoneycombPeriod n) (M : SquareTorusOrientationMatching n) :
    ((freeSquareTorusPMF n w) (squareTorusTranslateMatching n t M)).toReal =
      ((freeSquareTorusPMF n w) M).toReal := by
  rw [freeSquareTorusPMF_toReal_eq_weight_div,
    freeSquareTorusPMF_toReal_eq_weight_div,
    squareTorusMatchingWeight_translate]

/-- Every black quotient vertex has the same finite-law orientation marginal. -/
theorem squareTorusOrientationMass_translate (n : ℕ) (w : LiquidHoneycombWeights)
    (q : HexCoord ⧸ squareHoneycombPeriod n) (i : Fin 3) :
    squareTorusOrientationMass n w q i = squareTorusOrientationMass n w 0 i := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  letI : Nonempty (SquareTorusOrientationMatching n) :=
    ⟨squareTorusConstantMatching n⟩
  let e := squareTorusTranslateEquiv n (-q)
  have heval (M : SquareTorusOrientationMatching n) :
      (e M).val (0, true) = M.val (q, true) := by
    change M.val (0 - (-q), true) = M.val (q, true)
    congr 1
    abel
  calc
    squareTorusOrientationMass n w q i =
        ∑ M : SquareTorusOrientationMatching n,
          if (e M).val (0, true) = i then
            ((freeSquareTorusPMF n w) M).toReal else 0 := by
      unfold squareTorusOrientationMass
      apply Finset.sum_congr rfl
      intro M _
      rw [heval]
    _ = ∑ M : SquareTorusOrientationMatching n,
          if M.val (0, true) = i then
            ((freeSquareTorusPMF n w) (e.symm M)).toReal else 0 := by
      simpa using Equiv.sum_comp e (fun M =>
        if M.val (0, true) = i then ((freeSquareTorusPMF n w) (e.symm M)).toReal else 0)
    _ = squareTorusOrientationMass n w 0 i := by
      unfold squareTorusOrientationMass
      have heinv (M : SquareTorusOrientationMatching n) :
          e.symm M = squareTorusTranslateMatching n q M := by
        change squareTorusTranslateMatching n (-(-q)) M =
          squareTorusTranslateMatching n q M
        rw [neg_neg]
      apply Finset.sum_congr rfl
      intro M _
      rw [heinv]
      rw [freeSquareTorusPMF_toReal_translate n w q M]

/-- The periodic plane lift of a square-torus orientation matching. -/
noncomputable def squareTorusPlaneLift (n : ℕ)
    (M : SquareTorusOrientationMatching n) : PlaneHoneycombMatching :=
  periodicMatchingToPlane
    (M.toTorus.lift_of_injective (squareHoneycombNeighbor_injective n))

/-- The value at a black vertex is the torus orientation at its quotient coordinate. -/
theorem squareTorusPlaneLift_black (n : ℕ)
    (M : SquareTorusOrientationMatching n) (p : HexCoord) :
    (squareTorusPlaneLift n M).val (blackVertex p) =
      M.val ((QuotientAddGroup.mk p, true)) := by
  change M.toTorus.orientation (quotientHex (squareHoneycombPeriod n) (blackVertex p)) = _
  rw [squareTorusOrientationMatching_toTorus_orientation]
  simp [quotientHex, blackVertex]

/-- The frozen free torus measure is the pushforward under `squareTorusPlaneLift`. -/
theorem freeSquareTorusMeasure_eq_planeLift (n : ℕ) (w : LiquidHoneycombWeights) :
    freeSquareTorusMeasure n w =
      ((freeSquareTorusPMF n w).map (squareTorusPlaneLift n)).toMeasure := by
  unfold freeSquareTorusMeasure squareTorusPlaneLift
  congr 1

/-- The orientation mass at the origin is the corresponding cylinder probability of the
periodic-plane lift used in the frozen free torus measure. -/
theorem squareTorusOriginMass_eq_measure (n : ℕ) (w : LiquidHoneycombWeights)
    (i : Fin 3) :
    squareTorusOrientationMass n w 0 i =
      (freeSquareTorusMeasure n w
        {M : PlaneHoneycombMatching | M.val (blackVertex (0, 0)) = i}).toReal := by
  classical
  let F : SquareTorusOrientationMatching n → PlaneHoneycombMatching := squareTorusPlaneLift n
  have hF : Measurable F := measurable_of_finite F
  have hs : MeasurableSet {M : PlaneHoneycombMatching |
      M.val (blackVertex (0, 0)) = i} := by
    have hcoord : Measurable (fun M : PlaneHoneycombMatching =>
        M.val (blackVertex (0, 0))) :=
      (measurable_pi_apply (blackVertex (0, 0))).comp measurable_subtype_coe
    exact (measurableSet_singleton i).preimage hcoord
  rw [freeSquareTorusMeasure_eq_planeLift]
  rw [PMF.toMeasure_map_apply F (freeSquareTorusPMF n w) _ hF hs]
  rw [(freeSquareTorusPMF n w).toMeasure_apply (measurableSet_preimage hF hs)]
  rw [tsum_fintype]
  rw [ENNReal.toReal_sum]
  · unfold squareTorusOrientationMass
    apply Finset.sum_congr rfl
    intro M _
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_setOf_eq]
    rw [squareTorusPlaneLift_black]
    have hzero : (QuotientAddGroup.mk (0, 0) :
        HexCoord ⧸ squareHoneycombPeriod n) = 0 := by
      change (QuotientAddGroup.mk (0 : HexCoord) :
        HexCoord ⧸ squareHoneycombPeriod n) = 0
      rfl
    rw [hzero]
    by_cases h : M.val (0, true) = i <;> simp [h]
  · intro M hM
    by_cases h : (F M).val (blackVertex (0, 0)) = i
    · simpa [Set.indicator_apply, Set.mem_preimage, Set.mem_setOf_eq, h] using
        PMF.apply_ne_top (freeSquareTorusPMF n w) M
    · simp [Set.indicator_apply, Set.mem_preimage, Set.mem_setOf_eq, h]

/-- The finite torus orientation marginal at the origin converges to the corresponding
one-site marginal of any local limit (§5.1 [`sec:fat-determinant`]). -/
theorem squareTorusOrientationMass_tendsto (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) (hlim : IsFreeTorusLocalLimit w μ)
    (i : Fin 3) :
    Tendsto (fun n : ℕ => squareTorusOrientationMass n w 0 i) atTop
      (nhds ((μ {M : PlaneHoneycombMatching |
        M.val (blackVertex (0, 0)) = i}).toReal)) := by
  let v₀ : HexVertex := blackVertex (0, 0)
  let S : Finset HexVertex := {v₀}
  let η : S → Fin 3 := fun _ => i
  have hset : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.1 = η v} =
      {M : PlaneHoneycombMatching | M.val v₀ = i} := by
    ext M
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      exact h ⟨v₀, by simp [S]
      ⟩
    · intro h v
      have hv : v.1 = v₀ := Finset.mem_singleton.mp v.2
      simpa [η, hv] using h
  have h := hlim S η
  rw [hset] at h
  simpa only [squareTorusOriginMass_eq_measure] using h

/-- Mean logarithmic dimer weight under the unconditioned torus law. -/
noncomputable def squareTorusMeanLogWeight (n : ℕ) (w : LiquidHoneycombWeights) : ℝ := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  exact ∑ M : SquareTorusOrientationMatching n,
    ((freeSquareTorusPMF n w) M).toReal * Real.log (squareTorusMatchingWeight w M)

theorem planeOrientationWeight_pos (w : LiquidHoneycombWeights) (i : Fin 3) :
    0 < planeOrientationWeight w i := by
  fin_cases i <;> simp [planeOrientationWeight, w.a_pos, w.b_pos, w.c_pos]

/-- The mean log weight per fundamental cell is the sum of the three orientation densities
times their log weights. -/
theorem squareTorusMeanLogWeight_density (n : ℕ) (w : LiquidHoneycombWeights) :
    squareTorusMeanLogWeight n w /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ) =
      ∑ i : Fin 3, squareTorusOrientationMass n w 0 i *
        Real.log (planeOrientationWeight w i) := by
  classical
  letI := squareTorusOrientationMatchingFintype n
  letI : Nonempty (SquareTorusOrientationMatching n) :=
    ⟨squareTorusConstantMatching n⟩
  letI : Fintype (HexCoord ⧸ squareHoneycombPeriod n) := squareHoneycombTorusFintype n
  have hlocal (q : HexCoord ⧸ squareHoneycombPeriod n) :
      (∑ M : SquareTorusOrientationMatching n,
        ((freeSquareTorusPMF n w) M).toReal *
          Real.log (planeOrientationWeight w (M.val (q, true)))) =
        ∑ i : Fin 3, squareTorusOrientationMass n w q i *
          Real.log (planeOrientationWeight w i) := by
    calc
      _ = ∑ M : SquareTorusOrientationMatching n,
          ∑ i : Fin 3,
            (if M.val (q, true) = i then ((freeSquareTorusPMF n w) M).toReal else 0) *
              Real.log (planeOrientationWeight w i) := by
        apply Finset.sum_congr rfl
        intro M _
        rw [Finset.sum_eq_single (M.val (q, true))]
        · simp
        · intro i _ hi
          simp [hi.symm]
        · simp
      _ = ∑ i : Fin 3, ∑ M : SquareTorusOrientationMatching n,
          (if M.val (q, true) = i then ((freeSquareTorusPMF n w) M).toReal else 0) *
            Real.log (planeOrientationWeight w i) := Finset.sum_comm
      _ = _ := by
        simp [squareTorusOrientationMass, Finset.sum_mul]
  have hlog (M : SquareTorusOrientationMatching n) :
      Real.log (squareTorusMatchingWeight w M) =
        ∑ q : HexCoord ⧸ squareHoneycombPeriod n,
          Real.log (planeOrientationWeight w (M.val (q, true))) := by
    unfold squareTorusMatchingWeight
    rw [Real.log_prod (fun q _ =>
      (planeOrientationWeight_pos w (M.val (q, true))).ne')]
  rw [show squareTorusMeanLogWeight n w =
      ∑ M : SquareTorusOrientationMatching n,
        ((freeSquareTorusPMF n w) M).toReal *
          Real.log (squareTorusMatchingWeight w M) by rfl]
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hlocal, squareTorusOrientationMass_translate]
  simp

/-- Local convergence gives convergence of the expected edge-energy density (§5.1 [`sec:fat-determinant`]).
-/
theorem squareTorusMeanLogWeight_density_tendsto (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) (hlim : IsFreeTorusLocalLimit w μ) :
    Tendsto
      (fun n : ℕ => squareTorusMeanLogWeight n w /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop
      (nhds (∑ i : Fin 3,
        (μ {M : PlaneHoneycombMatching |
          M.val (blackVertex (0, 0)) = i}).toReal *
          Real.log (planeOrientationWeight w i))) := by
  have hsum : Tendsto
      (fun n : ℕ => ∑ i : Fin 3,
        squareTorusOrientationMass n w 0 i * Real.log (planeOrientationWeight w i))
      atTop
      (nhds (∑ i : Fin 3,
        (μ {M : PlaneHoneycombMatching |
          M.val (blackVertex (0, 0)) = i}).toReal *
          Real.log (planeOrientationWeight w i))) := by
    refine tendsto_finsetSum Finset.univ ?_
    intro i hi
    exact (squareTorusOrientationMass_tendsto w μ hlim i).mul_const
      (Real.log (planeOrientationWeight w i))
  simpa only [squareTorusMeanLogWeight_density] using hsum

/-- Entropy is continuous under coordinatewise convergence of a finite probability law.
This is the finite-alphabet continuity step used to pass the local-cylinder convergence to
block entropies. -/
theorem finiteShannonEntropy_tendsto {α : Type*} [Fintype α]
    (p : ℕ → α → ℝ) (q : α → ℝ)
    (h : ∀ a, Tendsto (fun n => p n a) atTop (nhds (q a))) :
    Tendsto (fun n => shannonEntropy (p n)) atTop (nhds (shannonEntropy q)) := by
  have hterm (a : α) :
      Tendsto (fun n => Real.negMulLog (p n a)) atTop
        (nhds (Real.negMulLog (q a))) :=
    (Real.continuous_negMulLog.tendsto (q a)).comp (h a)
  simpa only [shannonEntropy] using tendsto_finsetSum Finset.univ (fun a _ => hterm a)

/-- Local convergence of the positive square-torus laws implies convergence of every fixed
rectangle's matching-record entropy (the proof of Lemma 5.3 [`lem:entropy-patch`]). The entropy here is the entropy of the
block record under the finite torus law, not the entropy of its periodic plane lift as a whole. -/
theorem squareTorusRectangleEntropy_tendsto (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) (hlim : IsFreeTorusLocalLimit w μ)
    (L : ℕ) :
    Tendsto
      (fun n => matchingRectangleEntropy (freeSquareTorusMeasure n w) L L)
      atTop (nhds (matchingRectangleEntropy μ L L)) := by
  let S := entropyRectangle L L
  let p : ℕ → (S → Fin 3) → ℝ := fun n =>
    finiteRecordLaw (freeSquareTorusMeasure n w) (matchingRecord S)
  let q : (S → Fin 3) → ℝ :=
    finiteRecordLaw μ (matchingRecord S)
  have hevent (η : S → Fin 3) :
      matchingRecord S ⁻¹' {η} =
        {T : PlaneHoneycombMatching | ∀ v : S, T.val v.1 = η v} := by
    ext T
    change (fun v : S => T.val v.1) = η ↔ ∀ v : S, T.val v.1 = η v
    simp only [funext_iff]
  have hmass (η : S → Fin 3) :
      Tendsto (fun n => p n η) atTop (nhds (q η)) := by
    have h := hlim S η
    have hp (n : ℕ) : p n η =
        ((freeSquareTorusMeasure n w)
          {T : PlaneHoneycombMatching | ∀ v : S, T.val v.1 = η v}).toReal := by
      simp [p, finiteRecordLaw, Measure.real, hevent]
    have hq : q η =
        (μ {T : PlaneHoneycombMatching | ∀ v : S, T.val v.1 = η v}).toReal := by
      simp [q, finiteRecordLaw, Measure.real, hevent]
    simpa only [hp, hq] using h
  have he := finiteShannonEntropy_tendsto p q hmass
  simpa [p, q, S, matchingRectangleEntropy, matchingRecordEntropy,
    recordEntropy, finiteRecordLaw] using he

/-- Squeeze lemma for a torus entropy using fixed-block bounds. `block L` is the normalized
entropy of an L-square, and `err L` is its collar correction. This isolates the limiting step
after the finite Gibbs and collar estimates. -/
theorem tendsto_of_block_collar_entropy_bounds
    (x block err : ℕ → ℝ) (h : ℝ)
    (hblock : Tendsto block atTop (nhds h))
    (herr : Tendsto err atTop (nhds 0))
    (hupper : ∀ L, 0 < L → ∀ᶠ n in atTop, x n ≤ block L)
    (hlower : ∀ L, 0 < L → ∀ᶠ n in atTop, block L - err L ≤ x n) :
    Tendsto x atTop (nhds h) := by
  have hlowBlock : Tendsto (fun L => block L - err L) atTop (nhds h) := by
    simpa using hblock.sub herr
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have hEventually := hlowBlock.eventually (lt_mem_nhds ha)
    have hPositive := eventually_gt_atTop 0
    obtain ⟨L, hLbound, hLpositive⟩ := (hEventually.and hPositive).exists
    filter_upwards [hlower L hLpositive] with n hn
    exact lt_of_lt_of_le hLbound hn
  · intro b hb
    have hEventually := hblock.eventually (gt_mem_nhds hb)
    have hPositive := eventually_gt_atTop 0
    obtain ⟨L, hLbound, hLpositive⟩ := (hEventually.and hPositive).exists
    filter_upwards [hupper L hLpositive] with n hn
    exact hn.trans_lt hLbound

/-- The finite torus entropy per black vertex.  The quotient torus has one black vertex per
fundamental cell. -/
@[expose] noncomputable def squareTorusEntropyPerCell (n : ℕ)
    (w : LiquidHoneycombWeights) : ℝ :=
  squareTorusMatchingEntropy n w /
    (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ)

/-- The plane block entropy per fundamental cell at side length `L`. -/
@[expose] noncomputable def planeBlockEntropyPerCell
    (μ : Measure PlaneHoneycombMatching) (L : ℕ) : ℝ :=
  matchingRectangleEntropy μ L L / (L : ℝ)^2

/-- The one-cell square collar correction, normalized by block area. -/
@[expose] noncomputable def squareTorusCollarDensityError (L : ℕ) : ℝ :=
  (4 * Real.log 3) / (L : ℝ) + (4 * Real.log 3) / (L : ℝ)^2

/-- For positive block side `L`, this is exactly the `(4L+4) log 3 / L²` collar loss. -/
theorem squareTorusCollarDensityError_eq (L : ℕ) (hL : 0 < L) :
    squareTorusCollarDensityError L =
      ((4 * (L : ℝ) + 4) * Real.log 3) / (L : ℝ)^2 := by
  rw [squareTorusCollarDensityError]
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  field_simp
  <;> ring

/-- The explicit collar term `(4L+4) log 3 / L²` tends to zero. -/
theorem squareTorusCollarDensityError_tendsto :
    Tendsto squareTorusCollarDensityError atTop (nhds 0) := by
  have hinv : Tendsto (fun L : ℕ => (L : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun L : ℕ => (L : ℝ)⁻¹ ^ 2) atTop (nhds 0) := by
    simpa using hinv.pow 2
  change Tendsto (fun L : ℕ =>
    (4 * Real.log 3) / (L : ℝ) + (4 * Real.log 3) / (L : ℝ)^2)
      atTop (nhds 0)
  simpa [div_eq_mul_inv, inv_pow] using
    (hinv.const_mul (4 * Real.log 3)).add
      (hinv2.const_mul (4 * Real.log 3))

/-- Once the finite torus upper tiling bound and the lower collar Markov bound are established,
the torus entropy per cell converges to the reviewed square-block specific entropy.  The two
eventual inequalities are deliberately explicit inputs here: this is a squeeze helper, not a
claim that the geometric tiling or the finite-volume Markov property has already been proved
(the proof of Lemma 5.3 [`lem:entropy-patch`] and the entropy route of the free-liquid entropy–pressure input). -/
theorem squareTorusMatchingEntropy_tendsto_of_blockBounds
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (hμ : IsTranslationInvariant μ)
    (hupper : ∀ L, 0 < L → ∀ᶠ n in atTop,
      squareTorusEntropyPerCell n w ≤ planeBlockEntropyPerCell μ L)
    (hlower : ∀ L, 0 < L → ∀ᶠ n in atTop,
      planeBlockEntropyPerCell μ L - squareTorusCollarDensityError L ≤
        squareTorusEntropyPerCell n w) :
    Tendsto (fun n : ℕ => squareTorusEntropyPerCell n w) atTop
      (nhds (matchingSpecificEntropy μ)) := by
  have hblock : Tendsto (planeBlockEntropyPerCell μ) atTop
      (nhds (matchingSpecificEntropy μ)) :=
    (entropyPatch_block_entropy_lower_bound μ hμ).1
  exact tendsto_of_block_collar_entropy_bounds
    (fun n => squareTorusEntropyPerCell n w)
    (planeBlockEntropyPerCell μ)
    squareTorusCollarDensityError
    (matchingSpecificEntropy μ)
    hblock squareTorusCollarDensityError_tendsto hupper hlower

/-!
### Statement — `squareTorusMatchingEntropy_tendsto_of_blockBounds`

Lean statement, verbatim:

```lean
theorem squareTorusMatchingEntropy_tendsto_of_blockBounds
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (hμ : IsTranslationInvariant μ)
    (hupper : ∀ L, 0 < L → ∀ᶠ n in atTop,
      squareTorusEntropyPerCell n w ≤ planeBlockEntropyPerCell μ L)
    (hlower : ∀ L, 0 < L → ∀ᶠ n in atTop,
      planeBlockEntropyPerCell μ L - squareTorusCollarDensityError L ≤
        squareTorusEntropyPerCell n w) :
    Tendsto (fun n : ℕ => squareTorusEntropyPerCell n w) atTop
      (nhds (matchingSpecificEntropy μ))
```

- Torus entropy per fundamental cell: `squareTorusEntropyPerCell n w`.
- Fixed square block entropy per cell: `planeBlockEntropyPerCell μ L`.
- One-cell collar loss: `squareTorusCollarDensityError L`, equal for positive `L` to
  `(4L+4) log 3 / L²`.
- Translation-invariant probability law: `[IsProbabilityMeasure μ]` and `hμ`, used for the
  square-block entropy limit.
- Upper tiling and lower collar estimates: `hupper` and `hlower`; these are the remaining
  finite-torus entropy comparisons, not proved by this squeeze helper.
- Conclusion: normalized finite-torus matching entropy converges to `matchingSpecificEntropy μ`.
-/

/-!
### Statement — `squareTorusRectangleEntropy_tendsto`

Lean statement, verbatim:

```lean
theorem squareTorusRectangleEntropy_tendsto (w : LiquidHoneycombWeights)
    (μ : Measure PlaneHoneycombMatching) (hlim : IsFreeTorusLocalLimit w μ)
    (L : ℕ) :
    Tendsto
      (fun n => matchingRectangleEntropy (freeSquareTorusMeasure n w) L L)
      atTop (nhds (matchingRectangleEntropy μ L L))
```

- Finite-torus law: `freeSquareTorusMeasure n w`.
- Fixed block size: `L`; its data are the black orientations on `entropyRectangle L L`.
- Local convergence: `hlim`, applied to every assignment on that finite rectangle.
- Conclusion: convergence of the finite-alphabet entropy, by continuity of `Real.negMulLog`.
-/

/-!
### Statement — `squareTorusOrientationMatching_ext_black`

Lean statement, verbatim:

```lean
theorem squareTorusOrientationMatching_ext_black (n : ℕ)
    (M N : SquareTorusOrientationMatching n)
    (h : ∀ q : HexCoord ⧸ squareHoneycombPeriod n,
      M.val (q, true) = N.val (q, true)) : M = N
```

- Torus matchings: `M` and `N` on the same quotient honeycomb.
- Agreement on all black quotient vertices: `h`.
- Conclusion: equality of the entire orientation matching; white orientations follow from the
  unique paired black endpoint and the involutive neighbor map.
-/

/-!
### Statement — `tendsto_of_block_collar_entropy_bounds`

Lean statement, verbatim:

```lean
theorem tendsto_of_block_collar_entropy_bounds
    (x block err : ℕ → ℝ) (h : ℝ)
    (hblock : Tendsto block atTop (nhds h))
    (herr : Tendsto err atTop (nhds 0))
    (hupper : ∀ L, 0 < L → ∀ᶠ n in atTop, x n ≤ block L)
    (hlower : ∀ L, 0 < L → ∀ᶠ n in atTop, block L - err L ≤ x n) :
    Tendsto x atTop (nhds h)
```

- Normalized block entropy: `block L`, converging to `h`.
- Collar correction: `err L`, tending to zero.
- Upper and lower torus estimates: `hupper` and `hlower`, eventually in torus size for each
  fixed positive `L`.
- Conclusion: the normalized torus entropy converges to `h` once those estimates are proved.
- This is an analytic helper; it does not establish the finite-torus entropy estimates.
-/

/-- Per-cell finite Gibbs identity, with one black vertex per fundamental cell
(§5.1 [`sec:fat-determinant`]). -/
theorem squareTorusGibbsIdentity_perCell (n : ℕ) (w : LiquidHoneycombWeights) :
    Real.log (squareTorusPartitionFunction n w) /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ) =
      squareTorusMatchingEntropy n w /
          (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ) +
        squareTorusMeanLogWeight n w /
          (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ) := by
  have h := squareTorusMatchingEntropy_gibbsIdentity n w
  have hid : squareTorusMatchingEntropy n w + squareTorusMeanLogWeight n w =
      Real.log (squareTorusPartitionFunction n w) := by
    simpa [squareTorusMeanLogWeight] using h
  calc
    _ = (squareTorusMatchingEntropy n w + squareTorusMeanLogWeight n w) /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ) := by rw [← hid]
    _ = _ := by ring

/-- Conditional reduction of the entropy–pressure identity to the two torus limits.
The edge-energy term has already been derived from local convergence above; the remaining
entropy limit is the block/collar comparison, and the pressure limit is the torus determinant
asymptotic packet (§5.1 [`sec:fat-determinant`]). -/
theorem freeLiquidEntropyPressure_of_torus_limits
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (_htranslation : IsTranslationInvariant μ)
    (hlim : IsFreeTorusLocalLimit w μ)
    (hpressure : Tendsto
      (fun n : ℕ => Real.log (squareTorusPartitionFunction n w) /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (freeDimerPressure w)))
    (hentropy : Tendsto
      (fun n : ℕ => squareTorusMatchingEntropy n w /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (matchingSpecificEntropy μ))) :
    freeDimerPressure w = matchingSpecificEntropy μ +
      ∑ i : Fin 3,
        μ.real {T | T.val (blackVertex (0, 0)) = i} *
          Real.log (planeOrientationWeight w i) := by
  let eμ := ∑ i : Fin 3,
      (μ {T : PlaneHoneycombMatching | T.val (blackVertex (0, 0)) = i}).toReal *
        Real.log (planeOrientationWeight w i)
  have henergy := squareTorusMeanLogWeight_density_tendsto w μ hlim
  have hsum : Tendsto
      (fun n : ℕ => squareTorusMatchingEntropy n w /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ) +
        squareTorusMeanLogWeight n w /
          (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (matchingSpecificEntropy μ + eμ)) := by
    simpa [eμ] using hentropy.add henergy
  have hpressure' : Tendsto
      (fun n : ℕ => squareTorusMatchingEntropy n w /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ) +
        squareTorusMeanLogWeight n w /
          (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (freeDimerPressure w)) := by
    refine hpressure.congr' ?_
    filter_upwards [] with n
    exact squareTorusGibbsIdentity_perCell n w
  have hEq := tendsto_nhds_unique hpressure' hsum
  simpa [eμ, measureReal_def] using hEq

/-!
### Statement — `freeLiquidEntropyPressure_of_torus_limits`

Lean statement, verbatim:

```lean
theorem freeLiquidEntropyPressure_of_torus_limits
    (w : LiquidHoneycombWeights) (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (_htranslation : IsTranslationInvariant μ)
    (hlim : IsFreeTorusLocalLimit w μ)
    (hpressure : Tendsto
      (fun n : ℕ => Real.log (squareTorusPartitionFunction n w) /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (freeDimerPressure w)))
    (hentropy : Tendsto
      (fun n : ℕ => squareTorusMatchingEntropy n w /
        (Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) : ℝ))
      atTop (nhds (matchingSpecificEntropy μ))) :
    freeDimerPressure w = matchingSpecificEntropy μ +
      ∑ i : Fin 3,
        μ.real {T | T.val (blackVertex (0, 0)) = i} *
          Real.log (planeOrientationWeight w i)
```

- Weights and limit measure: `w`, `μ`, and `[IsProbabilityMeasure μ]`.
- Translation invariance: `_htranslation`; the proof uses no stronger invariance.
- Local convergence: `hlim`, used to prove the one-site orientation-mass and mean-log-weight limits.
- Torus pressure limit: `hpressure`; this is the separate determinant asymptotic.
- Torus entropy limit: `hentropy`; this is the separate block/collar comparison.
- Conclusion: the free entropy–pressure identity, with weights 0,1,2 equal to c,b,a.
- This is a conditional reduction helper, not the discharged `FreeLiquidEntropyPressureInput`.
  The two limit hypotheses are proof ingredients and must be removed by their separate proofs.
-/

end TiltedIsing.Impl.Dimers

end

