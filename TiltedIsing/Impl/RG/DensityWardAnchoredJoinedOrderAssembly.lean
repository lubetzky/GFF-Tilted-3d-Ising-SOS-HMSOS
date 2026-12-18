-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredJoinedBirthSum
public import TiltedIsing.Impl.RG.DensityWardAnchoredGroupedLimit

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Sum the UV and earlier-shell measures at each terminal order. The
common finite-volume cutoff for the birth reads gives the signed graph
of the actual absorbed joint mark on that same cutoff. -/
theorem wardAnchoredJoinedOrders_of_birthOrders
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : ℝ → Option (Fin j) → ℕ → VectorMeasure (Pos 0 2) ℂ)
    (V : Option (Fin j) → ℕ → VectorMeasure (Pos 0 2) ℂ)
    (B : Option (Fin j) → ℕ → ℝ≥0∞) (hB : ∀ t, (∑' r, B t r) ≠ ⊤)
    (hDom : ∀ᶠ L in atTop, ∀ t r, (U L t r).variation univ ≤ B t r)
    (hLim : ∀ t r, Tendsto (fun L => (U L t r).etvDist (V t r)) atTop (𝓝 0)) :
    let c := packet7InitialRadius D
    let mode (L : ℝ) (n : ℤ × ℤ) : Pos 0 2 :=
      let p := packet7C3WardPeriodicMode (c/2*L) n
      Sum.elim Fin.elim0 (fun k => if k = 0 then -p else p)
    let A L (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1)
    let R := nativeReceivingTransfer D g
    let J L n (t : Option (Fin j)) := t.elim (sourceRemainderEvolution (R L) 0 j (A L n 0).2.2)
      (fun t => sourceRemainderEvolution (R L) (t.val+1) j
        (nativeReceivingPairStep D g L t.val (A L n t.val).2.1 ((A L n t.val).1, 0)).2)
    let graph L r (x : Alg (irDim c L)) := p8Graph c L (nativeReceivingCovariance D g L j) r
      (Fin.lastCases (rescaleEven (nativeDivisor D g j)⁻¹ x) (fun _ : Fin r => p8Exponent D g L j)) scalarPart
    (∀ᶠ L in atTop, ∀ n, (∀ t, parityMap _ (J L n t) = J L n t) ∧
      ∀ t r, p8IndexedFourierChildReadout (U L t r) (mode L n) = ((L : ℂ)^2)⁻¹ * graph L r (J L n t)) →
    ∃ (μ : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
      (E : ℕ → ℝ≥0∞), (∑' r, E r) ≠ ⊤ ∧
      (∀ᶠ L in atTop, ∀ r, (μ L r).variation univ ≤ E r) ∧
      (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) atTop (𝓝 0)) ∧
      ∀ᶠ L in atTop, ∀ n r, p8IndexedFourierChildReadout (μ L r) (mode L n) =
        ((L : ℂ)^2)⁻¹ * graph L r (A L n j).2.2 := by
  classical
  intro c mode A R J graph hRead
  let μ (L : ℝ) (r : ℕ) := ∑ t, U L t r
  let ν (r : ℕ) := ∑ t, V t r
  let E (r : ℕ) := ∑ t, B t r
  have hE : (∑' r, E r) ≠ ⊤ := by
    dsimp only [E]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact ENNReal.sum_ne_top.2 (fun t _ => hB t)
  refine ⟨μ, ν, E, hE, ?_, ?_, ?_⟩
  · filter_upwards [hDom] with L hL r
    have h := VectorMeasure.variation_finsetSum_le Finset.univ (fun t => U L t r) univ
    refine (by simpa only [Measure.finsetSum_apply] using h :
      (μ L r).variation univ ≤ ∑ t, (U L t r).variation univ).trans ?_
    exact Finset.sum_le_sum fun t _ => hL t r
  · intro r
    have hSum : Tendsto (fun L => ∑ t, (U L t r).etvDist (V t r)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun t _ => hLim t r)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun _ => bot_le) ?_
    intro L
    have h := VectorMeasure.variation_finsetSum_le Finset.univ (fun t => U L t r - V t r) univ
    simpa only [μ, ν, VectorMeasure.etvDist, ← Finset.sum_sub_distrib,
      Measure.finsetSum_apply] using h
  · filter_upwards [hDom,hRead] with L hL hReadL n r
    let F (x : Pos 0 2) := ∏ k, o4WardSamplingPhase (mode L n k) (x k)
    have hF : Measurable F := Finset.measurable_prod _ (fun k _ =>
      (o4WardSamplingPhase_continuous (mode L n k)).measurable.comp (measurable_pi_apply k))
    have hInt (t : Option (Fin j)) : (U L t r).Integrable F := by
      let : IsFiniteMeasure (U L t r).variation :=
        ⟨(hL t r).trans_lt ((ENNReal.le_tsum r).trans_lt (hB t).lt_top)⟩
      exact Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        simp [F, o4WardSamplingPhase_norm])
    calc
      _ = ∑ t, p8IndexedFourierChildReadout (U L t r) (mode L n) :=
        VectorMeasure.integral_finsetSum_vectorMeasure (fun t _ => hInt t)
      _ = ((L : ℂ)^2)⁻¹ * ∑ t, graph L r (J L n t) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => (hReadL n).2 t r
      _ = _ := by rw [← wardAbsorbedMarks_jointGraph_eq_sum_birthGraphs D g L w w
        (Pi.single (-n) 1) (Pi.single n 1) j r (hReadL n).1]

/-- Each birth produces its order table on positive periods. Extending
the tables to real periods and intersecting finitely many birth events
preserves the single cutoff for joint parity and all terminal orders. -/
theorem wardAnchoredJoinedOrders_of_positiveBirthOrders
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    let c := packet7InitialRadius D
    let mode (L : ℝ) (n : ℤ × ℤ) : Pos 0 2 :=
      let p := packet7C3WardPeriodicMode (c/2*L) n
      Sum.elim Fin.elim0 (fun k => if k = 0 then -p else p)
    let A L (n : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (Pi.single (-n) 1) (Pi.single n 1)
    let R := nativeReceivingTransfer D g
    let J L n (t : Option (Fin j)) := t.elim (sourceRemainderEvolution (R L) 0 j (A L n 0).2.2)
      (fun t => sourceRemainderEvolution (R L) (t.val+1) j
        (nativeReceivingPairStep D g L t.val (A L n t.val).2.1 ((A L n t.val).1, 0)).2)
    let graph L r (x : Alg (irDim c L)) := p8Graph c L (nativeReceivingCovariance D g L j) r
      (Fin.lastCases (rescaleEven (nativeDivisor D g j)⁻¹ x) (fun _ : Fin r => p8Exponent D g L j)) scalarPart
    let even (L : ℝ) (n : ℤ × ℤ) (t : Option (Fin j)) : Prop := parityMap _ (J L n t) = J L n t
    let Side := Ioi (0 : ℝ)
    let l : Filter Side := comap Subtype.val atTop
    (∀ (t : Option (Fin j)), ∃ (U : Side → ℕ → VectorMeasure (Pos 0 2) ℂ)
      (V : ℕ → VectorMeasure (Pos 0 2) ℂ) (B : ℕ → ℝ≥0∞), (∑' r, B r) ≠ ⊤ ∧
      (∀ L r, (U L r).variation univ ≤ B r) ∧
      (∀ r, Tendsto (fun L => (U L r).etvDist (V r)) l (𝓝 0)) ∧
      ∀ᶠ (L : Side) in l, ∀ n : ℤ × ℤ, even L.val n t ∧
        ∀ r, p8IndexedFourierChildReadout (U L r) (mode L.val n) =
          ((L.val : ℂ)^2)⁻¹ * graph L.val r (J L.val n t)) →
    ∃ (μ : ℝ → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
      (E : ℕ → ℝ≥0∞), (∑' r, E r) ≠ ⊤ ∧
      (∀ᶠ L in atTop, ∀ r, (μ L r).variation univ ≤ E r) ∧
      (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) atTop (𝓝 0)) ∧
      ∀ᶠ L in atTop, ∀ n : ℤ × ℤ,
        parityMap _ (A L n j).2.2 = (A L n j).2.2 ∧
        ∀ r, p8IndexedFourierChildReadout (μ L r) (mode L n) =
          ((L : ℂ)^2)⁻¹ * graph L r (A L n j).2.2 := by
  intro c mode A R J graph even Side l h
  choose U V B hB hDom hLim hRead using h
  let U' (L : ℝ) (t : Option (Fin j)) :=
    Function.extend (Subtype.val : Side → ℝ) (U t) 0 L
  have hExtend (L : Side) (t : Option (Fin j)) : U' L.val t = U t L :=
    Subtype.val_injective.extend_apply _ _ _
  have hTop : map (Subtype.val : Side → ℝ) l = atTop := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact eventually_gt_atTop 0
  have hDom' : ∀ᶠ L in atTop, ∀ t r, (U' L t r).variation univ ≤ B t r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL t r
    rw [show U' L t = U t ⟨L,hL⟩ from hExtend ⟨L,hL⟩ t]
    exact hDom t ⟨L,hL⟩ r
  have hLim' t r : Tendsto (fun L => (U' L t r).etvDist (V t r)) atTop (𝓝 0) := by
    rw [← hTop, tendsto_map'_iff]
    exact (hLim t r).congr fun L => by simp only [Function.comp_apply,hExtend]
  have hRead' : ∀ᶠ L in atTop, ∀ n,
      (∀ t, even L n t) ∧ ∀ t r, p8IndexedFourierChildReadout (U' L t r) (mode L n) =
        ((L : ℂ)^2)⁻¹ * graph L r (J L n t) := by
    rw [← hTop, eventually_map]
    have hall := (eventually_all (ι := Option (Fin j))).2 hRead
    filter_upwards [hall] with L hL n
    exact ⟨fun t => (hL t n).1, fun t r => by simpa only [hExtend] using (hL t n).2 r⟩
  obtain ⟨μ,ν,E,hE,hMass,hLimit,hFourier⟩ :=
    wardAnchoredJoinedOrders_of_birthOrders D g w j U' V B hB hDom' hLim' hRead'
  refine ⟨μ,ν,E,hE,hMass,hLimit,?_⟩
  filter_upwards [hRead',hFourier] with L hL hF n
  have hSum : (A L n j).2.2 = ∑ t, J L n t := by
    rw [Fintype.sum_option]
    change _ = _ + ∑ t : Fin j, sourceRemainderEvolution (R L) (t.val+1) j
      (nativeReceivingPairStep D g L t.val (A L n t.val).2.1 ((A L n t.val).1, 0)).2
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => sourceRemainderEvolution (R L) (t+1) j
      (nativeReceivingPairStep D g L t (A L n t).2.1 ((A L n t).1, 0)).2)]
    exact wardAbsorbedMarks_joint_eq_signedBirthSum D g L w w (Pi.single (-n) 1) (Pi.single n 1) j
  refine ⟨?_, hF n⟩
  rw [hSum, map_sum]
  exact Finset.sum_congr rfl fun t _ => (hL n).1 t

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
