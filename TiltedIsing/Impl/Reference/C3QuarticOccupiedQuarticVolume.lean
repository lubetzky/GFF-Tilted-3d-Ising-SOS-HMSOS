-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedFixedQuarticLimit
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedVolumeCarrier
import TiltedIsing.Impl.Reference.C3QuarticOccupiedVolumeSum
import TiltedIsing.Impl.Reference.C3QuarticOccupiedVolumeMoment
import TiltedIsing.Impl.Reference.C3QuarticOccupiedAritySum
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import Mathlib.Tactic

/-! # The volume limit of the occupied quartic logarithm at fixed arity -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The physical quartic readout of an exterior coefficient at the lowest
antiperiodic mode, extended by zero until that mode is in the carrier. -/
@[expose] noncomputable def packet7C3QuarticLogReadout (c L : ℝ) :
    Alg (irDim c L) →ₗ[ℂ] ℂ :=
  if h : ((0,0) : ℤ × ℤ) ∈ irModes c L then
    (L : ℂ)^6 • (basis _).coord ((packet7C3OccupiedQuarticSupport c L h).map (phiEmb _))
  else 0

/-- Total-variation convergence and a degree and coupling-order reserve
permit the signed quartic volume limit through all labelled rows at fixed
arity. The finite logarithm keeps the original ordered activity factorial. -/
theorem packet7C3OccupiedLog_quartic_positiveArity_tendsto_of_volumeMoments
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z t : ℂ)
    (hz : ‖z‖ ≤ 1/2) (Γ η A γ B : ℝ)
    (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (hγ : 0 < γ) (ht : ‖t‖ < γ) (hB : 0 ≤ B)
    (hGram : (packet7C3Parameters G).sqrtDisc *
      (2 * (192*2/(Real.pi^2*(packet7C3Parameters G).sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ᶠ L in atTop, ∀ hT : 0 < s*L, letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      ∀ w, ENNReal.ofReal (packet7C3Parameters G).sqrtDisc *
        (∫⁻ y, packet7C3WardVacuumEdgeMass (packet7C3Parameters G) 2 (s*L) j z w y ∂volume) ≤
          ENNReal.ofReal η)
    (μ : ℝ → (x : Packet7C3UnboundedOccupiedVertex) →
      VectorMeasure ((Fin x.1.val ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : (x : Packet7C3UnboundedOccupiedVertex) →
      VectorMeasure ((Fin x.1.val ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L x, IsFiniteMeasure (μ L x).variation]
    (hμ : ∀ x, Tendsto (fun L => (μ L x - ν x).variation univ) atTop (𝓝 0))
    (hMoment : ∀ᶠ L in atTop, ∀ x,
      Integrable (fun p => 1 + ‖p‖^2) (μ L x).variation ∧
      (∫ p, (1 + ‖p‖^2) ∂(μ L x).variation) ≤ B / ((8*A)^x.1.val * γ^(x.2.2+1)))
    (V : (L : ℝ) → Alg (irDim (2*s) L))
    (hInput : ∀ᶠ L in atTop, ∀ hT : 0 < s*L,
      letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
      ∀ l : Alg (irDim (2*s) L) →ₗ[ℂ] ℂ,
        HasSum (fun x : Packet7C3OccupiedVertex (4*irDim (2*s) L) =>
          let y := (packet7C3OccupiedVertex_equivRestricted (4*irDim (2*s) L) x).val
          l (if Even y.1.val then t^(y.2.2+1) •
            packet7C3WardOccupiedPolynomial (2*s) L (s*L) a y.2.1 (μ L y) else 0)) (l (V L)))
    (r : ℕ) :
    let P := packet7C3Parameters G
    let F L := packet7C3QuarticLogReadout (2*s) L
      (stepLogCoefficient (packet7C3WardShellVacuumCovariance P (2*s) L j z)
        (substitute (V L)) (r+1))
    Tendsto F atTop (𝓝 (limUnder atTop F)) := by
  classical
  intro P F
  let c := 2*s
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let J := Fin (r+1) → Packet7C3UnboundedOccupiedVertex
  let f (x : J) (i : Fin (r+1)) := (x i).1.val
  let q (x : J) := ∏ i, t^((x i).2.2+1)
  let M (x : Packet7C3UnboundedOccupiedVertex) := B / ((8*A)^x.1.val * γ^(x.2.2+1))
  let row (L : ℝ) (x : J) : ℂ :=
    if h : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes c L then
      letI _positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
      if ∀ i, Even (f x i) then
        q x * ((L : ℂ)^6 * packet7C3OccupiedCumulantReadout
          (packet7C3WardShellVacuumCovariance P c L j z)
          ((monomialBasis _).coord (packet7C3OccupiedQuarticSupport c L h.2)) (fun i =>
            packet7C3WardOccupiedPolynomial c L (s*L) a (x i).2.1 (μ L (x i))))
      else 0
    else 0
  have hApos : 0 < A := (by positivity : 0 < 1 + 4 * Real.sqrt Γ).trans_le hA
  have hM (x : Packet7C3UnboundedOccupiedVertex) : 0 ≤ M x := by dsimp only [M]; positivity
  let finiteNu (x : Packet7C3UnboundedOccupiedVertex) : IsFiniteMeasure (ν x).variation :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
      ((packet7C3_positionMoment_le_of_variation_tendsto (fun L => μ L x) (ν x)
        (M x) (hM x) (hμ x) (hMoment.mono fun L h => h x)).1.mono'
        (aestronglyMeasurable_const (b := (1 : ℝ))) (Eventually.of_forall fun p => by simp))
  have hc : 0 < c := mul_pos zero_lt_two hs
  have hNear : ∀ᶠ L : ℝ in atTop, 0 < L ∧ ((0,0) : ℤ × ℤ) ∈ irModes c L :=
    (eventually_gt_atTop (0 : ℝ)).and (eventually_minimalMode_mem c hc (Or.inl rfl))
  have hRowLimit (x : J) : Tendsto (fun L => row L x) atTop (𝓝 (limUnder atTop fun L => row L x)) := by
    suffices ∃ b, Tendsto (fun L => row L x) atTop (𝓝 b) by
      obtain ⟨b,hb⟩ := this
      rwa [hb.limUnder_eq]
    by_cases hx : ∀ i, Even (f x i)
    · have htend := packet7C3OccupiedCumulant_quartic_tendsto_of_variation
        G s hs j z hz (fun i => (x i).2.1) hx (fun L i => μ L (x i)) (fun i => ν (x i))
        (fun i => hμ (x i)) Γ η hGram hEdge
      refine ⟨_, (htend.const_mul (q x)).congr' ?_⟩
      filter_upwards [hNear] with L hL
      have hMode : 0 < s*L ∧ ((0,0) : ℤ × ℤ) ∈ irModes (2*s) L := ⟨mul_pos hs hL.1,hL.2⟩
      simp only [row, dite_eq_left (And.intro (mul_pos hs hL.1) hL.2), dite_eq_left hMode,
        ite_eq_left hx, P, c, a]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hNear] with L hL
      simp only [row, dite_eq_left (And.intro (mul_pos hs hL.1) hL.2), ite_eq_right hx]
  let K := (24 * P.discriminant) * (packet7C3OccupiedArityFactor r Γ η)
  have hDisc := P.discriminant_pos
  have hΓpos := zero_lt_one.trans_le hΓ
  have hFactor := packet7C3OccupiedArityFactor_nonneg r hΓpos hη
  have h24 : 0 ≤ 24 * P.discriminant := mul_nonneg (by norm_num) hDisc.le
  have hK : 0 ≤ K := mul_nonneg h24 hFactor
  have hDom : ∀ᶠ L : ℝ in atTop, ∀ x : J,
      ‖row L x‖ ≤ (K*(B*(‖t‖/γ))^(r+1)) * ∏ i, (1/8 : ℝ)^(f x i) * (‖t‖/γ)^(x i).2.2 := by
    filter_upwards [hMoment, hEdge, hNear] with L hL hEdgeL hL0
    have h := And.intro (mul_pos hs hL0.1) hL0.2
    let positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
    intro x
    simp only [row, dite_eq_left h]
    by_cases hx : ∀ i, Even (f x i)
    · rw [ite_eq_left hx, norm_mul]
      let m (i : Fin (r+1)) := ∫ p, (1 + ‖p‖^2) ∂(μ L (x i)).variation
      have hm (i : Fin (r+1)) : 0 ≤ m i := integral_nonneg fun _ => by positivity
      let u := packet7C3OccupiedQuarticSupport c L h.2
      have hu : u.card = 4 := by
        apply quadSet_card
        intro he
        have hSign : (1 : ℤˣ) = -1 := congrArg Prod.snd ((irEquiv c L).injective he)
        norm_num at hSign
      have hVarr (i : Fin (r+1)) : (μ L (x i)).variation univ ≤ ENNReal.ofReal (m i) := by
        rw [← lintegral_one]
        dsimp only [m]
        rw [ofReal_integral_eq_lintegral_ofReal (hL (x i)).1
          (Eventually.of_forall fun _ => by positivity)]
        exact lintegral_mono fun p => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg ‖p‖))
      let Y := (L : ℂ)^6 * packet7C3OccupiedCumulantReadout
        (packet7C3WardShellVacuumCovariance P c L j z) ((monomialBasis _).coord u) (fun i =>
          packet7C3WardOccupiedPolynomial c L (s*L) a (x i).2.1 (μ L (x i)))
      have hY : ‖Y‖ ≤ K * (A^(∑ i, f x i) * ∏ i, m i) := by
        have hBound := packet7C3OccupiedCumulant_quartic_enorm_le_of_arity P s L hs hL0.1 j z hz
          (fun i => (x i).2.1) hx (fun i => μ L (x i)) u hu Γ η A hΓ hη hA hGram (hEdgeL h.1)
        apply (ENNReal.ofReal_le_ofReal_iff (by positivity [hm])).mp
        rw [ofReal_norm]
        refine hBound.trans ?_
        calc
          _ ≤ ENNReal.ofReal (24 * P.discriminant) * (∏ i, ENNReal.ofReal (m i)) *
              ENNReal.ofReal (packet7C3OccupiedArityFactor r Γ η * A^(∑ i, f x i)) :=
            mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod' fun i _ => hVarr i)) le_rfl
          _ = _ := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hm i),
              ← ENNReal.ofReal_mul h24, ← ENNReal.ofReal_mul (mul_nonneg h24 (Finset.prod_nonneg fun i _ => hm i))]
            congr 1
            dsimp only [K]
            ring
      calc
        ‖q x‖ * ‖Y‖ ≤ ‖q x‖ * (K * (A^(∑ i, f x i) * ∏ i, m i)) :=
          mul_le_mul_of_nonneg_left hY (norm_nonneg _)
        _ = K * (‖q x‖ * (A^(∑ i, f x i) * ∏ i, m i)) := by ring
        _ ≤ K * ((B*(‖t‖/γ))^(r+1) *
            ∏ i, (1/8 : ℝ)^(f x i) * (‖t‖/γ)^(x i).2.2) :=
          mul_le_mul_of_nonneg_left
            (packet7C3OccupiedWeightedProduct_le_of_moments x t A γ B hApos hγ hB m hm
              (fun i => (hL (x i)).2)) hK
        _ = _ := (mul_assoc _ _ _).symm
    · rw [ite_eq_right hx, norm_zero]
      positivity
  let D (L : ℝ) := 4*irDim c L
  have hD : Tendsto D atTop atTop := tendsto_atTop_mono
    (fun L => by dsimp only [D]; omega) (packet7C3_irDim_tendsto_atTop c hc)
  have hSum := packet7C3OccupiedVertex_volumeSum_tendsto_of_geometric D hD (1/8) (‖t‖/γ)
    (K*(B*(‖t‖/γ))^(r+1)) (by norm_num) (by positivity) (by positivity) (by norm_num)
    ((div_lt_one hγ).mpr ht) row hRowLimit hDom
  suffices ∃ b, Tendsto F atTop (𝓝 b) by
    obtain ⟨b,hb⟩ := this
    rwa [hb.limUnder_eq]
  refine ⟨_, (hSum.const_mul (((r+1).factorial : ℂ)⁻¹)).congr' ?_⟩
  filter_upwards [hInput, hNear] with L hW hL
  have h := And.intro (mul_pos hs hL.1) hL.2
  let positivePeriod : Fact (0 < s*L) := ⟨h.1⟩
  let C := packet7C3WardShellVacuumCovariance P c L j z
  let l := packet7C3QuarticLogReadout c L
  let e := packet7C3OccupiedVertex_equivRestricted (D L)
  let W (x : Packet7C3OccupiedVertex (D L)) :=
    let y := (e x).val
    if Even y.1.val then t^(y.2.2+1) • packet7C3WardOccupiedPolynomial c L (s*L) a y.2.1 (μ L y)
    else 0
  change _ = l (stepLogCoefficient C (substitute (V L)) (r+1))
  rw [← (packet7C3StepLog_readout_hasSum_of_occupiedVertices C (V L) W (hW h.1) (r+1) l).tsum_eq,
    ← tsum_mul_left]
  apply tsum_congr
  intro x
  congr 1
  let y (i : Fin (r+1)) := (e (x i)).val
  let u := packet7C3OccupiedQuarticSupport c L h.2
  let R := packet7C3OccupiedCumulantReadout (n := r+1) C (l.comp phiEmbed.toLinearMap)
  have hRead (v : Fin (r+1) → Alg (irDim c L)) :
      R v = (L : ℂ)^6 * packet7C3OccupiedCumulantReadout C ((monomialBasis _).coord u) v := by
    simp only [R, packet7C3OccupiedCumulantReadout_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, l, packet7C3QuarticLogReadout, dite_eq_left h.2, u,
      LinearMap.smul_apply, smul_eq_mul, coord_phiEmbed]
  change row L y = R (fun i => W (x i))
  simp only [row, dite_eq_left h]
  by_cases hy : ∀ i, Even (f y i)
  · rw [ite_eq_left hy, show (fun i => W (x i)) = fun i => t^((y i).2.2+1) •
        packet7C3WardOccupiedPolynomial c L (s*L) a (y i).2.1 (μ L (y i)) from
        funext fun i => ite_eq_left (hy i), R.map_smul_univ, smul_eq_mul, hRead]
  · obtain ⟨i,hi⟩ := not_forall.mp hy
    rw [ite_eq_right hy, R.map_coord_zero i (show W (x i) = 0 from ite_eq_right hi)]

/-- The specialization used in the geometric branching sum. -/
theorem packet7C3OccupiedLog_quartic_tendsto_of_volumeMoments
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j : ℕ) (z t : ℂ)
    (hz : ‖z‖ ≤ 1/2) (Γ η A γ B : ℝ)
    (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (hγ : 0 < γ) (ht : ‖t‖ < γ) (hB : 0 ≤ B)
    (hGram : (packet7C3Parameters G).sqrtDisc *
      (2 * (192*2/(Real.pi^2*(packet7C3Parameters G).sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ᶠ L in atTop, ∀ hT : 0 < s*L, letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      ∀ w, ENNReal.ofReal (packet7C3Parameters G).sqrtDisc *
        (∫⁻ y, packet7C3WardVacuumEdgeMass (packet7C3Parameters G) 2 (s*L) j z w y ∂volume) ≤
          ENNReal.ofReal η)
    (μ : ℝ → (x : Packet7C3UnboundedOccupiedVertex) →
      VectorMeasure ((Fin x.1.val ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : (x : Packet7C3UnboundedOccupiedVertex) →
      VectorMeasure ((Fin x.1.val ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L x, IsFiniteMeasure (μ L x).variation]
    (hμ : ∀ x, Tendsto (fun L => (μ L x - ν x).variation univ) atTop (𝓝 0))
    (hMoment : ∀ᶠ L in atTop, ∀ x,
      Integrable (fun p => 1 + ‖p‖^2) (μ L x).variation ∧
      (∫ p, (1 + ‖p‖^2) ∂(μ L x).variation) ≤ B / ((8*A)^x.1.val * γ^(x.2.2+1)))
    (V : (L : ℝ) → Alg (irDim (2*s) L))
    (hInput : ∀ᶠ L in atTop, ∀ hT : 0 < s*L,
      letI _positivePeriod : Fact (0 < s*L) := ⟨hT⟩
      let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
      ∀ l : Alg (irDim (2*s) L) →ₗ[ℂ] ℂ,
        HasSum (fun x : Packet7C3OccupiedVertex (4*irDim (2*s) L) =>
          let y := (packet7C3OccupiedVertex_equivRestricted (4*irDim (2*s) L) x).val
          l (if Even y.1.val then t^(y.2.2+1) •
            packet7C3WardOccupiedPolynomial (2*s) L (s*L) a y.2.1 (μ L y) else 0)) (l (V L)))
    (n : ℕ) :
    let P := packet7C3Parameters G
    let F L := packet7C3QuarticLogReadout (2*s) L
      (stepLogCoefficient (packet7C3WardShellVacuumCovariance P (2*s) L j z)
        (substitute (V L)) (n+2))
    Tendsto F atTop (𝓝 (limUnder atTop F)) := by
  exact packet7C3OccupiedLog_quartic_positiveArity_tendsto_of_volumeMoments G s hs j z t hz Γ η A γ B
    hΓ hη hA hγ ht hB hGram hEdge μ ν hμ hMoment V hInput (n+1)

end TiltedIsing.Impl.Reference
