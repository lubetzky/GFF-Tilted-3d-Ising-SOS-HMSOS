-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredJoinedFibres
public import TiltedIsing.Impl.RG.DensityWardAnchoredJointZero

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- A propagated joined word occupies the last vertex of each terminal
graph. The ordinary labels and the joined fibre price give one common
period event for every terminal order, including order zero. -/
theorem selectedWardAnchoredJoinedOrders_of_wordFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κCap ρMin q : ℝ, 0 < κCap ∧ 0 < ρMin ∧ 0 < q ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := c/2*L.val
      let R := ((2 : ℝ)^j)⁻¹
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ κCap → ρMin ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {I : ∀ r, Fin (r+1) → Type} {J : Type} {K : J → Type} [∀ a, Fintype (K a)]
        (e : ∀ r, (Σ a, K a) ≃ I r (Fin.last r)),
      ∀ (src : ∀ r, Fin (r+1) → ℕ) (keep : ∀ r, Fin 2 ≃ Σ k, Fin (src r k)),
      ∀ (f : ∀ r k, I r k → ℕ) (β : ∀ r k a, Fin (f r k a) → Bool × Bool)
        (dirs : ∀ r k a, Fin (f r k a) → List (Fin 2)),
      (∀ r k a l, (dirs r k a l).length ≤ 2) → (∀ r k a, Even (f r k a)) →
      (∀ r k a, 0 < f r k a) →
      ∀ (U : Side → ∀ r k a, VM (f r k a) (src r k)) (V : ∀ r k a, VM (f r k a) (src r k))
        [∀ L r k a, IsFiniteMeasure (U L r k a).variation] [∀ r k a, IsFiniteMeasure (V r k a).variation],
      (∀ r k a, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V r k a).variation) < ⊤) →
      (∀ r k a, Tendsto (fun L : Side =>
        let : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetMass (T L) κ ρ R R (dirs r k a) (U L r k a - V r k a)) l (𝓝 0)) →
      ∀ (E : ∀ r (k : Fin r), I r k.castSucc → ℝ≥0∞) (B : J → ℝ≥0∞) (e₀ : ℝ≥0∞),
      (∑' a, B a) ≠ ⊤ → (∀ r k, (∑' a, E r k a) ≤ e₀) →
      ENNReal.ofReal ((4 : ℝ)⁻¹ * q) * e₀ ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ᶠ L in l,
        let : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        (∀ r k a, nativeJetMass (T L) κ ρ R R (dirs r k.castSucc a) (U L r k.castSucc a) ≤ E r k a) ∧
        (∀ r a, (∑ k, nativeJetMass (T L) κ ρ R R (dirs r (Fin.last r) (e r ⟨a,k⟩))
          (U L r (Fin.last r) (e r ⟨a,k⟩))) ≤ B a)) →
      ∀ X : (L : Side) → (ℤ × ℤ) → ∀ r, Fin (r+1) → Alg (irDim c L.val),
      (∀ᶠ L in l, ∀ n r, (∀ k, parityMap _ (X L n r k) = X L n r k) ∧
        ∀ k v, let Q := nativeReceivingLowModeProjection c L.val j
          HasSum (fun a => (basis _).coord v (Q (finiteWindowTransferWord ⟨D,L.val,L.property,0⟩
            (β r k a) (dirs r k a) (fun z => if (keep r).symm ⟨k,z⟩ = 0 then -n else n)
            (U L r k a)))) ((basis _).coord v (Q (X L n r k)))) →
      ∃ (μ : Side → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
        (A : ℕ → ℝ≥0∞), (∑' r, A r) ≠ ⊤ ∧
        (∀ L r, (μ L r).variation univ ≤ A r) ∧
        (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) l (𝓝 0)) ∧
        ∀ᶠ L in l, ∀ n r,
          let p := packet7C3WardPeriodicMode (T L) n
          p8IndexedFourierChildReadout (μ L r) (Sum.elim Fin.elim0 fun k => if k = 0 then -p else p) =
          ((L.val : ℂ)^2)⁻¹ * p8Graph c L.val (nativeReceivingCovariance D g L.val j)
            r (X L n r) scalarPart := by
  obtain ⟨cap, hcap, hOrder⟩ := selectedWardAnchoredOrder_of_finiteTupleFibres_withRead P
  obtain ⟨B₀, cap', hB₀, hcap', hPrice⟩ := p8TerminalAnchoredJoinedTuple_variation_le_of_wordPrices P
  obtain ⟨cap₀, hcap₀, hZero⟩ := p8TerminalAnchoredTuple_zeroOrder_variation_le P
  let G : ℝ := 384 / Real.pi^2
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨min cap (min cap' cap₀), 16 * Real.sqrt G, B₀/G,
    lt_min hcap (lt_min hcap' hcap₀), by positivity, div_pos hB₀ hG, ?_⟩
  intro i g j D c Side l T R κ ρ hκ hk hρ hz I J K hK e src keep f β dirs hd hf hp U V hUFin hVFin
    hPlane hCmp E B e₀ hB hE hSmall hDom X hRead
  let cost (r : ℕ) : ℝ≥0∞ := match r with
    | 0 => ENNReal.ofReal ((c/2)^2)
    | m+1 => ENNReal.ofReal ((4 : ℝ)⁻¹^(m+3) * (B₀/G)^(m+1))
  let A (r : ℕ) := cost r * (e₀^r * (∑' a, B a))
  let PIdx (r : ℕ) := (∀ i : Fin r, I r i.castSucc) × J
  let price (r : ℕ) (p : PIdx r) := cost r * (∏ k, E r k (p.1 k)) * B p.2
  let tup (r : ℕ) := wardJoinedTerminalFibresEquiv (I r) (e r)
  have hA : (∑' r, A r) ≠ ⊤ := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    refine ENNReal.add_ne_top.mpr ⟨?_,?_⟩
    · simpa [A, cost] using ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
    · exact wardAnchoredJoinedOrder_prices_summable _ (div_nonneg hB₀.le hG.le) e₀ _ hB hSmall
  have hTotal (r : ℕ) : (∑' p, price r p) ≤ A r :=
    wardJoinedTerminalFibrePrices_tsum_le (E r) B (cost r) e₀ _ (hE r) le_rfl
  let mass (L : Side) (r : ℕ) (k : Fin (r+1)) (a : I r k) :=
    let : Fact (0 < R*T L) := ⟨mul_pos (by dsimp [R]; positivity)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    nativeJetMass (T L) κ ρ R R (dirs r k a) (U L r k a)
  let row (L : Side) (r : ℕ) (a : ∀ k, I r k) :=
    let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    ((r.factorial : ℝ)⁻¹ * (c/2)^2) • p8TerminalAnchoredTuple D g j L.val
      (fun k => β r k (a k)) (fun k => dirs r k (a k)) (keep r) (fun k => U L r k (a k))
  have hTuple (L : Side) (r : ℕ) (a : ∀ k, I r k) :
      (row L r a).variation univ ≤ cost r * ∏ k, mass L r k (a k) := by
    let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let : Fact (0 < R*T L) := ⟨mul_pos (by dsimp [R]; positivity) (Fact.out : 0 < T L)⟩
    let : ∀ k, IsFiniteMeasure (U L r k (a k)).variation := fun k => hUFin L r k (a k)
    cases r with
    | zero =>
      have h := hZero i g j L.val L.property κ ρ hκ (hk.trans ((min_le_right ..).trans (min_le_right ..)))
        hρ hz (fun k => β 0 k (a k)) (fun k => dirs 0 k (a k)) (fun k => hd 0 k (a k)) (fun k => hf 0 k (a k))
        (keep 0) (fun k => U L 0 k (a k))
      simp only [row, cost, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        VectorMeasure.variation_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
      change ‖(c/2)^2‖ₑ * _ ≤ ENNReal.ofReal ((c/2)^2) * (∏ k : Fin 1, mass L 0 k (a k))
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg (c/2)), Fin.prod_univ_one]
      exact mul_le_mul' le_rfl h
    | succ r =>
      have h := hPrice i g j r L.val L.property κ ρ hκ (hk.trans ((min_le_right ..).trans (min_le_left ..)))
        hρ hz (fun k => β (r+1) k (a k)) (fun k => dirs (r+1) k (a k))
        (fun k => hd (r+1) k (a k)) (fun k => hf (r+1) k (a k))
        (keep (r+1)) (fun k => U L (r+1) k (a k)) (fun k => mass L (r+1) k (a k))
        (fun _ => le_rfl)
      have hs : (((r+1).factorial : ℝ)⁻¹ * (c/2)^2) =
          ((r+1 : ℕ) : ℝ)⁻¹ * ((r.factorial : ℝ)⁻¹ * (c/2)^2) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc]
      simpa only [row, cost, hs] using h
  have hFibre (L : Side)
      (hOrd : ∀ r k a, mass L r k.castSucc a ≤ E r k a)
      (hJoint : ∀ r a, (∑ k, mass L r (Fin.last r) (e r ⟨a,k⟩)) ≤ B a)
      (r : ℕ) (p : PIdx r) : (∑ k, (row L r (tup r ⟨p,k⟩)).variation univ) ≤ price r p := by
    calc
      _ ≤ ∑ k, (cost r * ∏ i, E r i (p.1 i)) * mass L r (Fin.last r) (e r ⟨p.2,k⟩) := by
        apply Finset.sum_le_sum
        intro k _
        refine (hTuple L r (tup r ⟨p,k⟩)).trans ?_
        rw [Fin.prod_univ_castSucc, mul_assoc]
        simp only [tup, wardJoinedTerminalFibresEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
          Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod (fun i _ => hOrd r i (p.1 i)))) le_rfl
      _ ≤ price r p := by
        rw [← Finset.mul_sum]
        exact mul_le_mul' le_rfl (hJoint r p.2)
  have hRows (r : ℕ) :=
    @hOrder i g j r r (I r) (f r) (src r) (β r) (dirs r) (hd r) (hf r) (hp r) (keep r)
      (fun L => U L r) (V r) (fun L => hUFin L r) (hVFin r) κ ρ hκ (hk.trans (min_le_left ..))
      ((show 0 < 16 * Real.sqrt G by positivity).trans_le hρ) hz (hPlane r) (hCmp r) 1
      (PIdx r) (fun p => K p.2) (fun p => hK p.2) (tup r) (price r)
      (ne_top_of_le_ne_top ((ENNReal.le_tsum r).trans_lt hA.lt_top).ne (hTotal r))
      (hDom.mono fun L hL => by
        intro p
        simpa only [one_mul] using hFibre L (hL.1) (hL.2) r p)
      (fun L n => X L n r)
  choose μ ν _ hMass hLim hFourier using hRows
  refine ⟨fun L r => μ r L, ν, A, hA, fun L r => (hMass r L).trans (hTotal r), hLim, ?_⟩
  filter_upwards [hDom,hRead] with L hL hXL n r
  simpa only [Complex.ofReal_one, one_mul] using hFourier r L (fun p => by
    simpa only [one_mul] using hFibre L hL.1 hL.2 r p) n (hXL n r)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
