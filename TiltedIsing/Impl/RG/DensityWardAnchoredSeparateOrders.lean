-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredOrderFromSlots
public import TiltedIsing.Impl.RG.DensityWardAnchoredSeparateTuplePrice
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthFamily
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Filter MeasureTheory Set TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann PlaneContract
open scoped BigOperators ENNReal Topology

/-- Assemble the separate-slot orders using two summable word envelopes.
The finite-volume read holds for all orders on the common incoming event. -/
theorem selectedWardSeparateAnchoredOrders_of_groupedSlots
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κCap ρMin q : ℝ, 0 < κCap ∧ 0 < ρMin ∧ 0 < q ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let Side := Ioi (0 : ℝ)
    let l := comap (Subtype.val : Side → ℝ) atTop
    let T (L : Side) := c/2*L.val
    let R := ((2 : ℝ)^j)⁻¹
    ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ κCap → ρMin ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    ∀ {I : Type} (f : I → ℕ) (β : ∀ a, Fin (f a) → Bool × Bool)
      (dirs : ∀ a, Fin (f a) → List (Fin 2)),
      (∀ a k, (dirs a k).length ≤ 2) → (∀ a, Even (f a)) → (∀ a, 0 < f a) →
    ∀ (U : Side → ∀ r (k : Fin (r+2)) a, VM (f a) (earlierJoinBirthArity r k))
      (V : ∀ r (k : Fin (r+2)) a, VM (f a) (earlierJoinBirthArity r k))
      [∀ L r k a, IsFiniteMeasure (U L r k a).variation]
      [∀ r k a, IsFiniteMeasure (V r k a).variation],
      (∀ r k a, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V r k a).variation) < ⊤) →
      (∀ r k a, Tendsto (fun L : Side =>
        let : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetMass (T L) κ ρ R R (dirs a) (U L r k a - V r k a)) l (𝓝 0)) →
    ∀ E₀ E₁ : I → ℝ≥0∞,
      let e₀ := ∑' a, E₀ a
      let e₁ := ∑' a, E₁ a
      let E (r : ℕ) (k : Fin (r+2)) : I → ℝ≥0∞ := Fin.addCases (fun _ : Fin r => E₀) (fun _ => E₁) k
      e₀ ≠ ⊤ → e₁ ≠ ⊤ → ENNReal.ofReal q * e₀ ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ᶠ L in l, ∀ r k a,
        let : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetMass (T L) κ ρ R R (dirs a) (U L r k a) ≤ E r k a) →
    ∀ X : (L : Side) → (ℤ × ℤ) → ∀ r : ℕ, Fin (r+2) → Alg (irDim c L.val),
      (∀ᶠ L in l, ∀ n r, (∀ k, parityMap _ (X L n r k) = X L n r k) ∧
        ∀ k v, let Q := nativeReceivingLowModeProjection c L.val j
          HasSum (fun a => (basis _).coord v (Q (finiteWindowTransferWord ⟨D,L.val,L.property,0⟩
            (β a) (dirs a) (fun z => if (earlierJoinBirthSlots r).symm ⟨k,z⟩ = 0 then -n else n)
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
  obtain ⟨cap, hcap, hOrder⟩ := selectedWardAnchoredOrder_of_groupedJetSlots_withRead P
  obtain ⟨B, cap', hB, hcap', hPrice⟩ := p8TerminalAnchoredSeparateTuple_variation_le_of_wordPrices P
  let G : ℝ := 384 / Real.pi^2
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨min cap cap', 16 * Real.sqrt G, B/G, lt_min hcap hcap', by positivity,
    div_pos hB hG, ?_⟩
  intro i g j D c Side l T R κ ρ hκ hk hρ hz I f β dirs hDirs hEven hPos U V hUFin hVFin
    hPlane hCmp E₀ E₁ e₀ e₁ E he₀ he₁ hSmall hU X hX
  let cost (r : ℕ) := ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1))
  let A (r : ℕ) := cost r * (e₀^r * e₁^2)
  have hE (r : ℕ) (k : Fin (r+2)) : (∑' a, E r k a) ≠ ⊤ := by
    induction k using Fin.addCases with
    | left k => simpa only [E, Fin.addCases_left] using he₀
    | right k => simpa only [E, Fin.addCases_right] using he₁
  have hProd (r : ℕ) : (∏ k, ∑' a, E r k a) = e₀^r * e₁^2 := by
    simp only [E, Fin.prod_univ_add, Fin.addCases_left, Fin.addCases_right,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, e₀, e₁]
  have hDom (L : Side) (hL : ∀ r k a,
      let : Fact (0 < R*T L) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      nativeJetMass (T L) κ ρ R R (dirs a) (U L r k a) ≤ E r k a)
      (r : ℕ) (a : Fin (r+2) → I) :
      let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      (((r.factorial : ℝ)⁻¹ * (c/2)^2) •
        p8TerminalAnchoredTuple D g j L.val (fun k => β (a k)) (fun k => dirs (a k))
          (earlierJoinBirthSlots r) (fun k => U L r k (a k))).variation univ ≤
            cost r * ∏ k, E r k (a k) := by
    intro hT
    let : Fact (0 < R*T L) := ⟨mul_pos (by positivity) hT.out⟩
    exact hPrice i g j r L.val L.property κ ρ hκ (hk.trans (min_le_right ..)) hρ hz
      (fun k => β (a k)) (fun k => dirs (a k)) (fun k => hDirs (a k)) (fun k => hEven (a k))
      (earlierJoinBirthSlots r) (fun k => U L r k (a k)) (fun k => E r k (a k)) (fun k => hL r k (a k))
  have hρpos : 0 < ρ := (show 0 < 16 * Real.sqrt G by positivity).trans_le hρ
  have hResult (r : ℕ) :=
    @hOrder i g j r (r+1) (fun _ => I) (fun _ => f) (earlierJoinBirthArity r)
      (fun _ => β) (fun _ => dirs) (fun _ => hDirs) (fun _ => hEven) (fun _ => hPos)
      (earlierJoinBirthSlots r) (fun L => U L r) (V r)
      (fun L k a => hUFin L r k a) (hVFin r) κ ρ hκ (hk.trans (min_le_left ..))
      hρpos hz (hPlane r) (hCmp r) (E r) (cost r) (hE r) ENNReal.ofReal_ne_top
      (hU.mono fun L hL => hDom L hL r) (fun L n => X L n r)
  choose μ ν _ hMass hLimit hRead using hResult
  refine ⟨fun L r => μ r L, ν, A, wardAnchoredSeparateOrder_prices_summable _ (div_nonneg hB.le hG.le)
    e₀ e₁ he₁ hSmall, fun L r => ?_, hLimit, ?_⟩
  · simpa only [A, ← hProd r] using hMass r L
  · filter_upwards [hU, hX] with L hL hXL n r
    exact hRead r L (hDom L hL r) n (hXL n r)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
