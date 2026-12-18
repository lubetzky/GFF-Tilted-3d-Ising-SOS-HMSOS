-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedSymbol
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
import TiltedIsing.Impl.Reference.LabelledOrderBudget
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # Spatial mass of the ordinary plane Wick series before the Taylor trim -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The tuple and properly contracted retained-subset addresses of the ordinary Wick coefficients. -/
abbrev NativePositionOrdinaryWickIndex {I : Type*} (f : I → ℕ)
    (col : ∀ l, Fin (f l) → Bool × Bool) :=
  Σ x : (Σ r : ℕ, Fin (r + 1) → I),
    {K : NativePositionRetainedSubset (fun v => f (x.2 v)) (fun v => col (x.2 v)) //
      0 < K.pairs}

/-- Ordinary Wick coefficients before localization and outgoing field normalization. -/
@[expose] noncomputable def nativePositionOrdinaryWickCoefficient
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {I : Type*} {f : I → ℕ} {col : ∀ l, Fin (f l) → Bool × Bool}
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (a : NativePositionOrdinaryWickIndex f col) :
    VectorMeasure ((Fin a.2.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  a.2.val.coefficient (nativePositionShellGeometryP D g j) 0
    (fun v => dirs (a.1.2 v)) (noSource a.1.1) (fun v => U (a.1.2 v))
    (fun _ => 1) ((a.1.1 + 1 : ℕ) : ℂ)⁻¹

private theorem wickTuple_mass_lt_top {I : Type*} (E : ℝ≥0∞) (e : I → ℝ≥0∞)
    (θ c₀ c₁ : ℝ≥0∞) (hE : (∑' l, e l) = E) (hEfin : E < ⊤)
    (hθ : θ < ⊤) (h₀ : c₀ < ⊤) (h₁ : c₁ < ⊤) (hsmall : θ * E ≤ (2 : ℝ≥0∞)⁻¹)
    (M : (r : ℕ) → (Fin (r + 1) → I) → ℝ≥0∞)
    (hU : ∀ p, M 0 p ≤ c₀ * e (p 0))
    (hC : ∀ r, 0 < r → ∀ p, M r p ≤ c₁ * θ^r * ∏ v, e (p v)) :
    (∑' r, ∑' p, M r p) < ⊤ := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  apply ENNReal.add_lt_top.mpr
  constructor
  · refine (ENNReal.tsum_le_tsum hU).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    have heq : (∑' p : Fin 1 → I, e (p 0)) = E := by
      rw [← hE]
      exact (Equiv.funUnique (Fin 1) I).tsum_eq e
    rw [heq]
    exact ENNReal.mul_lt_top h₀ hEfin
  · have hOrder (n : ℕ) :
        (∑' p, M (n+1) p) ≤ (c₁ * θ * E^2) * (2 : ℝ≥0∞)⁻¹^n := by
      calc
        _ ≤ ∑' p, c₁ * θ^(n+1) * ∏ v, e (p v) :=
          ENNReal.tsum_le_tsum (hC (n+1) (Nat.succ_pos n))
        _ = (c₁ * θ * E^2) * (θ * E)^n := by
          rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+2) => e),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, hE]
          rw [pow_succ θ, show n+2 = 2+n by omega, pow_add E, mul_pow]
          ring
        _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
    refine (ENNReal.tsum_le_tsum hOrder).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top h₁ hθ)
      (ENNReal.pow_lt_top hEfin)) (by norm_num)

/-- The unary and connected engineering budgets give finite weighted mass before trim,
jointly over orders, tuples and subsets. The spatial and engineering scale here is the
incoming scale. -/
theorem selectedPositionOrdinaryWickCoefficient_mass_lt_top
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Type*} (f : I → ℕ) (col : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2))
        (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l, 0 < f l) → (∀ l, Even (f l)) → (∀ l k, (dirs l k).length ≤ 2) →
      ∀ a A : ℝ, 0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A →
        a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let E := nativeJetPlaneFamilyMass f κ A R R dirs U
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1 / 2 →
      nativeJetPlaneFamilyMass
        (fun x : NativePositionOrdinaryWickIndex f col => x.2.val.degree) κ a R R
        (fun x => x.2.val.directions (fun v => dirs (x.1.2 v)))
        (nativePositionOrdinaryWickCoefficient D g j dirs U) < ⊤ := by
  classical
  obtain ⟨B, Γc, κc, hB, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionPlaneProperUnary_engineeringMass_of_inputMass P
  refine ⟨B / Γc, max Γc Γu, min κc κu, div_pos hB (by linarith),
    hΓc.trans (le_max_left ..), lt_min hκc hκu, ?_⟩
  intro i g j D R hz κ hκ hcap I f col dirs U hpos heven hdirs a A ha hA hac hau hΓ E hE hsmall
  have hR : 0 < R := by dsimp [R]; positivity
  have hθ : 0 ≤ B / Γc := div_nonneg hB.le (by linarith)
  let w (l : I) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U l).variation
  let e (l : I) := ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
    R^(ordinaryJetOrder (dirs l)) / R^2) * w l
  change (∑' l, e l) < ⊤ at hE
  have hEeq : E = ∑' l, e l := rfl
  have hw (l : I) : w l < ⊤ := by
    have hTerm := (ENNReal.le_tsum (f := e) l).trans_lt hE
    dsimp only [e] at hTerm
    by_contra! htop
    rw [top_le_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hTerm
    exact (lt_irrefl _ hTerm)
  let price (x : NativePositionOrdinaryWickIndex f col) :=
    ENNReal.ofReal ((a * Real.sqrt R)^x.2.val.degree *
        R^(ordinaryJetOrder (x.2.val.directions (fun v => dirs (x.1.2 v))))) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(nativePositionOrdinaryWickCoefficient D g j dirs U x).variation
  let M (r : ℕ) (p : Fin (r + 1) → I) :=
    ∑' K, price ⟨⟨r, p⟩, K⟩
  have hC (r : ℕ) (hr : 0 < r) (p : Fin (r + 1) → I) :
      M r p ≤ ENNReal.ofReal (R^2) * ENNReal.ofReal (B / Γc)^r * ∏ v, e (p v) := by
    let fp (v : Fin (r + 1)) := f (p v)
    let kp (v : Fin (r + 1)) := ordinaryJetOrder (dirs (p v))
    let α := ENNReal.ofReal (((r + 1).factorial : ℝ)⁻¹)
    let Q := ENNReal.ofReal
      (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γc)^r * A^(∑ v, fp v))
    have hres : a + 4 * Real.sqrt Γc ≤ A :=
      le_trans (by gcongr; exact le_max_left _ _) hac
    have h := (hConnected i g j hz κ hκ (hcap.trans (min_le_left ..))
      (fun v => col (p v)) hr 0 (fun v => dirs (p v)) (fun v => hdirs (p v))
      (fun v => ⟨.inl ⟨0, hpos (p v)⟩⟩) (noSource r) (fun v => U (p v))
      (fun _ => 1) ((r + 1 : ℕ) : ℂ)⁻¹ a A ha.le hres (fun v => hw (p v))).2
    have hf : ‖((r + 1 : ℕ) : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹ * ∏ v : Fin (r+1), (1 : ℂ)^(fp v/2)‖ₑ = α := by
      rw [← ofReal_norm]
      simp only [one_pow, Finset.prod_const_one, mul_one, norm_mul, norm_inv, Complex.norm_natCast]
      unfold α
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]
    have hp : (Real.sqrt R)^(∑ v, fp v) * R^(∑ v, kp v) / R^(2*r) =
        R^2 * ∏ v, (Real.sqrt R)^(fp v) * R^(kp v) / R^2 := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_succ (R^2), ← pow_mul]
      field_simp
    let cost (K : NativePositionRetainedSubset fp (fun v => col (p v))) :=
      ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
          R^(ordinaryJetOrder (K.directions (fun v => dirs (p v))))) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(K.coefficient
          (nativePositionShellGeometryP D g j) 0 (fun v => dirs (p v))
          (noSource r) (fun v => U (p v)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹).variation
    have hSubsets : M r p ≤ ∑' K, cost K :=
      ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun K => 0 < NativePositionRetainedSubset.pairs K)) cost
    refine hSubsets.trans (h.trans ?_)
    change (∏ v, w (p v)) * (‖_‖ₑ * ENNReal.ofReal
      ((Real.sqrt R)^(∑ v, fp v) * R^(∑ v, kp v) / R^(2*r))) * Q ≤ _
    rw [hf, hp]
    refine le_trans (le_of_eq ?_) (labelledConnected_orderBudget hr fp kp R A (B/Γc)
      hR hA.le hθ (fun v => w (p v)))
    unfold α Q
    ac_rfl
  have hU (p : Fin 1 → I) :
      M 0 p ≤ ENNReal.ofReal (R^2 * (16 * Γu / A^2)) * e (p 0) := by
    have hp : p = fun _ => p 0 := funext fun v => congrArg p (Subsingleton.elim v 0)
    generalize h : p 0 = l at hp ⊢
    rw [hp]
    have hsrc : (fun k : Fin 0 => ⟨(0 : Fin 1), k⟩) = noSource 0 := Subsingleton.elim _ _
    have bound := (hUnary i g j hz κ hκ (hcap.trans (min_le_right ..))
      (heven l) (hpos l) (col l) (dirs l) (hdirs l) (U l) 1 a A ha.le hA hau
      ((le_max_right Γc Γu).trans hΓ) (hw l)).2
    rw [hsrc] at bound
    simp only [M, price, nativePositionOrdinaryWickCoefficient, Nat.zero_add, Nat.cast_one, inv_one]
    calc
      _ ≤ _ := bound
      _ = _ := ?_
    change w l * ‖(1 : ℂ)^(f l/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^f l * R^(ordinaryJetOrder (dirs l))) *
        ENNReal.ofReal ((16*Γu/A^2)*A^f l) = _
    simp only [one_pow, enorm_one, mul_one, e]
    rw [← mul_assoc (ENNReal.ofReal (R^2 * (16 * Γu / A^2))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ R^2 * (16 * Γu / A^2))]
    rw [mul_assoc (w l), ← ENNReal.ofReal_mul (by positivity :
      0 ≤ (Real.sqrt R)^f l * R^(ordinaryJetOrder (dirs l))), mul_comm (w l)]
    congr 2
    field_simp
  have hPrice : (∑' x, price x) < ⊤ := by
    rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
    change (∑' r, ∑' p, M r p) < ⊤
    exact wickTuple_mass_lt_top E e _ _ _ hEeq.symm hE ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (by simpa [div_eq_mul_inv] using hsmall) M hU hC
  have hFinal : ENNReal.ofReal ((R^2)⁻¹) * (∑' x, price x) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPrice
  rw [← ENNReal.tsum_mul_left] at hFinal
  unfold nativeJetPlaneFamilyMass
  refine (ENNReal.tsum_le_tsum fun x => le_of_eq ?_).trans_lt hFinal
  dsimp only [price]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp only [Nat.add_zero, mul_pow, div_eq_mul_inv]
  congr 2
  ring

end TiltedIsing.Impl.Reference.Packet7R1
