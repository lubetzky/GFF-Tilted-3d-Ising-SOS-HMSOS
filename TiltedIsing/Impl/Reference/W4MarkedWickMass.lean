-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
public import TiltedIsing.Impl.Reference.PositionShellFinite
public import TiltedIsing.Impl.Reference.PlaneUntrimmedMass
import TiltedIsing.Impl.Reference.PositionPlaneSubsetEngineering
import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import Mathlib.Tactic

/-! # Plane mass of the one-source Wick coefficients before the Taylor trim

The marked analogue of `selectedPositionOrdinaryWickCoefficient_mass_lt_top`: the untrimmed Wick
coefficients of the first shell with the marked vertex at the root of the tuple
(`nativePositionMarkedUntrimmedRows`) have finite plane family mass.  Only the ordinary sector
must be small (`ofReal θ * E₀ ≤ 1 / 2`); the sector-one input enters once, linearly, through the
root.  The proof follows the ordinary one with the rooted tuples
`nativePositionRootedTupleEquiv`, the connected order factor `1 / r!` (instead of
`1 / (r + 1)!`) and the unary budget of the source slot. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The connected-order factorial of a one-source tuple (the order factor `1 / b!` of the marked
sector): the counted branching factor is geometric in the number of ordinary inputs. -/
theorem markedConnected_orderBudget
    {b : ℕ} (f k : Fin (b+1) → ℕ)
    (R ρ θ : ℝ) (hR : 0 < R) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (w : Fin (b+1) → ℝ≥0∞) :
    let α := ENNReal.ofReal ((b.factorial : ℝ)⁻¹)
    let power := ENNReal.ofReal
      (R^2 * ∏ i, (Real.sqrt R)^(f i) * R^(k i) / R^2)
    let branching := ENNReal.ofReal
      (((b-1).factorial : ℝ) / 4^(b+1) * θ^b * ρ^(∑ i, f i))
    let e i := ENNReal.ofReal (ρ^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2) * w i
    α * ((∏ i, w i) * (power * branching)) ≤
      ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ b * ∏ i, e i := by
  intro α power branching e
  let β := ((b-1).factorial : ℝ) / 4^(b+1) * θ^b
  let p (i : Fin (b+1)) := (Real.sqrt R)^(f i) * R^(k i) / R^2
  have hp (i : Fin (b+1)) : 0 ≤ p i := by dsimp [p]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hα : 0 ≤ ((b.factorial : ℝ)⁻¹) := by positivity
  have hαβ : α * ENNReal.ofReal β ≤ ENNReal.ofReal θ ^ b := by
    rw [← ENNReal.ofReal_pow hθ]
    change ENNReal.ofReal ((b.factorial : ℝ)⁻¹) * ENNReal.ofReal β ≤ _
    rw [← ENNReal.ofReal_mul hα]
    apply ENNReal.ofReal_le_ofReal
    have hfac : ((b-1).factorial : ℝ) ≤ b.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le b 1)
    have hbf : (0 : ℝ) < b.factorial := by positivity
    have h4 : (1 : ℝ) ≤ 4^(b+1) := one_le_pow₀ (by norm_num)
    calc (b.factorial : ℝ)⁻¹ * β = (((b-1).factorial : ℝ) / b.factorial) / 4^(b+1) * θ^b := by
          dsimp [β]; field_simp
      _ ≤ 1 * θ^b := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          calc ((b-1).factorial : ℝ) / b.factorial ≤ 1 := by
                rw [div_le_one hbf]; exact hfac
            _ ≤ 4^(b+1) := h4
      _ = θ^b := one_mul _
  have hpower : power = ENNReal.ofReal (R^2) * ∏ i, ENNReal.ofReal (p i) := by
    change ENNReal.ofReal (R^2 * ∏ i, p i) = _
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ R^2), ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => hp i
  have hbranching : branching = ENNReal.ofReal β * ∏ i, ENNReal.ofReal (ρ^(f i)) := by
    change ENNReal.ofReal (β * ρ^(∑ i, f i)) = _
    rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_mul hβ,
      ENNReal.ofReal_prod_of_nonneg]
    exact fun i _ => pow_nonneg hρ _
  have he : (∏ i, e i) =
      (∏ i, ENNReal.ofReal (p i)) * (∏ i, ENNReal.ofReal (ρ^(f i))) * ∏ i, w i := by
    have hs (i : Fin (b+1)) : e i =
        ENNReal.ofReal (p i) * ENNReal.ofReal (ρ^(f i)) * w i := by
      have h : ρ^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2 = p i * ρ^(f i) := by
        dsimp only [p]
        ring
      dsimp only [e]
      rw [h, ENNReal.ofReal_mul (hp i)]
    simp only [hs, Finset.prod_mul_distrib]
  rw [hpower, hbranching, he]
  calc
    _ = ENNReal.ofReal (R^2) * (α * ENNReal.ofReal β) *
        ((∏ i, ENNReal.ofReal (p i)) * (∏ i, ENNReal.ofReal (ρ^(f i))) * ∏ i, w i) := by
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hαβ) le_rfl

private theorem tsum_pi_product' {X : Type*} {b : ℕ} (M : Fin b → X → ℝ≥0∞) :
    (∑' x : Fin b → X, ∏ i, M i (x i)) = ∏ i, ∑' z, M i z := by
  induction b with
  | zero => simp
  | succ b ih =>
    let e := Fin.consEquiv (fun _ : Fin (b+1) => X)
    have he (p : X × (Fin b → X)) :
        (∏ i, M i (e p i)) = M 0 p.1 * ∏ i : Fin b, M i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    calc
      _ = ∑' p : X × (Fin b → X), ∏ i, M i (e p i) := (e.tsum_eq _).symm
      _ = ∑' x : X, M 0 x * ∑' y : Fin b → X, ∏ i, M i.succ (y i) := by
        simp_rw [he, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
      _ = _ := by rw [ih, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

/-- The rooted tuple series is finite when the ordinary inputs are small: the root enters
linearly and each ordinary input costs at most `θ * E₀ ≤ 1 / 2`. -/
theorem rootedTuple_series_lt_top {X Y : Type*} (e₁ : X → ℝ≥0∞) (e₀ : Y → ℝ≥0∞)
    (θ c₀ c₁ : ℝ≥0∞) (hE₁ : (∑' x, e₁ x) < ⊤) (hE₀ : (∑' y, e₀ y) < ⊤)
    (hθ : θ < ⊤) (h₀ : c₀ < ⊤) (h₁ : c₁ < ⊤) (hsmall : θ * ∑' y, e₀ y ≤ (2 : ℝ≥0∞)⁻¹)
    (M : (r : ℕ) → X → (Fin r → Y) → ℝ≥0∞)
    (hU : ∀ x q, M 0 x q ≤ c₀ * e₁ x)
    (hC : ∀ r, 0 < r → ∀ x q, M r x q ≤ c₁ * θ ^ r * (e₁ x * ∏ v, e₀ (q v))) :
    (∑' r, ∑' x, ∑' q, M r x q) < ⊤ := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have h1 : ∀ x, (∑' q : Fin 0 → Y, M 0 x q) ≤ c₀ * e₁ x := fun x => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → Y) (fun q hq => absurd (Subsingleton.elim _ _) hq)]
      exact hU x _
    calc (∑' x, ∑' q : Fin 0 → Y, M 0 x q) ≤ ∑' x, c₀ * e₁ x := ENNReal.tsum_le_tsum h1
      _ = c₀ * ∑' x, e₁ x := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top h₀ hE₁
  · have hOrder (n : ℕ) : (∑' x, ∑' q : Fin (n+1) → Y, M (n+1) x q) ≤
        (c₁ * θ * (∑' x, e₁ x) * (∑' y, e₀ y)) * (θ * ∑' y, e₀ y) ^ n := by
      calc (∑' x, ∑' q : Fin (n+1) → Y, M (n+1) x q)
          ≤ ∑' x, ∑' q : Fin (n+1) → Y, c₁ * θ ^ (n+1) * (e₁ x * ∏ v, e₀ (q v)) :=
            ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun q => hC (n+1) n.succ_pos x q
        _ = ∑' x, c₁ * θ ^ (n+1) * (e₁ x * (∑' y, e₀ y) ^ (n+1)) := by
            refine tsum_congr fun x => ?_
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
              tsum_pi_product' (fun _ : Fin (n+1) => e₀), Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
        _ = (c₁ * θ * (∑' x, e₁ x) * (∑' y, e₀ y)) * (θ * ∑' y, e₀ y) ^ n := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
            ring
    refine (ENNReal.tsum_le_tsum hOrder).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    have hgeo : (∑' n : ℕ, (θ * ∑' y, e₀ y) ^ n) ≤ ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n :=
      ENNReal.tsum_le_tsum fun n => pow_le_pow_left' hsmall n
    rw [ENNReal.tsum_geometric_two] at hgeo
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top h₁ hθ)
      hE₁) hE₀) (lt_of_le_of_lt hgeo (by simp))

private theorem unary_weight_identity (R Γu A : ℝ) (hR : 0 < R) (hA : 0 < A) (hΓ : 0 ≤ Γu)
    (f k : ℕ) (Wn q : ℝ≥0∞) :
    Wn * q * ENNReal.ofReal (Real.sqrt R ^ f * R ^ k) *
        ENNReal.ofReal (16 * Γu / A ^ 2 * A ^ f) =
      ENNReal.ofReal (R ^ 2 * (16 * Γu / A ^ 2)) *
        (ENNReal.ofReal (A ^ f * Real.sqrt R ^ f * R ^ k / R ^ 2) * (q * Wn)) := by
  have hXY : R ^ 2 * (16 * Γu / A ^ 2) * (A ^ f * Real.sqrt R ^ f * R ^ k / R ^ 2) =
      Real.sqrt R ^ f * R ^ k * (16 * Γu / A ^ 2 * A ^ f) := by
    field_simp
  have hZ : ENNReal.ofReal (R ^ 2 * (16 * Γu / A ^ 2)) *
      ENNReal.ofReal (A ^ f * Real.sqrt R ^ f * R ^ k / R ^ 2) =
      ENNReal.ofReal (Real.sqrt R ^ f * R ^ k) * ENNReal.ofReal (16 * Γu / A ^ 2 * A ^ f) := by
    rw [← ENNReal.ofReal_mul (by positivity), hXY, ENNReal.ofReal_mul (by positivity)]
  calc Wn * q * ENNReal.ofReal (Real.sqrt R ^ f * R ^ k) *
        ENNReal.ofReal (16 * Γu / A ^ 2 * A ^ f)
      = (ENNReal.ofReal (Real.sqrt R ^ f * R ^ k) * ENNReal.ofReal (16 * Γu / A ^ 2 * A ^ f)) *
        (q * Wn) := by ring
    _ = _ := by rw [← hZ]; ring

/-- **Plane mass of the untrimmed one-source Wick coefficients.**  With the constants `θ Γ κ₀`
chosen before the chart, the coupling and the depth: if the ordinary sector is small
(`θ * E₀ ≤ 1 / 2`) and the normalized sector-one input has finite mass, then the Wick coefficients
of the first shell with the marked vertex at the root have finite plane family mass at every
degree weight `a` with `a + 4 √Γ ≤ A`.  The marked analogue of
`selectedPositionOrdinaryWickCoefficient_mass_lt_top`. -/
theorem selectedPositionMarkedWickCoefficient_mass_lt_top
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n l).variation) < ⊤) →
      ∀ a A : ℝ, 0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A / 4 ≤ A → Γ ≤ (A / 4) ^ 2 →
      let E₀ := nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ A R R
        (labels.directions 0) (U 0)
      let E₁ := nativeJetPlaneFamilyMass (m := 1) (labels.degree 1) κ A R R
        (labels.directions 1) (fun l => (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l / 2) • U 1 l)
      E₀ < ⊤ → E₁ < ⊤ → ENNReal.ofReal θ * E₀ ≤ 1 / 2 →
      nativeJetPlaneFamilyMass (m := 1)
        (fun x : NativePositionMarkedWickIndex labels => x.2.val.degree) κ a R R
        (fun x => x.2.val.directions (fun v => labels.directions _ (x.1.2 v)))
        (fun x => nativePositionMarkedUntrimmedRows labels D g j U (.inr x)) < ⊤ := by
  classical
  obtain ⟨B, Γc, κc, hB, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneConnectedTuple_engineeringMass_of_inputMass P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ :=
    selectedPositionPlaneProperUnary_engineeringMass_of_inputMass P
  refine ⟨B / Γc, max Γc Γu, min κc κu, div_pos hB (by linarith),
    hΓc.trans (le_max_left ..), lt_min hκc hκu, ?_⟩
  intro i g j D R hz κ hκ hcap I labels U hdirs hWin a A ha hA hac hau hΓ E₀ E₁ hE₀ hE₁ hsmall
  have hR : 0 < R := by dsimp [R]; positivity
  have hθ : 0 ≤ B / Γc := div_nonneg hB.le (by linarith)
  let ζ : ℂ := nativeDivisor D g j
  let w0 (l : I 0) : ℝ≥0∞ :=
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 l).variation
  let w1 (l : I 1) : ℝ≥0∞ := ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
    ∂((ζ⁻¹ ^ (labels.degree 1 l / 2)) • U 1 l).variation
  let pref (n : Fin 2) (l : I n) : ℝ≥0∞ := ENNReal.ofReal (A ^ (labels.degree n l) *
    (Real.sqrt R) ^ (labels.degree n l) * R ^ (ordinaryJetOrder (labels.directions n l)) / R ^ 2)
  let e0 (l : I 0) : ℝ≥0∞ := pref 0 l * w0 l
  let e1 (l : I 1) : ℝ≥0∞ := pref 1 l * w1 l
  have hE₀eq : E₀ = ∑' l, e0 l := rfl
  have hE₁eq : E₁ = ENNReal.ofReal R * ∑' l, e1 l := by
    change (∑' l, ENNReal.ofReal (A ^ (labels.degree 1 l) * (Real.sqrt R) ^ (labels.degree 1 l) *
        R ^ (ordinaryJetOrder (labels.directions 1 l) + 1) / R ^ 2) * w1 l) = _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    change _ = ENNReal.ofReal R * (ENNReal.ofReal (A ^ (labels.degree 1 l) *
      (Real.sqrt R) ^ (labels.degree 1 l) * R ^ (ordinaryJetOrder (labels.directions 1 l)) /
        R ^ 2) * w1 l)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le]
    congr 2
    rw [pow_succ]
    ring
  have hE₁fin : (∑' l, e1 l) < ⊤ := by
    by_contra hnot
    have htop : (∑' l, e1 l) = ⊤ := top_unique (le_of_not_gt hnot)
    rw [hE₁eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hR).ne'] at hE₁
    exact lt_irrefl _ hE₁
  have hE₀fin : (∑' l, e0 l) < ⊤ := hE₀
  let price (x : NativePositionMarkedWickIndex labels) : ℝ≥0∞ :=
    ENNReal.ofReal ((a * Real.sqrt R) ^ x.2.val.degree *
        R ^ (ordinaryJetOrder (x.2.val.directions (fun v => labels.directions _ (x.1.2 v))))) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂(nativePositionMarkedUntrimmedRows labels D g j U (.inr x)).variation
  let M (r : ℕ) (h : I 1) (q : Fin r → I 0) : ℝ≥0∞ :=
    ∑' K : {K : NativePositionRetainedSubset
        (fun v => labels.degree _ (nativePositionRootedTuple h q v))
        (fun v => labels.colors _ (nativePositionRootedTuple h q v)) // 0 < K.pairs},
      price ⟨⟨r, nativePositionRootedTuple h q⟩, K⟩

  have hC (r : ℕ) (hr : 0 < r) (h : I 1) (q : Fin r → I 0) :
      M r h q ≤ ENNReal.ofReal (R ^ 2) * ENNReal.ofReal (B / Γc) ^ r *
        (e1 h * ∏ v, e0 (q v)) := by
    let p : NativePositionShellTuple I 1 r := nativePositionRootedTuple h q
    let fp (v : Fin (r + 1)) := labels.degree _ (p v)
    let kp (v : Fin (r + 1)) := ordinaryJetOrder (labels.directions _ (p v))
    let inputScale (v : Fin (r + 1)) : ℂ :=
      if nativePositionTupleSector 1 v = 0 then (1 : ℂ) else ζ⁻¹
    have hres : a + 4 * Real.sqrt Γc ≤ A :=
      le_trans (by gcongr; exact le_max_left _ _) hac
    have hA0 : 0 ≤ A := hA.le
    have hcon := (hConnected i g j hz κ hκ (hcap.trans (min_le_left ..))
      (fun v => labels.colors _ (p v)) hr 0 (fun v => labels.directions _ (p v))
      (fun v l => hdirs _ _ _) (fun v => ⟨.inl ⟨0, labels.positive _ (p v)⟩⟩)
      (nativePositionTupleSource (m := 1)) (fun v => U _ (p v)) inputScale 1 a A ha.le hres
      (fun v => hWin _ _)).2
    let cost (K : NativePositionRetainedSubset fp (fun v => labels.colors _ (p v))) :=
      ENNReal.ofReal ((a * Real.sqrt R) ^ K.degree *
          R ^ (ordinaryJetOrder (K.directions (fun v => labels.directions _ (p v))))) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(K.coefficient
          (nativePositionShellGeometryP D g j) 0 (fun v => labels.directions _ (p v))
          (nativePositionTupleSource (m := 1)) (fun v => U _ (p v)) inputScale 1).variation
    have hSubsets : M r h q ≤ ∑' K, cost K :=
      ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun K => 0 < NativePositionRetainedSubset.pairs K)) cost
    refine hSubsets.trans (hcon.trans ?_)
    have hprod : ∏ v : Fin (r + 1), inputScale v ^ (fp v / 2) =
        ζ⁻¹ ^ (labels.degree 1 h / 2) := by
      rw [Fin.prod_univ_succ]
      have h0 : inputScale 0 = ζ⁻¹ := by simp [inputScale, nativePositionTupleSector]
      have hs : ∀ v : Fin r, inputScale v.succ = 1 := fun v => by
        simp [inputScale, nativePositionTupleSector]
      simp only [hs, one_pow, Finset.prod_const_one, mul_one, h0]
      rfl
    have hfact : ‖((r.factorial : ℕ) : ℂ)⁻¹‖ₑ = ENNReal.ofReal ((r.factorial : ℝ)⁻¹) := by
      rw [← ofReal_norm]
      simp [norm_inv]
    have hfac : ‖(1 : ℂ) * ((r.factorial : ℕ) : ℂ)⁻¹ *
        ∏ v : Fin (r + 1), inputScale v ^ (fp v / 2)‖ₑ =
        ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * ‖ζ⁻¹ ^ (labels.degree 1 h / 2)‖ₑ := by
      rw [hprod, one_mul, enorm_mul, hfact]
    let Win (v : Fin (r + 1)) : ℝ≥0∞ :=
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U _ (p v)).variation
    have hw1 : w1 h = ‖ζ⁻¹ ^ (labels.degree 1 h / 2)‖ₑ * Win 0 := by
      change (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
        ∂((ζ⁻¹ ^ (labels.degree 1 h / 2)) • U 1 h).variation) = _
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        ← enorm_eq_nnnorm]
      rfl
    let wv : Fin (r + 1) → ℝ≥0∞ := Fin.cons (w1 h) (fun v => w0 (q v))
    have hbud := markedConnected_orderBudget fp kp R A (B / Γc) hR hA0 hθ wv
    dsimp only at hbud
    have hprodw : ∏ i, wv i = ‖ζ⁻¹ ^ (labels.degree 1 h / 2)‖ₑ * ∏ k, Win k := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun k => Win k)]
      simp only [wv, Fin.cons_zero, Fin.cons_succ, hw1]
      rw [mul_assoc]
      rfl
    have hRHS : (∏ i : Fin (r + 1), (ENNReal.ofReal (A ^ (fp i) * (Real.sqrt R) ^ (fp i) *
        R ^ (kp i) / R ^ 2) * wv i)) = e1 h * ∏ v, e0 (q v) := by
      rw [Fin.prod_univ_succ]
      simp only [wv, Fin.cons_zero, Fin.cons_succ]
      rfl
    have hp : (Real.sqrt R) ^ (∑ v, fp v) * R ^ (∑ v, kp v) / R ^ (2 * r) =
        R ^ 2 * ∏ v, (Real.sqrt R) ^ (fp v) * R ^ (kp v) / R ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_succ (R ^ 2), ← pow_mul]
      field_simp
    refine le_trans (le_of_eq ?_) (hbud.trans (le_of_eq (by rw [hRHS])))
    change (∏ k, Win k) * (‖(1 : ℂ) * ((r.factorial : ℕ) : ℂ)⁻¹ *
        ∏ v : Fin (r + 1), inputScale v ^ (fp v / 2)‖ₑ * ENNReal.ofReal
        ((Real.sqrt R) ^ (∑ v, fp v) * R ^ (∑ v, kp v) / R ^ (2 * r))) *
        ENNReal.ofReal (((r - 1).factorial : ℝ) / 4 ^ (r + 1) * (B / Γc) ^ r * A ^ (∑ v, fp v)) =
      ENNReal.ofReal ((r.factorial : ℝ)⁻¹) * ((∏ i, wv i) * (ENNReal.ofReal
        (R ^ 2 * ∏ i, (Real.sqrt R) ^ (fp i) * R ^ (kp i) / R ^ 2) * ENNReal.ofReal
        (((r - 1).factorial : ℝ) / 4 ^ (r + 1) * (B / Γc) ^ r * A ^ (∑ i, fp i))))
    rw [hfac, hp, hprodw]
    ac_rfl
  have hU (h : I 1) (q : Fin 0 → I 0) :
      M 0 h q ≤ ENNReal.ofReal (R ^ 2 * (16 * Γu / A ^ 2)) * e1 h := by
    let p : NativePositionShellTuple I 1 0 := nativePositionRootedTuple h q
    have hSlot (k : Fin 1) : k = 0 := Subsingleton.elim _ _
    have hRow := hUnary i g j hz κ hκ (hcap.trans (min_le_right ..)) (labels.even 1 h)
      (labels.positive 1 h) (labels.colors 1 h) (labels.directions 1 h) (hdirs 1 h) (U 1 h) ζ⁻¹
      a A ha.le hA hau ((le_max_right Γc Γu).trans hΓ) (hWin 1 h)
    let Input := Σ f : ℕ, Σ src : ℕ, (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
      VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
    let packed (k : Fin 1) : Input :=
      let n := nativePositionTupleSector 1 k
      ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k), U n (p k),
        if n = 0 then 1 else ζ⁻¹⟩
    let single : Input :=
      ⟨labels.degree 1 h, (1 : Fin 2).val, labels.colors 1 h, labels.directions 1 h, U 1 h, ζ⁻¹⟩
    have hPacked : packed = fun _ => single := by
      funext k
      rw [hSlot k]
      rfl
    let priced (w : Fin 1 → Input) : ℝ≥0∞ :=
      let f k := (w k).1
      let src k := (w k).2.1
      let β k := (w k).2.2.1
      let dirs k := (w k).2.2.2.1
      let X k := (w k).2.2.2.2.1
      let scale k := (w k).2.2.2.2.2
      let keep (k : Fin (src 0)) : Σ i, Fin (src i) := ⟨0, k⟩
      ∑' K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        ENNReal.ofReal ((a * Real.sqrt R) ^ K.val.degree *
            R ^ (ordinaryJetOrder (K.val.directions dirs))) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y)
            ∂(K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep X scale 1).variation
    have hOne : priced (fun _ => single) ≤
        ENNReal.ofReal (R ^ 2 * (16 * Γu / A ^ 2)) * e1 h := by
      refine hRow.2.trans (le_of_eq ?_)
      change _ = ENNReal.ofReal (R ^ 2 * (16 * Γu / A ^ 2)) * (ENNReal.ofReal
        (A ^ (labels.degree 1 h) * (Real.sqrt R) ^ (labels.degree 1 h) *
          R ^ (ordinaryJetOrder (labels.directions 1 h)) / R ^ 2) * w1 h)
      have hw1 : w1 h = ‖ζ⁻¹ ^ (labels.degree 1 h / 2)‖ₑ *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 1 h).variation := by
        change (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
          ∂((ζ⁻¹ ^ (labels.degree 1 h / 2)) • U 1 h).variation) = _
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
          ← enorm_eq_nnnorm]
      rw [hw1]
      exact unary_weight_identity R Γu A hR hA (by linarith) _ _ _ _
    have hMeq : M 0 h q = priced packed := rfl
    rw [hMeq, hPacked]
    exact hOne
  have hPrice : (∑' x, price x) < ⊤ := by
    rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma']
    have hrooted : ∀ r : ℕ, (∑' p : NativePositionShellTuple I 1 r,
        ∑' K : {K : NativePositionRetainedSubset (fun v => labels.degree _ (p v))
          (fun v => labels.colors _ (p v)) // 0 < K.pairs}, price ⟨⟨r, p⟩, K⟩) =
        ∑' h : I 1, ∑' q : Fin r → I 0, M r h q := fun r => by
      rw [← (nativePositionRootedTupleEquiv (I := I) 1 r).tsum_eq, ENNReal.tsum_prod']
      rfl
    simp only [hrooted]
    exact rootedTuple_series_lt_top e1 e0 (ENNReal.ofReal (B / Γc))
      (ENNReal.ofReal (R ^ 2 * (16 * Γu / A ^ 2))) (ENNReal.ofReal (R ^ 2)) hE₁fin hE₀fin
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      (by simpa [div_eq_mul_inv, hE₀eq] using hsmall) M hU hC
  have hFinal : ENNReal.ofReal (R * (R ^ 2)⁻¹) * (∑' x, price x) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPrice
  rw [← ENNReal.tsum_mul_left] at hFinal
  unfold nativeJetPlaneFamilyMass
  refine (ENNReal.tsum_le_tsum fun x => le_of_eq ?_).trans_lt hFinal
  dsimp only [price]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [pow_succ]
  field_simp
  ring

end TiltedIsing.Impl.Reference.Packet7R1
