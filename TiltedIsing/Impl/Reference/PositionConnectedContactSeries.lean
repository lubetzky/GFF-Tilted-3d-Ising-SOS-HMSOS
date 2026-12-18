-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionConnectedContactScale
public import TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # All-order signed variation of connected torus contacts -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The local coefficient before grouping positive-order contractions by
order and incoming tuple. This is the summand of the torus shell's Taylor contacts. -/
@[expose] noncomputable def nativePositionConnectedContactRowT
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m)
    (Y : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I m r)
    (K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i)) // 0 < K.pairs}) : ℂ :=
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ := if m = 0 then nativeDivisor D g (j+1) else 1
  let dirs := fun i => labels.directions _ (p i)
  let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
  let raw := K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs nativePositionTupleSource
    (fun i => Y _ (p i)) (fun i => d (nativePositionTupleSector m i)) factor
  nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le m))
    (nativePositionTrimGeometryT ((packet7InitialRadius D / 2) * L) ((2 : ℝ)^j)⁻¹
      (inv_pos.mpr (pow_pos zero_lt_two _))) K.val.colors ζ raw l

/-- The variation over all positive-order contact histories has the same
rooted triangular bound as the connected rows. The local extraction adds
a constant at the fixed depth. -/
theorem selectedPositionTorusConnectedContactSeries_difference_enorm_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let T (L : ℝ) := (packet7InitialRadius D/2)*L
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
          (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
          (U V : NativePositionWords labels) (hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
          (m : Fin 2) (l : NativePositionLocalLabel m) (a A : ℝ), 0 < a →
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
        a + 4 * Real.sqrt Γ ≤ A →
        let spatial (n : Fin 2) (l : I n)
            (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l) ∂μ.variation
        (∀ n l, spatial n l (U n l) < ⊤) → (∀ n l, spatial n l (V n l) < ⊤) →
        let price (n : Fin 2) (l : I n)
            (μ : VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
              spatial n l (d n ^ (labels.degree n l/2) • μ)
        let e (n : Fin 2) (l : I n) := max (price n l (U n l)) (price n l (V n l))
        let Δ (n : Fin 2) (l : I n) := price n l (U n l - V n l)
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 →
        let C := (max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
          ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)) *
            ENNReal.ofReal (R^2/R^m.val)
        let row := nativePositionConnectedContactRowT labels D g j L l
        let mass (Y : NativePositionWords labels) (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :=
          ∑' K, ‖row Y (nativePositionRootedTuple h p) K‖ₑ
        let bound := C * (8 * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, e 0 l))
        (∑' n, ∑' h, ∑' p, mass U n h p) ≤ bound ∧
        (∑' n, ∑' h, ∑' p, mass V n h p) ≤ bound ∧
        (∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0, ∑' K,
          ‖row U (nativePositionRootedTuple h p) K - row V (nativePositionRootedTuple h p) K‖ₑ) ≤
          C * (32 * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, Δ 0 l) +
              8 * ENNReal.ofReal θ * (∑' l, e 0 l) * (∑' h, Δ m h)) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionTorusConnectedTupleContact_difference_enorm_le_of_inputMass P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  refine ⟨2*θ, Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I labels U V hDirs m l a A ha d ζ hReserve
    spatial hU hV price e Δ hsmall C row mass bound
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ a + 4 * Real.sqrt Γ).trans hReserve
  let M (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :=
    ∑' K, ‖row U (nativePositionRootedTuple h p) K - row V (nativePositionRootedTuple h p) K‖ₑ
  have hFinite (Y : NativePositionWords labels)
      (hY : ∀ n l, spatial n l (Y n l) < ⊤) (n : Fin 2) (l : I n) :
      IsFiniteMeasure (Y n l).variation := by
    let _ : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt
      (hY n l)
  have hM (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :
      (mass U n h p ≤ 4 * (C * e m h) * ENNReal.ofReal (2*θ)^(n+1) * ∏ k, e 0 (p k)) ∧
      (mass V n h p ≤ 4 * (C * e m h) * ENNReal.ofReal (2*θ)^(n+1) * ∏ k, e 0 (p k)) ∧
      M n h p ≤
        4 * (C * e m h) * ENNReal.ofReal (2*θ)^(n+1) *
          (∑ t : Fin (n+1), ∏ k, if k = t then Δ 0 (p k) else e 0 (p k)) +
        4 * (C * Δ m h) * ENNReal.ofReal (2*θ)^(n+1) * ∏ k, e 0 (p k) := by
    let r := n+1
    let q : NativePositionShellTuple I m r := nativePositionRootedTuple h p
    let f (l : Fin (r+1)) := labels.degree _ (q l)
    let β (l : Fin (r+1)) := labels.colors _ (q l)
    let dirs (l : Fin (r+1)) := labels.directions _ (q l)
    let src (l : Fin (r+1)) := (nativePositionTupleSector m l).val
    let keep : Fin m.val ≃ Σ l, Fin (src l) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective m r)
    let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
    have (l : Fin (r+1)) : IsFiniteMeasure (U _ (q l)).variation := hFinite U hU _ _
    have (l : Fin (r+1)) : IsFiniteMeasure (V _ (q l)).variation := hFinite V hV _ _
    have hFactor : ‖factor‖ₑ ≤ 1 := by
      by_cases hm : m = 0
      · rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
        simp only [factor, hm, ite_true, norm_inv, Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
      · simp [factor, hm]
    let replaced (t k : Fin (r+1)) :=
      if k = t then U _ (q k) - V _ (q k) else if k < t then U _ (q k) else V _ (q k)
    have hPrice (t k : Fin (r+1)) :
        price _ (q k) (replaced t k) ≤ if k = t then Δ _ (q k) else e _ (q k) := by
      by_cases hkt : k = t
      · simp [replaced, Δ, hkt]
      · by_cases hlt : k < t
        · simpa only [replaced, e, hkt, hlt, if_false, if_true] using
            le_max_left (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k)))
        · simpa only [replaced, e, hkt, hlt, if_false] using
            le_max_right (price _ (q k) (U _ (q k))) (price _ (q k) (V _ (q k)))
    have hRaw := hTuple i g j hz hL κ hκ hcap m β (Nat.succ_pos n)
      0 dirs (fun l k => hDirs _ _ k) (fun l => labels.even _ (q l)) keep
      (fun l => d (nativePositionTupleSector m l)) factor a A ha hReserve
      (fun l => U _ (q l)) (fun l => V _ (q l)) (fun l => hU _ _) (fun l => hV _ _) ζ l
    let cost := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    let k (t : Fin (r+1)) := ordinaryJetOrder (dirs t)
    let space (t : Fin (r+1)) (v : Fin (r+1)) := spatial _ (q v) (replaced t v)
    let w (v : Fin (r+1)) := d (nativePositionTupleSector m v)
    let branching :=
      (‖factor * (r.factorial : ℂ)⁻¹ * ∏ i, w i ^ (f i/2)‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r))) *
        ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i))
    have hRawDiff : M n h p ≤ cost * ((∑ t, ∏ v, space t v) * branching) :=
      hRaw.2.2.1
    have hSources : m.val = ∑ i, src i := by
      simpa only [Fintype.card_fin, Fintype.card_sigma] using Fintype.card_congr keep
    have hMass (Y : NativePositionWords labels)
        (hY : mass Y n h p ≤ cost * ((∏ v, spatial _ (q v) (Y _ (q v))) * branching))
        (hPriceY : ∀ v, price _ (q v) (Y _ (q v)) ≤ e _ (q v)) :
        mass Y n h p ≤ 4 * (C * e m h) * ENNReal.ofReal (2*θ)^r * ∏ k, e 0 (p k) := by
      have hs := nativePositionConnectedContact_engineeringScale_le (Nat.succ_pos n) f k src
        hSources R A θ hR hA hθ.le w factor (fun v => spatial _ (q v) (Y _ (q v)))
      have hFirst : mass Y n h p ≤
          C * ‖factor‖ₑ * ENNReal.ofReal (2*θ)^r * ∏ v, price _ (q v) (Y _ (q v)) := by
        refine hY.trans ((mul_le_mul' (show cost ≤ cost from le_rfl) hs).trans_eq ?_)
        simp only [price, spatial, w, k, src, f, dirs, r, VectorMeasure.variation_smul, lintegral_smul_measure,
          ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm]
        change cost * _ = (cost * ENNReal.ofReal (R^2/R^m.val)) * _ * _ * _
        ac_rfl
      refine hFirst.trans ?_
      have hPriceProd : (∏ v, price _ (q v) (Y _ (q v))) ≤ ∏ v, e _ (q v) :=
        Finset.prod_le_prod' fun v _ => hPriceY v
      calc
        _ ≤ C * 1 * ENNReal.ofReal (2*θ)^r * ∏ v, e _ (q v) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl) hPriceProd
        _ = (C * e m h) * ENNReal.ofReal (2*θ)^r * ∏ k, e 0 (p k) := by
          rw [Fin.prod_univ_succ, mul_one]
          change C * _ * (e m h * ∏ k, e 0 (p k)) = _
          ac_rfl
        _ ≤ _ := by
          simpa only [one_mul] using
            (mul_le_mul' (mul_le_mul' (mul_le_mul' (show (1 : ℝ≥0∞) ≤ 4 by norm_num)
              (le_refl (C * e m h))) (le_refl (ENNReal.ofReal (2*θ)^r)))
              (le_refl (∏ k, e 0 (p k))))
    refine ⟨hMass U hRaw.1 (fun v => le_max_left _ _),
      hMass V hRaw.2.1 (fun v => le_max_right _ _), ?_⟩
    have hRow : M n h p ≤ C * ‖factor‖ₑ * ENNReal.ofReal (2*θ)^r *
        ∑ t, ∏ v, price _ (q v) (replaced t v) := by
      refine hRawDiff.trans ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      have hs := nativePositionConnectedContact_engineeringScale_le (Nat.succ_pos n) f k src
        hSources R A θ hR hA hθ.le w factor (space t)
      apply (mul_le_mul' (show cost ≤ cost from le_rfl) hs).trans_eq
      simp only [price, space, spatial, w, k, src, f, dirs, r, VectorMeasure.variation_smul,
        lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm]
      change cost * _ = (cost * ENNReal.ofReal (R^2/R^m.val)) * _ * _ * _
      ac_rfl
    have hMaj : (∑ t, ∏ k, price _ (q k) (replaced t k)) ≤
        ∑ t : Fin (r+1), ∏ k, if k = t then Fin.cons (Δ m h) (fun k => Δ 0 (p k)) k
          else Fin.cons (e m h) (fun k => e 0 (p k)) k := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.prod_le_prod'
      intro k _
      refine (hPrice t k).trans_eq ?_
      let rootΔ : Fin (r+1) → ℝ≥0∞ := Fin.cons (Δ m h) (fun k => Δ 0 (p k))
      let rootE : Fin (r+1) → ℝ≥0∞ := Fin.cons (e m h) (fun k => e 0 (p k))
      have hRoot (k : Fin (r+1)) : Δ _ (q k) = rootΔ k ∧ e _ (q k) = rootE k :=
        Fin.cases (motive := fun k => Δ _ (q k) = rootΔ k ∧ e _ (q k) = rootE k)
          ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl⟩) k
      rw [(hRoot k).1, (hRoot k).2]
    refine hRow.trans ?_
    calc
      _ ≤ 4 * C * 1 * ENNReal.ofReal (2*θ)^r *
          (∑ t : Fin (r+1), ∏ k, if k = t then Fin.cons (Δ m h) (fun k => Δ 0 (p k)) k
            else Fin.cons (e m h) (fun k => e 0 (p k)) k) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (by simpa only [one_mul] using
            (mul_le_mul' (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (le_refl C))) hFactor) le_rfl) hMaj
      _ = _ := by
        rw [nativeSquareRooted_telescope_split, mul_one, mul_add]
        congr 1 <;> ac_rfl
  have hBoundU := nativeSquareRootedConnected_mass_le_of_tupleRows (e 0) (Δ 0) (e m) (Δ m)
    (ENNReal.ofReal (2*θ)) C hsmall (mass U) M
    (fun n h p => (hM n h p).1) (fun n h p => (hM n h p).2.2)
  have hBoundV := nativeSquareRootedConnected_mass_le_of_tupleRows (e 0) (Δ 0) (e m) (Δ m)
    (ENNReal.ofReal (2*θ)) C hsmall (mass V) M
    (fun n h p => (hM n h p).2.1) (fun n h p => (hM n h p).2.2)
  exact ⟨hBoundU.1, hBoundV.1, hBoundU.2⟩

end TiltedIsing.Impl.Reference.Packet7R1
