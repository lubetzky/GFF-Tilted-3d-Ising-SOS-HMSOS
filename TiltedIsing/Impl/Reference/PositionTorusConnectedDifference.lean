-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusConnectedSeries
public import TiltedIsing.Impl.Reference.PositionShellFinite
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # All-order signed variation of the connected torus rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The mass of the signed difference on the common connected
tuple labels, after the two Taylor trims. -/
@[expose] noncomputable def nativePositionTorusConnectedTupleDifferenceMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U V : NativePositionWords labels) {m : Fin 2} {r : ℕ} (p : NativePositionShellTuple I m r) :
    ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let T := (packet7InitialRadius D/2)*L
  let f (i : Fin (r+1)) := labels.degree _ (p i)
  let β (i : Fin (r+1)) := labels.colors _ (p i)
  let dirs (i : Fin (r+1)) := labels.directions _ (p i)
  let trim (K : NativePositionRetainedSubset f β) := K.trim dirs (nativePositionSourceDegree_le m)
  let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
  let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
  let rows (Y : NativePositionWords labels) (l : NativePositionTrimFamilyLabel trim) :=
    l.1.trimmedCoefficient (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _)))
      0 dirs nativePositionTupleSource (nativePositionSourceDegree_le m)
      (fun i => Y _ (p i)) (fun i => d (nativePositionTupleSector m i)) factor ζ l.2
  nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.degree)
    T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (rows U - rows V)

/-- The all-order signed variation of the common torus connected
rows. Both inputs are paid in the ordinary activity, while the marked
root retains its separate unvaried and varied masses. -/
theorem selectedPositionTorusConnectedSeries_differenceMass_of_activity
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
          (m : Fin 2) (ρ A : ℝ), 0 < ρ →
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
        ζ ≠ 0 → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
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
        (∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
          nativePositionTorusConnectedTupleDifferenceMass labels D g j L κ ρ U V
            (nativePositionRootedTuple h p)) ≤
          8 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
            (32 * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, Δ 0 l) +
              8 * ENNReal.ofReal θ * (∑' l, e 0 l) * (∑' h, Δ m h)) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionTorusConnectedTuple_geometricDifferenceMass_of_inputMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I labels U V hDirs m ρ A hρ d ζ hζ hReserve
    spatial hU hV price e Δ hsmall
  let C := ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let M (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :=
    nativePositionTorusConnectedTupleDifferenceMass labels D g j L κ ρ U V (nativePositionRootedTuple h p)
  have hFinite (Y : NativePositionWords labels)
      (hY : ∀ n l, spatial n l (Y n l) < ⊤) (n : Fin 2) (l : I n) :
      IsFiniteMeasure (Y n l).variation := by
    let _ : Nonempty (Fin (labels.degree n l) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt
      (hY n l)
  have hM (n : ℕ) (h : I m) (p : Fin (n+1) → I 0) :
      M n h p ≤
        4 * (8*C * e m h) * ENNReal.ofReal θ^(n+1) *
          (∑ t : Fin (n+1), ∏ k, if k = t then Δ 0 (p k) else e 0 (p k)) +
        4 * (8*C * Δ m h) * ENNReal.ofReal θ^(n+1) * ∏ k, e 0 (p k) := by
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
    have hRow := hTuple i g j hz hL κ hκ hcap β (Nat.succ_pos n) (nativePositionSourceDegree_le m)
      0 dirs (fun l k => hDirs _ _ k) (fun l => labels.even _ (q l)) keep
      (fun l => d (nativePositionTupleSector m l)) factor ζ ρ A hρ hζ hReserve
      (fun l => U _ (q l)) (fun l => V _ (q l)) (fun l => hU _ _) (fun l => hV _ _)
    change M n h p ≤ 32 * C * ‖factor‖ₑ * ENNReal.ofReal θ^r *
      ∑ t, ∏ k, price _ (q k) (replaced t k) at hRow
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
      _ ≤ 32 * C * 1 * ENNReal.ofReal θ^r *
          (∑ t : Fin (r+1), ∏ k, if k = t then Fin.cons (Δ m h) (fun k => Δ 0 (p k)) k
            else Fin.cons (e m h) (fun k => e 0 (p k)) k) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl) hMaj
      _ = _ := by
        rw [nativeSquareRooted_telescope_split, mul_one, mul_add,
          show (32 : ℝ≥0∞) = 4 * 8 by norm_num]
        congr 1 <;> ac_rfl
  exact (nativeSquareRootedConnected_mass_le_of_tupleRows (e 0) (Δ 0) (e m) (Δ m)
    (ENNReal.ofReal θ) (8*C) hsmall (fun _ _ _ => 0) M (fun _ _ _ => zero_le) hM).2

/-- The signed connected difference on the graded torus shell labels
is bounded by the same signed rooted tuple series. -/
theorem nativePositionShellRowsT_connected_differenceMass_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U V : NativePositionWords labels) (a b : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹/2
    let T := (packet7InitialRadius D/2)*L
    let new := nativePositionShellWordLabels labels contacts
    let rowsU := nativePositionShellRowsT labels contacts D g j L U a
    let rowsV := nativePositionShellRowsT labels contacts D g j L V b
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ R R (new.directions m l) (rowsU m l - rowsV m l)
    (∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1),
      ∑' l : NativePositionWickBranch labels m p, mass (.wick (n+1) p l.1.val l.1.property l.2)) ≤
      ∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
        nativePositionTorusConnectedTupleDifferenceMass labels D g j L κ ρ U V
          (nativePositionRootedTuple h p) := by
  intro R T new rowsU rowsV mass
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← (nativePositionRootedTupleEquiv (I := I) m (n+1)).tsum_eq
    (fun p => ∑' l : NativePositionWickBranch labels m p, mass (.wick (n+1) p l.1.val l.1.property l.2)),
    ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro h
  apply ENNReal.tsum_le_tsum
  intro p
  let q := nativePositionRootedTuple h p
  change (∑' l : NativePositionWickBranch labels m q,
    mass (.wick (n+1) q l.1.val l.1.property l.2)) ≤ _
  unfold nativePositionTorusConnectedTupleDifferenceMass nativeJetFamilyMass
  dsimp only
  refine le_trans ?_ (nativePositionWickBranch_tsum_le labels m q _)
  exact le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
