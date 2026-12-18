-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionConnectedContactSeries
import TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Grouping signed connected torus contacts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Absolute bounds on the two connected contact histories allow the
difference of their grouped contact amplitudes to be charged to the
single signed replacement series. -/
theorem nativePositionConnectedTaylorContacts_difference_enorm_le_of_summable
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < (packet7InitialRadius D / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius D / 2) * L))]
    {m : Fin 2} (l : NativePositionLocalLabel m) (U V : NativePositionWords labels) :
    let row := nativePositionConnectedContactRowT labels D g j L l
    let abs (Y : NativePositionWords labels) :=
      ∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0, ∑' K,
        ‖row Y (nativePositionRootedTuple h p) K‖ₑ
    abs U < ⊤ → abs V < ⊤ →
    Summable (fun n : ℕ => ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row U p K) ∧
    Summable (fun n : ℕ => ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row V p K) ∧
    ‖(∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row U p K) -
      (∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row V p K)‖ₑ ≤
      ∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0, ∑' K,
        ‖row U (nativePositionRootedTuple h p) K - row V (nativePositionRootedTuple h p) K‖ₑ := by
  intro row abs hU hV
  let Subset {n : ℕ} (p : NativePositionShellTuple I m (n+1)) :=
    {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i)) // 0 < K.pairs}
  let Index := Σ n : ℕ, Σ p : NativePositionShellTuple I m (n+1), Subset p
  let term (Y : NativePositionWords labels) (s : Index) := row Y s.2.1 s.2.2
  have hOrder (n : ℕ) (a : ∀ p : NativePositionShellTuple I m (n+1), Subset p → ℝ≥0∞) :
      (∑' p, ∑' K, a p K) =
        ∑' h : I m, ∑' p : Fin (n+1) → I 0, ∑' K, a (nativePositionRootedTuple h p) K := by
    rw [← (nativePositionRootedTupleEquiv (I := I) m (n+1)).tsum_eq
      (fun p => ∑' K, a p K), ENNReal.tsum_prod']
    rfl
  have hSum (Y : NativePositionWords labels) (hY : abs Y < ⊤) : Summable (term Y) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    change (∑' s : Index, ‖term Y s‖ₑ) ≠ ⊤
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    convert hY.ne using 1
    apply tsum_congr
    intro n
    exact hOrder n (fun p K => ‖row Y p K‖ₑ)
  have hGrouped (Y : NativePositionWords labels) (hY : abs Y < ⊤) :
      (∑' s : Index, term Y s) =
        ∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row Y p K := by
    have hy := hSum Y hY
    rw [hy.tsum_sigma]
    exact tsum_congr fun n => (hy.sigma_factor n).tsum_sigma
  have hOrders (Y : NativePositionWords labels) (hY : abs Y < ⊤) :
      Summable (fun n : ℕ => ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row Y p K) := by
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ((ENNReal.tsum_le_tsum fun n => ?_).trans_lt hY).ne
    exact enorm_tsum_le_tsum_enorm.trans
      ((ENNReal.tsum_le_tsum fun p => enorm_tsum_le_tsum_enorm).trans_eq
        (hOrder n (fun p K => ‖row Y p K‖ₑ)))
  refine ⟨hOrders U hU, hOrders V hV, ?_⟩
  rw [← hGrouped U hU, ← hGrouped V hV, ← (hSum U hU).tsum_sub (hSum V hV)]
  refine enorm_tsum_le_tsum_enorm.trans_eq ?_
  change (∑' s : Index, ‖term U s - term V s‖ₑ) = _
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_sigma']
  exact hOrder n (fun p K => ‖row U p K - row V p K‖ₑ)

/-- On the fixed-depth activity range the grouped positive-order torus
contact is Lipschitz in the same two incoming sector masses as the
underlying signed family. -/
theorem selectedPositionTorusConnectedTaylorContacts_difference_enorm_le_of_activity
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
        (∑' l, e 0 l) < ⊤ → (∑' h, e m h) < ⊤ →
        let C := (max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
          ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)) *
            ENNReal.ofReal (R^2/R^m.val)
        let row := nativePositionConnectedContactRowT labels D g j L l
        Summable (fun n : ℕ => ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row U p K) ∧
        Summable (fun n : ℕ => ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row V p K) ∧
        ‖(∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row U p K) -
          (∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1), ∑' K, row V p K)‖ₑ ≤
          C * (32 * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, Δ 0 l) +
            8 * ENNReal.ofReal θ * (∑' l, e 0 l) * (∑' h, Δ m h)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSeries⟩ :=
    selectedPositionTorusConnectedContactSeries_difference_enorm_le_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I labels U V hDirs m l a A ha d ζ hReserve
    spatial hU hV price e Δ hsmall hOrd hMarked C row
  obtain ⟨hAbsU, hAbsV, hDiff⟩ :=
    hSeries i g j hz hL κ hκ hcap labels U V hDirs m l a A ha hReserve hU hV hsmall
  have hC : C < ⊤ := by
    unfold C
    finiteness
  have hBound : C * (8 * ENNReal.ofReal θ * (∑' h, e m h) * (∑' l, e 0 l)) < ⊤ :=
    ENNReal.mul_lt_top hC (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) hMarked) hOrd)
  obtain ⟨hOrdersU, hOrdersV, hGrouped⟩ :=
    nativePositionConnectedTaylorContacts_difference_enorm_le_of_summable labels
      D g j L l U V (hAbsU.trans_lt hBound) (hAbsV.trans_lt hBound)
  exact ⟨hOrdersU, hOrdersV, hGrouped.trans hDiff⟩

end TiltedIsing.Impl.Reference.Packet7R1
