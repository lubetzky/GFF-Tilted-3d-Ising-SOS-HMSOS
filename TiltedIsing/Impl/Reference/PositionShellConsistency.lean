-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellFixedInputLimit
import TiltedIsing.Impl.Reference.PositionConnectedEnvelope
import TiltedIsing.Impl.Reference.PositionUnaryEnvelope
import all TiltedIsing.Impl.Reference.PositionPlaneConnectedSeries
import Mathlib.Tactic

/-! # Consistency of the common-input position shells under the degree reserves -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the same plane input the complete signed shell differences tend
to zero under the common degree reserves and the signed contact limits.
The carry, unary and positive-order Wick envelopes use plane mass. -/
theorem selectedPositionShellRows_fixedInput_tendsto_of_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (contacts : NativePositionWordLabels C) (V : NativePositionWords labels)
      (aT : Ioi (0 : ℝ) → ∀ n, C n → ℂ) (aP : ∀ n, C n → ℂ)
      (m : Fin 2) [Fintype (C m)] (κ ρ A : ℝ), 0 < κ → κ ≤ κ₀ → 0 ≤ ρ → 0 < A →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) atTop
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
      let e (n : Fin 2) (a : I n) :=
        ENNReal.ofReal (A^(labels.degree n a) * (Real.sqrt R)^(labels.degree n a) *
          R^(ordinaryJetOrder (labels.directions n a) + n.val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
          ∂((d n ^ (labels.degree n a/2)) • V n a).variation
      ‖ζ⁻¹ * d m‖ ≤ 2 → ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A →
      Γ ≤ (A/4)^2 → ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γ ≤ A →
      nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (V m) < ⊤ →
      (∀ n a k, (labels.directions n a k).length ≤ 2) →
      (∀ n a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n a).variation) < ⊤) →
      (∑' a, e m a) < ⊤ → (∑' a, e 0 a) < ⊤ → ENNReal.ofReal θ * (∑' a, e 0 a) ≤ 1/2 →
      (∀ a, Tendsto (fun L => aT L m a) l (𝓝 (aP m a))) →
      Tendsto (fun L : Ioi (0 : ℝ) =>
        let T := (packet7InitialRadius D/2)*L.val
        have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
        have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        haveI : Fact (0 < T) := ⟨hT⟩
        haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
        haveI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        let out := nativePositionShellWordLabels labels contacts
        nativeJetFamilyMass (out.degree m) T κ ρ (R/2) (R/2) (out.directions m)
          (nativePositionShellRowsT labels contacts D g j L.val V (aT L) m -
            nativePositionShellRowsP labels contacts D g j V aP m)) l (𝓝 0) := by
  obtain ⟨κC, hκC, hCmp⟩ := selectedPositionShellRows_fixedInput_tendsto_of_envelopes_and_contacts P
  obtain ⟨θ, Γw, κw, hθ, hΓw, hκw, hw⟩ :=
    selectedPositionConnectedTuple_differenceMass_le_planeEnvelope P
  obtain ⟨Γu, κu, hΓu, hκu, hu⟩ := selectedPositionProperUnary_differenceMass_le_planeEnvelope P
  refine ⟨θ, max Γw Γu, min κC (min κw κu), hθ,
    hΓw.trans (le_max_left _ _), lt_min hκC (lt_min hκw hκu), ?_⟩
  intro i g j hz I C labels contacts V aT aP m hF κ ρ A hκ hCap hρ hA D R l d ζ e
    hDiv hReserve hGram hTree hPlaneMass hDirs hMass he he₀ hsmall hContacts
  let out := nativePositionShellWordLabels labels contacts
  let CT := nativePositionTorusTrimCost κ
  let CP := 1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2
  let Cu := ENNReal.ofReal (512*Γu/A^2*CT) + ENNReal.ofReal (512*Γu/A^2*CP)
  let Cw := 32 * (ENNReal.ofReal CT + ENNReal.ofReal CP)
  let N (r : ℕ) (p : NativePositionShellTuple I m r) :=
    (if r = 0 then Cu else Cw * (ENNReal.ofReal θ)^r) *
      ∏ k, e (nativePositionTupleSector m k) (p k)
  have hN : (∑' r, ∑' p, N r p) < ⊤ :=
    nativePositionWickEnvelope_tsum_lt_top m e _ _ _ ENNReal.ofReal_lt_top
      (by dsimp [Cu]; finiteness) (by dsimp [Cw]; finiteness) he₀ he hsmall
  refine hCmp i g j hz labels contacts V aT aP m κ ρ hκ
    (hCap.trans (min_le_left _ _)) hρ hDiv hPlaneMass hDirs hMass hContacts N hN ?_
  refine Eventually.of_forall fun L r p => ?_
  let T := (packet7InitialRadius D/2)*L.val
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let MT := nativePositionShellRowsT labels contacts D g j L.val V (aT L)
  let MP := nativePositionShellRowsP labels contacts D g j V aP
  let price (a : NativePositionShellLabel labels (C := C) m) :=
    nativeJetMass T κ ρ (R/2) (R/2) (out.directions m a) (MT m a - MP m a)
  change (∑' b : NativePositionWickBranch labels m p,
    price (.wick r p b.1.val b.1.property b.2)) ≤ N r p
  have hFin (n : Fin 2) (a : I n) : IsFiniteMeasure (V n a).variation := by
    let : Nonempty (Fin (labels.degree n a) ⊕ Fin n.val) := ⟨.inl ⟨0, labels.positive n a⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt
      (hMass n a)
  cases r with
  | zero =>
    let h := p 0
    let Input := Σ f : ℕ, Σ src : ℕ,
      (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
      VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
    let packed (k : Fin 1) : Input :=
      let n := nativePositionTupleSector m k
      ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k),
        V n (p k), d n⟩
    let single : Input :=
      ⟨labels.degree m h, m.val, labels.colors m h, labels.directions m h, V m h, d m⟩
    have hPacked : packed = fun _ => single := by
      funext k
      rw [show k = 0 from Subsingleton.elim _ _]
      rfl
    let priced (w : Fin 1 → Input) : ℝ≥0∞ :=
      let f k := (w k).1
      let src k := (w k).2.1
      let β k := (w k).2.2.1
      let dirs k := (w k).2.2.2.1
      let X k := (w k).2.2.2.2.1
      let scale k := (w k).2.2.2.2.2
      if hs : src 0 ≤ 1 then
        let keep (k : Fin (src 0)) : Σ i, Fin (src i) := ⟨0,k⟩
        let trim (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) := K.val.trim dirs hs
        nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => b.1.val.degree)
          T κ ρ (R/2) (R/2) (fun b => (trim b.1).directions b.2)
          (fun b => b.1.val.trimmedCoefficient (nativePositionShellGeometryT D g j L.val)
            (nativePositionTrimGeometryT T R hR) 0 dirs keep hs X scale 1 ζ b.2 -
            b.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
              0 dirs keep hs X scale 1 ζ b.2)
      else 0
    letI : IsFiniteMeasure (V m h).variation := hFin m h
    have hU := hu i g j hz L.property κ hκ (hCap.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (labels.even m h) (labels.positive m h) (nativePositionSourceDegree_le m)
      (labels.colors m h) (labels.directions m h) (hDirs m h)
      (V m h) (d m) ζ ρ A hρ hA hReserve ((le_max_right Γw Γu).trans hGram) (hMass m h)
    have hOne : priced (fun _ => single) ≤ Cu * e m h := by
      simpa only [priced, single, dite_eq_left (nativePositionSourceDegree_le m)] using hU
    have hEq : priced packed = ∑' b : NativePositionWickBranch labels m p,
        price (.wick 0 p b.1.val b.1.property b.2) := by
      have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
      have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 :=
        nativePositionSourceDegree_le m
      simp only [priced, packed, dite_eq_left hRoot, nativeJetFamilyMass,
        price, out, MT, MP, nativePositionShellRowsT, nativePositionShellRowsP,
        nativePositionShellCoefficients, nativePositionPlaneOutputDivisor_eq,
        nativePositionShellWordLabels, hFactor]
      rfl
    rw [← hEq, hPacked]
    change priced (fun _ => single) ≤ Cu * ∏ k : Fin 1, e (nativePositionTupleSector m k) (p k)
    rw [Fin.prod_univ_one]
    exact hOne
  | succ r =>
    let f (k : Fin (r+1+1)) := labels.degree _ (p k)
    let β (k : Fin (r+1+1)) := labels.colors _ (p k)
    let dirs (k : Fin (r+1+1)) := labels.directions _ (p k)
    let src (k : Fin (r+1+1)) := (nativePositionTupleSector m k).val
    let keep : Fin m.val ≃ Σ k, Fin (src k) :=
      Equiv.ofBijective _ (nativePositionTupleSource_bijective m (r+1))
    let factor : ℂ := if m = 0 then ((r+1+1 : ℕ) : ℂ)⁻¹ else 1
    letI (k : Fin (r+1+1)) : IsFiniteMeasure (V _ (p k)).variation := hFin _ _
    have hRsv : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γw ≤ A := by
      refine le_trans ?_ hTree
      gcongr
      exact le_max_left Γw Γu
    have hB := hw i g j hz L.property κ hκ (hCap.trans ((min_le_right _ _).trans (min_le_left _ _)))
      β (Nat.succ_pos r) (nativePositionSourceDegree_le m) 0 dirs
      (fun k => hDirs _ (p k)) (fun k => labels.even _ (p k))
      (fun k => ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩) keep (fun k => V _ (p k))
      (fun k => d (nativePositionTupleSector m k)) factor ζ ρ A hρ hRsv (fun k => hMass _ (p k))
    have hFactor : ‖factor‖ₑ ≤ 1 := by
      by_cases hm : m = 0
      · rw [← ofReal_norm, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        simp only [factor, hm, ite_true, norm_inv, Complex.norm_natCast]
        apply inv_le_one_of_one_le₀
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le (r+1))
      · simp [factor, hm]
    refine (nativePositionWickBranch_tsum_le labels m p _).trans (hB.trans ?_)
    change Cw * ‖factor‖ₑ * ENNReal.ofReal θ^(r+1) *
      (∏ k, e (nativePositionTupleSector m k) (p k)) ≤ _
    simp only [N, Nat.succ_ne_zero, ite_false]
    simpa only [mul_one] using mul_le_mul'
      (mul_le_mul' (mul_le_mul' (show Cw ≤ Cw from le_rfl) hFactor) le_rfl)
      (show (∏ k, e (nativePositionTupleSector m k) (p k)) ≤ _ from le_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
